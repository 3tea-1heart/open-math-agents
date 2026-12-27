import OMAStatements.S_arxiv_2610_36179

open OMA.S_arxiv_2610_36179
namespace Four

/- 沿通往无环矩阵的路径反向归纳。Good 要求每个前缀的高度都不超过起点。
   P (n+1) x 要求与 x 相距至多 n 步的每个矩阵都满足各自的 Good。
   后面证明无环矩阵及其所有邻点对任意 n 都满足 P n。 -/
abbrev I := Fin 4
abbrev M := QuiverMatrix
def Sk (x : M) := ∀ i j, x i j = -x j i

theorem ms {x : M} (h : Sk x) (k : I) : Sk (mutate x k) := by
  intro i j
  unfold mutate
  rw [h j i, h j k, h k i]
  simp only [or_comm (a := j = k)]
  simp only [neg_neg]
  split <;> ring

@[simp] theorem inv (x : M) (i : I) : mutate (mutate x i) i = x := by
  ext j k
  by_cases h : j = i ∨ k = i <;> simp [mutate,h]

def Good (x : M) : Prop :=
  ∃ w, Acyclic (runMutations x w) ∧ ∀ t ≤ w.length,
    height (runMutations x (w.take t)) ≤ height x

theorem doneA {x : M} (h : Acyclic x) : Good x :=
  ⟨[], h, fun t _ => by simp [runMutations]⟩

theorem step {x : M} (k : I) (h : Good (mutate x k))
    (le : height (mutate x k) ≤ height x) : Good x := by
  obtain ⟨w,a,b⟩ := h
  refine ⟨k::w,a,?_⟩
  rintro (_|t) ht
  · exact le_rfl
  exact (b t (by simpa using ht)).trans le

def rel (p : Equiv.Perm I) (x : M) : M := fun i j => x (p i) (p j)

theorem ht (x : M) (i j : I) : (x i j).natAbs ≤ height x :=
  Finset.le_sup (f := fun z : I × I => (x z.1 z.2).natAbs) (Finset.mem_univ (i,j))

theorem rh (p : Equiv.Perm I) (x : M) : height (rel p x) = height x := by
  apply le_antisymm
  · exact Finset.sup_le fun z _ => ht x (p z.1) (p z.2)
  · refine Finset.sup_le fun z _ => ?_
    simpa [rel] using ht (rel p x) (p.symm z.1) (p.symm z.2)

theorem rm (p : Equiv.Perm I) (x : M) (i : I) :
    mutate (rel p x) i = rel p (mutate x (p i)) := by
  ext j k
  simp [mutate,rel]

theorem rg (p : Equiv.Perm I) {x : M} (h : Good x) : Good (rel p x) := by
  have H (w : List I) (z : M) : runMutations (rel p z) (w.map p.symm) =
      rel p (runMutations z w) := by
    induction w generalizing z with
    | nil => rfl
    | cons i w ih => simp only [runMutations,List.map_cons,List.foldl_cons,rm,
        Equiv.apply_symm_apply] at *; exact ih _
  obtain ⟨w,⟨r,a⟩,b⟩ := h
  refine ⟨w.map p.symm,?_,?_⟩
  · rw [H]
    exact ⟨p.trans r,fun i j => a _ _⟩
  · intro t l
    rw [← List.map_take,H,rh,rh]
    exact b t (by simpa using l)

theorem nm (x : M) (k : I) : mutate (-x) k = -mutate x k := by
  ext i j
  simp only [mutate, Matrix.neg_apply,neg_neg]
  split <;> ring

theorem nh (x : M) : height (-x) = height x := by simp [height]

theorem ng {x : M} (s : Sk x) (h : Good x) : Good (-x) := by
  have H (w : List I) (z : M) : runMutations (-z) w = -runMutations z w := by
    induction w generalizing z with
    | nil => rfl
    | cons i w ih => exact (congrArg (fun u => runMutations u w) (nm z i)).trans (ih _)
  have S (w : List I) (z : M) (e : Sk z) : Sk (runMutations z w) := by
    induction w generalizing z with
    | nil => exact e
    | cons i w ih => exact ih _ (ms e i)
  obtain ⟨w,⟨r,a⟩,b⟩ := h
  refine ⟨w,?_,fun t l => by rw [H,nh,nh]; exact b t l⟩
  rw [H]
  let e : Equiv.Perm I := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
  refine ⟨r.trans e, fun i j h => ?_⟩
  rw [Matrix.neg_apply,← S w x s j i] at h
  exact Fin.rev_lt_rev.mpr (a j i h)

def P : ℕ → M → Prop
  | 0, _ => True
  | n+1, x => Good x ∧ ∀ i, P n (mutate x i)

variable {n : ℕ} {x : M}
theorem P.down (h : P (n+1) x) : P n x := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih => exact ⟨h.1,fun i => ih (h.2 i)⟩

theorem P.re (p : Equiv.Perm I) (h : P n x) : P n (rel p x) := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih => exact ⟨rg p h.1,fun i => by rw [rm]; exact ih (h.2 _)⟩

theorem P.rev (s : Sk x) (h : P n x) : P n (-x) := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih => exact ⟨ng s h.1,fun i => by rw [nm]; exact ih (ms s _) (h.2 _)⟩

-- 按 01, 02, 03, 12, 13, 23 的顺序存放六个独立矩阵元。
structure Q (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α
  f : α

abbrev Z := Q ℤ

def Q.at' {α : Type} [Zero α] [Neg α] (x : Q α) (i j : I) : α :=
  match i,j with
  | 0,1 => x.a | 0,2 => x.b | 0,3 => x.c
  | 1,2 => x.d | 1,3 => x.e | 2,3 => x.f
  | 1,0 => -x.a | 2,0 => -x.b | 3,0 => -x.c
  | 2,1 => -x.d | 3,1 => -x.e | 3,2 => -x.f
  | _,_ => 0

def mat (q : Z) : M := q.at'
def six (x : M) : Z := ⟨x 0 1,x 0 2,x 0 3,x 1 2,x 1 3,x 2 3⟩

theorem sk (q : Z) : Sk (mat q) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [mat,Q.at']

theorem fromSix (s : Sk x) : mat (six x) = x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,Q.at',six] <;> grind [Sk]

def delta (u v : ℤ) := max u 0 * max v 0 - max (-u) 0 * max (-v) 0

def Q.move {α : Type} [Add α] [Neg α] (D : α → α → α) (x : Q α) (i : I) : Q α :=
  match i with
  | 0 => ⟨-x.a,-x.b,-x.c,x.d+D (-x.a) x.b,x.e+D (-x.a) x.c,x.f+D (-x.b) x.c⟩
  | 1 => ⟨-x.a,x.b+D x.a x.d,x.c+D x.a x.e,-x.d,-x.e,x.f+D (-x.d) x.e⟩
  | 2 => ⟨x.a+D x.b (-x.d),-x.b,x.c+D x.b x.f,-x.d,x.e+D x.d x.f,-x.f⟩
  | 3 => ⟨x.a+D x.c (-x.e),x.b+D x.c (-x.f),-x.c,x.d+D x.e (-x.f),-x.e,-x.f⟩

def mu (x : Z) := x.move delta

theorem mm (q : Z) (i : I) : mutate (mat q) i = mat (mu q i) := by
  rw [← fromSix (ms (sk q) i)]
  congr 1
  fin_cases i <;> simp [six,mat,mutate,Q.at',mu,Q.move,delta,sub_eq_add_neg,add_assoc]

abbrev A (n : ℕ) (q : Z) := P n (mat q)

theorem grow {q : Z} (k : I) (h : A (n+1) q) (b : height (mat q) ≤ height (mat (mu q k))) :
    Good (mat (mu q k)) := by
  apply step k
  · rw [← mm,inv]; exact h.1
  · rw [← mm,inv]; rwa [← mm] at b

theorem pack {q : Z} (g : Good (mat q)) (h0 : A n (mu q 0)) (h1 : A n (mu q 1))
    (h2 : A n (mu q 2)) (h3 : A n (mu q 3)) : A (n+1) q := by
  refine ⟨g,fun i => ?_⟩
  rw [mm]
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem child {q : Z} (h : A (n+1) q) (k : I) : A n (mu q k) := by
  rw [show A n (mu q k) = P n (mutate (mat q) k) by rw [mm]]
  exact h.2 k

@[simp] theorem mmu (q : Z) (k : I) : mu (mu q k) k = q := by
  have h : mat (mu (mu q k) k) = mat q := by rw [←mm,←mm,inv]
  exact congrArg six h

abbrev Fm := I × I × I × I
def ord (o : Fm) : I → I := ![o.1,o.2.1,o.2.2.1,o.2.2.2]
def ok (o : Fm) : Bool := decide (∀ i j, ord o i = ord o j → i = j)
def Q.fr {α : Type} [Zero α] [Neg α] (q : Q α) (o : Fm) (b : Bool) : Q α :=
  let f := fun i j => if b then q.at' j i else q.at' i j
  let (i,j,k,l) := o
  ⟨f i j,f i k,f i l,f j k,f j l,f k l⟩

theorem changeA (o : Fm) (b : Bool) (e : ok o) (q : Z) :
    A n (q.fr o b) ↔ A n q := by
  let p := Equiv.ofBijective (ord o)
    (Finite.injective_iff_bijective.mp (fun _ _ h => of_decide_eq_true e _ _ h))
  have H (u : M) : P n (rel p u) ↔ P n u :=
    ⟨fun h => by simpa only [show rel p.symm (rel p u) = u by ext; simp [rel]] using h.re p.symm, P.re p⟩
  cases b
  · have he : mat (q.fr o false) = rel p (mat q) := fromSix (x := rel p (mat q))
      (fun i j => sk q _ _)
    unfold A
    rw [he,H]
  · have hs : Sk (-mat q) := fun i j => by simp [sk q i j]
    have he : mat (q.fr o true) = rel p (-mat q) := by
      rw [← fromSix (x := rel p (-mat q)) (fun i j => hs _ _)]
      have ht (i j : I) : rel p (-mat q) i j = mat q (p j) (p i) := (sk q _ _).symm
      simp only [six,ht]
      rfl
    unfold A
    rw [he,H]
    exact ⟨fun h => by simpa using h.rev hs, P.rev (sk q)⟩

theorem mfr (o : Fm) (b : Bool) (e : ok o) (q : Z) (k : I) :
    mu (q.fr o b) k = (mu q (ord o k)).fr o b := by
  let p := Equiv.ofBijective (ord o)
    (Finite.injective_iff_bijective.mp (fun _ _ h => of_decide_eq_true e _ _ h))
  let op : M → M := fun u i j => if b then u j i else u i j
  have eq : mat (q.fr o b) = rel p (op (mat q)) :=
    fromSix (x := rel p (op (mat q))) (by
      intro i j; cases b <;> exact sk q _ _)
  have HE (j : I) : mutate (op (mat q)) j = op (mutate (mat q) j) := by
    cases b
    · rfl
    · have neg (u : M) (h : Sk u) : (fun i l => u l i) = (-u : M) := by
        funext i l; exact h _ _
      change mutate (fun i l => mat q l i) j = (fun i l => mutate (mat q) j l i)
      rw [neg _ (sk q), neg _ (ms (sk q) j), nm]
  have hh : mat (mu (q.fr o b) k) = rel p (op (mat (mu q (ord o k)))) := by
    rw [←mm, eq,rm,HE,mm]; rfl
  exact congrArg six hh

def bd (q : Z) (m : ℤ) := |q.a| ≤ m ∧ |q.b| ≤ m ∧ |q.c| ≤ m ∧ |q.d| ≤ m ∧
    |q.e| ≤ m ∧ |q.f| ≤ m
theorem cover {q r : Z} (e : ∀ m, bd r m → bd q m) :
    height (mat q) ≤ height (mat r) := by
  have h (i j : I) : |mat r i j| ≤ (height (mat r) : ℤ) := by
    simpa using (Int.ofNat_le.mpr (ht (mat r) i j))
  obtain ⟨a,b,c,d,g,f⟩ := e (height (mat r))
    ⟨h 0 1,h 0 2,h 0 3,h 1 2,h 1 3,h 2 3⟩
  refine Finset.sup_le fun ⟨i,j⟩ _ => ?_
  apply Int.ofNat_le.mp
  fin_cases i <;> fin_cases j <;> simp [mat,Q.at'] <;> assumption

/- single 处理变异中心的三条关联边都重的情形。
   dual 处理另外两个顶点之间的边权至多为 1 的情形。
   ready 中的 0 → 2 → 3 使得变异后的 03 边支配两条路径边。 -/
def single (n : ℕ) := ∀ (a b c d e f : ℤ),
    2 ≤ a → 2 ≤ b → 2 ≤ c → a*c-max a c ≤ e → b*c-max b c ≤ f →
    A n (mu ⟨a,b,-c,d,e,f⟩ 0) → A n ⟨a,b,-c,d,e,f⟩

def ready (q : Z) := 2 ≤ q.b ∧ 2 ≤ q.f ∧ -max q.b q.f ≤ q.c
def dual (n : ℕ) := ∀ q : Z, -1 ≤ q.d → q.d ≤ 1 → ready q → ready (mu q 1) →
    A n q → A n (mu q 2) ∧ (q.d ≠ 0 → A n (mu (mu q 2) 1))

theorem pushS (s : single n) (o : Fm) (b : Bool) (e : ok o)
    {x : Z} {k : I} (ek : ord o 0 = k) (h : A n x)
    (r : Z) (eq : mu (x.fr o b) 0 = r)
    (u : 2 ≤ r.a ∧ 2 ≤ r.b ∧ r.c ≤ -2 ∧ r.a * (-r.c) - max r.a (-r.c) ≤ r.e ∧
      r.b * (-r.c) - max r.b (-r.c) ≤ r.f) : A n (mu x k) := by
  subst k
  rw [← changeA o b e,←mfr o b e,eq]
  obtain ⟨u1,u2,u3,u4,u5⟩ := u
  have h' := s r.a r.b (-r.c) r.d r.e r.f u1 u2 (by omega) u4 u5
  simp only [neg_neg] at h'
  apply h'
  change A n (mu r 0)
  rw [←eq,mmu,changeA o b e]
  exact h


theorem dp {a b : ℤ} (x : 0 ≤ a) (y : 0 ≤ b) : delta a b = a*b := by
  simp [delta,max_eq_left x,max_eq_left y,max_eq_right (neg_nonpos.mpr x)]

theorem dn {a b : ℤ} (x : a ≤ 0) (y : b ≤ 0) : delta a b = -(a*b) := by
  simp [delta,max_eq_right x,max_eq_right y,max_eq_left (neg_nonneg.mpr x),
    max_eq_left (neg_nonneg.mpr y)]

theorem dm {a b : ℤ} (x : a ≤ 0) (y : 0 ≤ b) : delta a b = 0 := by
  simp [delta,max_eq_right x,max_eq_right (neg_nonpos.mpr y)]

theorem dr {a b : ℤ} (x : 0 ≤ a) (y : b ≤ 0) : delta a b = 0 := by
  simp [delta,max_eq_right y,max_eq_right (neg_nonpos.mpr x)]

@[simp] theorem dz (a : ℤ) : delta 0 a = 0 ∧ delta a 0 = 0 := by simp [delta]

theorem prod {p q t : ℤ} (a : 2 ≤ p) (b : 2 ≤ q) (c : -q ≤ t) :
    p ≤ t+p*q ∧ q ≤ t+p*q := by
  constructor <;> nlinarith

theorem onward (s : single n) (t : dual n)
    {a p r d v q : ℤ} (h : A n ⟨a,p,r,d,v,q⟩)
    (w : ready ⟨a,p,r,d,v,q⟩)
    (l : d ≤ -2 → -max p (-d) ≤ a)
    (u : 2 ≤ d → -max d q ≤ v)
    (m : -1 ≤ d → d ≤ 1 → ready (mu ⟨a,p,r,d,v,q⟩ 1)) :
    A n (mu ⟨a,p,r,d,v,q⟩ 2) := by
  obtain ⟨hp,hq,hr⟩ := w
  change 2 ≤ p at hp
  change 2 ≤ q at hq
  change -max p q ≤ r at hr
  by_cases e : 2 ≤ d
  · have hh := u e
    apply pushS s (2,0,1,3) false (by decide) rfl h ⟨p,d,-q,a,r+p*q,v+d*q⟩
    · change mu ⟨-p,-d,q,a,r,v⟩ 0 = _
      simp [mu,Q.move,dr (by omega : 0 ≤ p) (by omega : -d ≤ 0),
        dp (by omega : 0 ≤ p) (by omega : 0 ≤ q),dp (by omega : 0 ≤ d) (by omega : 0 ≤ q)]
    · simp only [neg_neg]; omega
  by_cases e' : d ≤ -2
  · have hh := l e'
    apply pushS s (2,1,3,0) true (by decide) rfl h ⟨-d,q,-p,-v,a+p*(-d),r+p*q⟩
    · change mu ⟨d,-q,p,-v,a,r⟩ 0 = _
      simp [mu,Q.move,dr (by omega : 0 ≤ -d) (by omega : -q ≤ 0),
        dp (by omega : 0 ≤ -d) (by omega : 0 ≤ p),
        dp (by omega : 0 ≤ q) (by omega : 0 ≤ p),mul_comm]
    · simp only [neg_neg]; rw [mul_comm (-d),mul_comm q]; omega
  exact (t _ (by change -1 ≤ d; omega) (by change d ≤ 1; omega)
    ⟨hp,hq,hr⟩ (m (by omega) (by omega)) h).1

theorem go (s : single n) (t : dual n)
    (o : Fm) (b : Bool) (e : ok o) {x : Z} {k : I} (ek : ord o 2 = k)
    (h : A n x) (a p r d v q : ℤ) (eq : x.fr o b = ⟨a,p,r,d,v,q⟩)
    (w : 2 ≤ p ∧ 2 ≤ q ∧ -max p q ≤ r)
    (l : d ≤ -2 → -max p (-d) ≤ a)
    (u : 2 ≤ d → -max d q ≤ v)
    (m : -1 ≤ d → d ≤ 1 → ready (mu ⟨a,p,r,d,v,q⟩ 1)) :
    A n (mu x k) := by
  subst k
  rw [← changeA o b e,←mfr o b e, eq]
  exact onward s t (eq ▸ (changeA (n:=n) o b e x).mpr h) w l u m

theorem oneSide (s : single n) (t : dual n) {a b c d e f : ℤ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (he : a ≤ e) (he' : c ≤ e)
    (hf : b ≤ f) (hf' : c ≤ f) (h : A n ⟨a,b,-c,d,e,f⟩) :
    A n (mu ⟨a,b,-c,d,e,f⟩ 1) := by
  have ha' : 0 ≤ a := by omega
  have hb' : 0 ≤ b := by omega
  have hE : 0 ≤ e := by omega
  have hF : 0 ≤ f := by omega
  apply go s t (0,2,1,3) false (by decide) rfl h b a (-c) (-d) f e rfl
  · exact by omega
  · omega
  · omega
  intro i j
  rcases (show d = 0 ∨ d = 1 ∨ d = -1 by omega) with rfl|rfl|rfl
  · simp [mu,Q.move,ready,dp hb' hF]
    have := prod ha (show 2 ≤ e by omega) (show -e ≤ -c by omega)
    have : 0 ≤ b*f := by positivity
    omega
  · simp [mu,Q.move,ready,dp hb' hF, dr hb' (by decide : (-1:ℤ) ≤ 0),
      dp (by decide : (0:ℤ) ≤ 1) hF]
    have := prod ha (show 2 ≤ e+f by omega) (show -(e+f) ≤ -c by omega)
    have : 0 ≤ b*f := by positivity
    omega
  · simp [mu,Q.move,ready,dp hb' hF, dp hb' (by decide : (0:ℤ) ≤ 1),
      dm (by decide : (-1:ℤ) ≤ 0) hF]
    have := prod (show 2 ≤ a+b by omega) (show 2 ≤ e by omega) (show -e ≤ -c by omega)
    have : 0 ≤ b*f := by positivity
    omega

theorem nextSingle (s : single n) (t : dual n) : single (n+1) := by
  intro a b c d e f ha hb hc ue uf h
  have he : a ≤ e := by rw [max_def] at ue; split at ue <;> nlinarith
  have he' : c ≤ e := by rw [max_def] at ue; split at ue <;> nlinarith
  have hf : b ≤ f := by rw [max_def] at uf; split at uf <;> nlinarith
  have hf' : c ≤ f := by rw [max_def] at uf; split at uf <;> nlinarith
  have h0 : A n ⟨a,b,-c,d,e,f⟩ := by simpa only [mmu] using child h 0
  refine pack ?_ h.down (oneSide s t ha hb hc he he' hf hf' h0) ?_ ?_
  · apply step 0
    · rw [mm]; exact h.1
    · rw [mm]
      apply cover
      intro m hm
      simp [bd,mu,Q.move,dm (by omega : -a ≤ 0) (by omega : 0 ≤ b),
        dn (by omega : -a ≤ 0) (by omega : -c ≤ 0),
        dn (by omega : -b ≤ 0) (by omega : -c ≤ 0),abs_le] at hm ⊢
      have : 0 ≤ a*c := by nlinarith
      have : 0 ≤ b*c := by nlinarith
      omega
  · rw [← changeA (0,2,1,3) false (by decide)]
    rw [show (mu (⟨a,b,-c,d,e,f⟩ : Z) 2).fr (0,2,1,3) false =
        mu ⟨b,a,-c,-d,f,e⟩ 1 from (mfr (0,2,1,3) false (by decide) ⟨a,b,-c,d,e,f⟩ 1).symm]
    exact oneSide s t hb ha hc hf hf' he he'
      ((changeA (0,2,1,3) false (by decide) _).mpr h0)
  · apply go s t (1,2,3,0) false (by decide) rfl h0 d e (-a) f (-b) c (by change (⟨d,e,-a,f,-b,- -c⟩ : Z) = _; rw [neg_neg])
    · omega
    · omega
    · intro _
      exact by omega
    · intro; intro; omega

def flip (q : Z) := q.fr (3,1,2,0) true
def sw (q : Z) := q.fr (0,2,1,3) false
theorem flipA (q : Z) : A n (flip q) ↔ A n q := changeA (3,1,2,0) true (by decide) q
theorem swA (q : Z) : A n (sw q) ↔ A n q := changeA (0,2,1,3) false (by decide) q
theorem flip1 (q : Z) : mu (flip q) 1 = flip (mu q 1) := mfr (3,1,2,0) true (by decide) q 1
theorem flip2 (q : Z) : mu (flip q) 2 = flip (mu q 2) := mfr (3,1,2,0) true (by decide) q 2
theorem flip0 (q : Z) : mu (flip q) 0 = flip (mu q 3) := mfr (3,1,2,0) true (by decide) q 0
theorem sw1 (q : Z) : mu (sw q) 1 = sw (mu q 2) := mfr (0,2,1,3) false (by decide) q 1
theorem sw3 (q : Z) : mu (sw q) 3 = sw (mu q 3) := mfr (0,2,1,3) false (by decide) q 3
theorem flipR {q : Z} (h : ready q) : ready (flip q) := by
  change 2 ≤ q.f ∧ 2 ≤ q.b ∧ -max q.f q.b ≤ q.c
  exact ⟨h.2.1,h.1,by rw [max_comm]; exact h.2.2⟩

theorem increase {p q r : ℤ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : -max p q ≤ r) :
    p ≤ r+p*q ∧ q ≤ r+p*q ∧ -r ≤ r+p*q ∧ r ≤ r+p*q := by
  rw [max_def] at hr
  split at hr <;> refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

theorem leftForm {a p r d v q : ℤ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hd : 0 ≤ d) : mu ⟨a,p,r,d,v,q⟩ 2 = ⟨a,-p,r+p*q,-d,v+d*q,-q⟩ := by
  simp [mu,Q.move,dr (by omega : 0 ≤ p) (by omega : -d ≤ 0),
    dp (by omega : 0 ≤ p) (by omega : 0 ≤ q),dp hd (by omega : 0 ≤ q)]

theorem unitY {a p r v q : ℤ} :
    mu ⟨a,p,r,1,v,q⟩ 1 = ⟨-a,p+max a 0,r+delta a v,-1,-v,q-max (-v) 0⟩ := by
  simp [mu,Q.move,delta,sub_eq_add_neg]

theorem middle {a p r v q : ℤ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hv : 2 ≤ v+q) :
    mu (mu ⟨a,p,r,1,v,q⟩ 2) 1 =
      ⟨-a,-(p+max (-a) 0),r+p*q+max a 0*(v+q),1,-(v+q),v⟩ := by
  rw [leftForm hp hq (by decide)]
  simp only [mu,Q.move,one_mul,neg_neg,dp (by decide : (0:ℤ) ≤ 1) (by omega : 0 ≤ v+q) ] 
  simp [delta,max_def] <;> split_ifs <;> first | omega | (ring_nf <;> nlinarith)

theorem pent {x : Z} (h : ready x) (j : ready (mu x 1)) (e : x.d = 1) :
    mu (mu (mu x 1) 2) 1 = sw (mu (mu x 2) 1) := by
  obtain ⟨a,p,r,d,v,q⟩ := x
  change d = 1 at e
  subst d
  obtain ⟨hp,hq,hr⟩ : 2 ≤ p ∧ 2 ≤ q ∧ -max p q ≤ r := h
  rw [unitY] at j ⊢
  have hj : 2 ≤ q - max (-v) 0 := j.2.1
  rw [middle hp hq (by omega)]
  have ha : 0 ≤ p + max a 0 := by omega
  have hb : 0 ≤ q - max (-v) 0 := by omega
  change mu (mu ⟨-a,p+max a 0,r+delta a v,-1,-v,q-max (-v) 0⟩ 2) 1 =
    ⟨-(p+max (-a) 0),-a,r+p*q+max a 0*(v+q),-1,v,-(v+q)⟩
  simp only [mu,Q.move,neg_neg,dp ha (by decide : (0:ℤ) ≤ 1),mul_one,dp ha hb,
    dm (by decide : (-1:ℤ) ≤ 0) hb]
  have h0 : 0 ≤ -a+(p+max a 0) := by omega
  simp [delta,max_eq_left h0,max_eq_right (neg_nonpos.mpr h0)]
  split_ands <;> simp only [max_def] <;> split_ifs <;> first | omega | (ring_nf <;> nlinarith)

theorem baseHeight {x : Z} (h : ready x) (j : ready (mu x 1))
    (d0 : 0 ≤ x.d) (d1 : x.d ≤ 1) :
    height (mat x) ≤ height (mat (mu x 2)) := by
  obtain ⟨a,p,r,d,v,q⟩ := x
  obtain ⟨hp,hq,hr⟩ : 2 ≤ p ∧ 2 ≤ q ∧ -max p q ≤ r := h
  have hd : d = 0 ∨ d = 1 := by change 0 ≤ d at d0; change d ≤ 1 at d1; omega
  have := increase hp hq hr
  rw [leftForm hp hq d0]
  apply cover
  intro m hm
  rcases hd with rfl|rfl
  · simp [bd,abs_le] at hm ⊢; omega
  rw [unitY] at j
  have : 2 ≤ q - max (-v) 0 := j.2.1
  simp [bd,abs_le] at hm ⊢; omega

theorem pentHeight {x : Z} (h : ready x) (j : ready (mu x 1)) (e : x.d = 1) :
    height (mat (mu x 2)) ≤ height (mat (mu (mu x 2) 1)) := by
  obtain ⟨a,p,r,d,v,q⟩ := x
  change d = 1 at e
  subst d
  obtain ⟨hp,hq,hr⟩ : 2 ≤ p ∧ 2 ≤ q ∧ -max p q ≤ r := h
  rw [unitY] at j
  have : 2 ≤ q - max (-v) 0 := j.2.1
  rw [middle hp hq (by omega),leftForm hp hq (by decide)]
  have := increase hp hq hr
  have : 0 ≤ max a 0 * (v+q) := mul_nonneg (by omega) (by omega)
  apply cover
  intro m hm
  simp [bd,abs_le] at hm ⊢; omega

theorem zeroC {x : Z} (e : x.d = 0) :
    mu (mu x 2) 1 = mu (mu x 1) 2 := by
  obtain ⟨a,p,r,d,v,q⟩ := x
  change d = 0 at e
  subst d
  simp [mu,Q.move] <;> ring

theorem lready {x : Z} (h : ready x) (hd : 0 ≤ x.d) :
    ready ((mu x 2).fr (2,1,0,3) false) := by
  obtain ⟨a,p,r,d,v,q⟩ := x
  obtain ⟨hp,hq,hr⟩ : 2 ≤ p ∧ 2 ≤ q ∧ -max p q ≤ r := h
  rw [leftForm hp hq hd]
  change 2 ≤ - -p ∧ 2 ≤ r+p*q ∧ -max (- -p) (r+p*q) ≤ -q
  have := increase hp hq hr
  omega

theorem zready {x : Z} (h : ready x) (j : ready (mu x 1)) (e : x.d = 1) :
    ready ((mu (mu x 2) 1).fr (2,1,0,3) false) := by
  obtain ⟨a,p,r,d,v,q⟩ := x
  change d = 1 at e
  subst d
  obtain ⟨hp,hq,hr⟩ : 2 ≤ p ∧ 2 ≤ q ∧ -max p q ≤ r := h
  rw [unitY] at j
  have : 2 ≤ q - max (-v) 0 := j.2.1
  rw [middle hp hq (by omega)]
  have := increase hp hq hr
  have : 0 ≤ max a 0 * (v+q) := mul_nonneg (by omega) (by omega)
  change 2 ≤ - -(p+max (-a) 0) ∧ 2 ≤ r+p*q+max a 0*(v+q) ∧
    -max (- -(p+max (-a) 0)) (r+p*q+max a 0*(v+q)) ≤ v
  omega

theorem turn (s : single n) (t : dual n) {y : Z} (h : A n y)
    (w : ready (y.fr (2,1,0,3) false))
    (w' : ready ((mu y 1).fr (2,1,0,3) false))
    (l : -2 ≤ y.d ∧ y.d ≤ 2) (u : -y.a ≥ 2 → -y.c ≤ y.e) :
    A n (mu y 0) := by
  rw [←changeA (2,1,0,3) false (by decide),←show mu (y.fr (2,1,0,3) false) 2 = (mu y 0).fr (2,1,0,3) false from mfr (2,1,0,3) false (by decide) y 2]
  apply onward s t ((changeA (2,1,0,3) false (by decide) _).mpr h) w
  · change -y.a ≤ -2 → -max (-y.b) (- -y.a) ≤ -y.d
    omega
  · change 2 ≤ -y.a → -max (-y.a) y.c ≤ y.e
    omega
  · intro _ _
    change ready (mu (y.fr (2,1,0,3) false) 1)
    rw [mfr (2,1,0,3) false (by decide) y 1]
    exact w'

theorem turnZero (s : single n) (t : dual n) {x : Z}
    (h : ready x) (j : ready (mu x 1)) (e : x.d = 0) (z : A n (mu x 2)) :
    A n (mu (mu x 2) 0) := by
  apply turn s t z (lready h e.ge)
  · rw [zeroC e]
    apply lready j
    change 0 ≤ -x.d
    omega
  · change -2 ≤ -x.d ∧ -x.d ≤ 2
    omega
  obtain ⟨a,p,r,d,v,q⟩ := x
  change d = 0 at e
  subst d
  obtain ⟨hp,hq,hr⟩ : 2 ≤ p ∧ 2 ≤ q ∧ -max p q ≤ r := h
  rw [leftForm hp hq (by decide)]
  have := increase hp hq hr
  simp [mu,Q.move,ready] at j
  change -a ≥ 2 → -(r+p*q) ≤ v+0*q
  intro l
  by_cases hv : 0 ≤ v
  · omega
  rw [dn (by omega : a ≤ 0) (by omega : v ≤ 0)] at j
  have : -v ≤ a*v := by nlinarith
  rw [max_def] at j hr
  split_ifs at j hr <;> nlinarith

theorem turnOne (s : single n) (t : dual n) {x : Z}
    (h : ready x) (j : ready (mu x 1)) (e : x.d = 1) (z : A n (mu x 2)) :
    A n (mu (mu x 2) 0) ∧ A n (mu (mu x 2) 3) := by
  have hr := lready h (show 0 ≤ x.d by omega)
  have hz := zready h j e
  obtain ⟨a,p,r,d,v,q⟩ := x
  change d = 1 at e
  subst d
  obtain ⟨hp,hq,hm⟩ : 2 ≤ p ∧ 2 ≤ q ∧ -max p q ≤ r := h
  rw [unitY] at j
  have : 2 ≤ q - max (-v) 0 := j.2.1
  have := increase hp hq hm
  constructor
  · apply turn s t z hr hz
    · change -2 ≤ -(1:ℤ) ∧ -(1:ℤ) ≤ 2; decide
    rw [leftForm hp hq (by decide)]
    change -a ≥ 2 → -(r+p*q) ≤ v+1*q
    omega
  · rw [leftForm hp hq (by decide)] at z ⊢
    apply go s t (0,1,3,2) false (by decide) rfl z a (r+p*q) (-p) (v+1*q) (-1) q
    · change (⟨a,r+p*q,-p,v+1*q,-1,- -q⟩ : Z) = _; rw [neg_neg]
    · omega
    · omega
    · omega
    · intro; intro; omega

theorem turnMid (s : single n) (t : dual n) {x : Z}
    (h : ready x) (j : ready (mu x 1)) (e : x.d = 1) (z : A n (mu (mu x 2) 1)) :
    A n (mu (mu (mu x 2) 1) 0) := by
  apply turn s t z (zready h j e)
  · rw [mmu]; exact lready h (by omega)
  · change -2 ≤ - -x.d ∧ - -x.d ≤ 2; omega
  obtain ⟨a,p,r,d,v,q⟩ := x
  change d = 1 at e
  subst d
  obtain ⟨hp,hq,hm⟩ : 2 ≤ p ∧ 2 ≤ q ∧ -max p q ≤ r := h
  rw [unitY] at j
  have : 2 ≤ q - max (-v) 0 := j.2.1
  have := increase hp hq hm
  rw [middle hp hq (by omega)]
  change - -a ≥ 2 → -(r+p*q+max a 0*(v+q)) ≤ -(v+q)
  intro ha
  rw [max_eq_left (by omega : 0 ≤ a)]
  have hv : 0 ≤ v+q := by omega
  nlinarith

-- 零边给出交换方形，单位边给出五边形。每一条离开这些多边形的边都可用上一层的结论处理。
theorem nextPos (s : single n) (t : dual n) (x : Z) (e : 0 ≤ x.d) (i : x.d ≤ 1)
    (h : ready x) (j : ready (mu x 1)) (z : A (n+1) x) :
    A (n+1) (mu x 2) ∧ (x.d ≠ 0 → A (n+1) (mu (mu x 2) 1)) := by
  have w := child z 2
  have g := grow 2 z (baseHeight h j e i)
  have r : ready (mu (mu x 1) 1) := by rwa [mmu]
  have a1 : (mu x 1).d = -x.d := rfl
  have r1 := (t _ (by omega) (by omega) j r (child z 1)).1
  rcases (show x.d = 0 ∨ x.d = 1 by omega) with hd|hd
  · refine ⟨pack g (turnZero s t h j hd w) (by rw [zeroC hd]; exact r1) (by rw [mmu]; exact z.down) ?_,
      fun hn => (hn hd).elim⟩
    rw [←flipA,←flip0,←flip2]
    apply turnZero s t (flipR h)
    · rw [flip1]; exact flipR j
    · change -x.d = 0; omega
    · rw [flip2,flipA]; exact w
  have mid := (t _ (by omega) i h j z.down).2 (by omega)
  obtain ⟨l0,l3⟩ := turnOne s t h j hd w
  have left := pack g l0 mid (by rw [mmu]; exact z.down) l3
  refine ⟨left,fun _ => pack (grow 1 left (pentHeight h j hd))
    (turnMid s t h j hd mid) (by rw [mmu]; exact w) ?_ ?_⟩
  · rw [←swA,←sw1,←pent h j hd,mmu]
    exact r1
  · rw [←swA,←sw3,←pent h j hd,←flipA,←flip0,←flip1,←flip2]
    apply turnMid s t (flipR j)
    · rw [flip1]; exact flipR r
    · change -(mu x 1).d = 1; omega
    · rw [flip2,flip1,flipA,pent h j hd,swA]; exact mid

theorem nextDual (s : single n) (t : dual n) : dual (n+1) := by
  intro x l u h j z
  by_cases e : 0 ≤ x.d
  · exact nextPos s t x e u h j z
  have w : (flip x).d = -x.d := rfl
  have b := nextPos s t (flip x) (by omega) (by omega) (flipR h)
    (by rw [flip1]; exact flipR j) ((flipA x).mpr z)
  rw [flip2,flip1,flipA,flipA] at b
  exact ⟨b.1,fun _ => b.2 (by omega)⟩

theorem gates (k : ℕ) : single k ∧ dual k := by
  induction k with
  | zero => exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial,
      fun _ _ _ _ _ _ => ⟨trivial, fun _ => trivial⟩⟩
  | succ k ih => exact ⟨nextSingle ih.1 ih.2,nextDual ih.1 ih.2⟩

/- 对三点子图为传递单位三角形的无穷族，每次向前变异并重排顶点，
   参数 (h,b,d) 变为 (h+b,d,b)。中间顶点变异把 T 和 C 配对。
   strip 只需检查三个向后的邻点，就可沿整个递推使用 P。 -/
def T (h b d : ℤ) : Z := ⟨h+b+d,b,-(h+b),1,1,1⟩
def C (h b d : ℤ) : Z := ⟨h+b+d,-b,-h,-1,2,-1⟩

section
variable {h b d : ℤ}
theorem TC (hh : 2 ≤ h) (hb : 0 ≤ b) (d : ℤ) : mu (T h b d) 2 = C h b d := by
  simp [T,C,mu,Q.move,dr hb (by decide : (-1:ℤ) ≤ 0),dp hb (by decide : (0:ℤ) ≤ 1),
    delta,max_eq_left hb,max_eq_right (neg_nonpos.mpr hb)] <;> omega

theorem forwardT (hh : 2 ≤ h) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    mu (T h b d) 1 = (T (h+b) d b).fr (0,3,1,2) false := by
  simp [T,mu,Q.move,Q.fr,Q.at',delta,max_def] <;> split_ifs <;> omega

theorem forwardC (hh : 2 ≤ h) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    mu (C h b d) 1 = (C (h+b+d) b d).fr (0,3,2,1) false := by
  simp [C,mu,Q.move,Q.fr,Q.at',delta,max_def] <;> split_ifs <;> omega

theorem backT (hh : 2 ≤ h) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    mu (T (h+b) d b) 3 = (T h b d).fr (0,2,3,1) false := by
  simp [T,mu,Q.move,Q.fr,Q.at',delta,max_def] <;> split_ifs <;> omega

theorem backC (hh : 2 ≤ h) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    mu (C (h+b+d) b d) 3 = (C h b d).fr (0,3,2,1) false := by
  simp [C,mu,Q.move,Q.fr,Q.at',delta,max_def] <;> split_ifs <;> omega

theorem largeT (hh : 2 ≤ h) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (z : A n (T h b d)) : A n (mu (T h b d) 0) := by
  apply go (gates n).1 (gates n).2 (3,2,0,1) false (by decide) rfl z
    (-1) (h+b) (-1) (-b) (-1) (h+b+d)
  · simp [T,Q.fr,Q.at']
  · omega
  · omega
  · omega
  · intro i j
    simp [mu,Q.move,ready,delta,max_def] <;> split_ifs <;> omega

theorem largeC (hh : 2 ≤ h) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (z : A n (C h b d)) : A n (mu (C h b d) 0) := by
  apply go (gates n).1 (gates n).2 (3,2,0,1) false (by decide) rfl z
    1 h (-2) b 1 (h+b+d)
  · simp [C,Q.fr,Q.at']
  · omega
  · omega
  · omega
  · intro i j
    simp [mu,Q.move,ready,delta,max_def] <;> split_ifs <;> omega

theorem strip (m : ℕ) (hh : 2 ≤ h) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (u : A m (mu (T h b d) 3)) (v : A m (mu (C h b d) 3))
    (w : A m (mu (C (h+b) d b) 3)) : A m (T h b d) ∧ A m (C h b d) := by
  induction m generalizing h b d with
  | zero => exact ⟨trivial,trivial⟩
  | succ m ih =>
    have hj : 2 ≤ h+b := by omega
    have hk : 2 ≤ h+b+d := by omega
    have t0 : A m (T h b d) := by simpa only [mmu] using child u 3
    have c0 : A m (C h b d) := by simpa only [mmu] using child v 3
    have c1 : A m (C (h+b) d b) := by simpa only [mmu] using child w 3
    have r0 : A m (mu (T (h+b) d b) 3) := by
      rw [backT hh hb hd, changeA (0,2,3,1) false (by decide)]; exact t0
    have r1 : A m (mu (C (h+b+d) b d) 3) := by
      rw [backC hh hb hd, changeA (0,3,2,1) false (by decide)]; exact c0
    have t1 := (ih hj hd hb r0 w.down r1).1
    have c2 := (ih hk hb hd
      (by rw [backT hj hd hb,changeA (0,2,3,1) false (by decide)]; exact t1) r1
      (by rw [backC hj hd hb,changeA (0,3,2,1) false (by decide)]; exact c1)).2
    have gt : Good (mat (T h b d)) := by
      apply step 3
      · rw [mm]; exact u.1
      rw [mm]
      apply cover
      intro l e
      simp [bd,T,mu,Q.move,delta,abs_le,max_def] at e ⊢
      split_ifs <;> omega
    have gc : Good (mat (C h b d)) := by
      apply step 2
      · rw [mm,←TC hh hb d,mmu]; exact gt
      rw [mm,←TC hh hb d,mmu,TC hh hb d]
      apply cover
      intro l e
      simp [bd,T,C,abs_le] at e ⊢; omega
    constructor
    · refine pack gt (largeT hh hb hd t0) ?_ (by rw [TC hh hb]; exact c0) u.down
      rw [forwardT hh hb hd,changeA (0,3,1,2) false (by decide)]; exact t1
    · refine pack gc (largeC hh hb hd c0) ?_ ?_ v.down
      · rw [forwardC hh hb hd,changeA (0,3,2,1) false (by decide)]; exact c2
      · rw [←TC hh hb d,mmu]; exact t0
end

/- 以下验证多项式证书。变量代表相互独立的任意自然数。
   单项式用变量下标列表表示，只在系数逐项非负时推断非负。
   通过 evL 和 E 把每个布尔检查的结论传递给整数矩阵。 -/
namespace Calc
abbrev Mon := List ℕ
abbrev Raw := List (Mon × ℤ)
abbrev Env := ℕ → ℕ

def ins (i : ℕ) : Mon → Mon
  | [] => [i]
  | j::l => if i ≤ j then i::j::l else j::ins i l

def times : Mon → Mon → Mon
  | [],s => s
  | i::l,s => ins i (times l s)

def addT (t : Mon) (c : ℤ) : Raw → Raw
  | [] => [(t,c)]
  | (u,d)::l => if t == u then (u,c+d)::l else (u,d)::addT t c l

def plus : Raw → Raw → Raw
  | [],s => s
  | (u,c)::l,s => addT u c (plus l s)

def mulT (t : Mon) (c : ℤ) : Raw → Raw
  | [] => []
  | (u,d)::l => (times t u,c*d)::mulT t c l

def mult : Raw → Raw → Raw
  | [],_ => []
  | (t,c)::l,s => plus (mulT t c s) (mult l s)

def opp : Raw → Raw
  | [] => []
  | (t,c)::l => (t,-c)::opp l

def evM (r : Env) : Mon → ℤ
  | [] => 1
  | i::l => r i * evM r l

def ev (r : Env) : Raw → ℤ
  | [] => 0
  | (t,c)::l => evM r t*c + ev r l

variable (r : Env)
theorem evIns (i : ℕ) (l : Mon) : evM r (ins i l) = r i * evM r l := by
  induction l with
  | nil => rfl
  | cons j l h =>
    simp only [ins]
    split
    · rfl
    · rw [evM,h,evM]; ring
theorem evTimes (t u : Mon) : evM r (times t u) = evM r t * evM r u := by
  induction t with
  | nil => simp [times,evM]
  | cons i l h => rw [times,evIns,h,evM,mul_assoc]
theorem evAdd (t : Mon) (c : ℤ) (l : Raw) :
    ev r (addT t c l) = evM r t*c + ev r l := by
  induction l with
  | nil => rfl
  | cons u l h =>
    obtain ⟨u,d⟩ := u
    simp only [addT,beq_iff_eq]
    split
    · subst u; simp only [ev]; ring
    · rw [ev,h,ev]; ring

theorem evPlus (l s : Raw) : ev r (plus l s) = ev r l + ev r s := by
  induction l with
  | nil => simp [ev,plus]
  | cons u l h => obtain ⟨u,d⟩ := u; rw [plus,evAdd,h,ev,add_assoc]

theorem evMul (t : Mon) (c : ℤ) (l : Raw) :
    ev r (mulT t c l) = evM r t * c * ev r l := by
  induction l with
  | nil => simp [ev,mulT]
  | cons u l h => obtain ⟨u,d⟩ := u; rw [mulT,ev,evTimes,h,ev]; ring

theorem evMult (l s : Raw) : ev r (mult l s) = ev r l * ev r s := by
  induction l with
  | nil => simp [ev,mult]
  | cons u l h => obtain ⟨u,d⟩ := u; rw [mult,evPlus,evMul,h,ev,add_mul]

theorem evOpp (l : Raw) : ev r (opp l) = -ev r l := by
  induction l with
  | nil => simp [ev,opp]
  | cons u l h => obtain ⟨u,d⟩ := u; rw [opp,ev,h,ev]; ring

structure L where
  v : Raw
instance : Zero L := ⟨⟨[]⟩⟩
instance : Add L := ⟨fun x y => ⟨plus x.v y.v⟩⟩
instance : Neg L := ⟨fun x => ⟨opp x.v⟩⟩
instance : Mul L := ⟨fun x y => ⟨mult x.v y.v⟩⟩
def K (c : ℤ) : L := ⟨[([],c)]⟩
def evL (x : L) := ev r x.v
@[simp] theorem evZ : evL r 0 = 0 := rfl
@[simp] theorem evK (c : ℤ) : evL r (K c) = c := by simp [evL,K,ev,evM]
@[simp] theorem evA (x y : L) : evL r (x+y) = evL r x + evL r y := evPlus _ _ _
@[simp] theorem evN (x : L) : evL r (-x) = -evL r x := evOpp _ _
@[simp] theorem evP (x y : L) : evL r (x*y) = evL r x * evL r y := evMult _ _ _

def pos (x : L) := x.v.all (fun m => decide (0 ≤ m.2))
def sig (x : L) := pos x || pos (-x)
def eq (x y : L) := (x + -y).v.all (fun m => m.2 == 0)
def pp (x : L) := if pos x then x else 0
def D (x y : L) := pp x * pp y + -(pp (-x) * pp (-y))

theorem ep {x : L} (h : pos x) : 0 ≤ evL r x := by
  obtain ⟨v⟩ := x
  change v.all _ = true at h
  change 0 ≤ ev r v
  induction v with
  | nil => exact le_rfl
  | cons w v ih =>
    obtain ⟨t,c⟩ := w
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have hp : 0 ≤ evM r t := by
      clear h ih
      induction t with
      | nil => simp [evM]
      | cons a t ih => rw [evM]; exact mul_nonneg (by omega) ih
    exact add_nonneg (mul_nonneg hp h.1) (ih h.2)

theorem ee {x y : L} (h : eq x y) : evL r x = evL r y := by
  have H (l : Raw) (h : l.all (fun m => m.2 == 0)) : ev r l = 0 := by
    induction l with
    | nil => rfl
    | cons w v ih =>
      obtain ⟨t,c⟩ := w
      simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
      rw [ev,h.1,ih h.2]; ring
  have E : evL r (x + -y) = 0 := H _ h
  simp only [evA,evN] at E
  omega

theorem valP {x : L} (h : sig x) : evL r (pp x) = max (evL r x) 0 := by
  unfold pp
  split
  next e => exact (max_eq_left (ep r e)).symm
  next e =>
    have c := ep r (Or.resolve_left (Bool.or_eq_true_iff.mp h) e)
    rw [evN] at c; rw [evZ,max_eq_right (by omega)]

theorem valN {x : L} (h : sig x) : evL r (pp (-x)) = max (-evL r x) 0 := by
  unfold pp
  split
  next e =>
    have c := ep r e
    rw [evN] at c ⊢; rw [max_eq_left c]
  next e =>
    have c := ep r (Or.resolve_right (Bool.or_eq_true_iff.mp h) e)
    rw [evZ,max_eq_right (by omega)]

theorem evD {x y : L} (h : sig x) (j : sig y) : evL r (D x y) = delta (evL r x) (evL r y) := by
  simp only [D,evA,evN,evP,valP r h,valP r j,valN r h,valN r j,delta,sub_eq_add_neg]


abbrev W := Q L
def E (x : W) : Z := ⟨evL r x.a,evL r x.b,evL r x.c,evL r x.d,evL r x.e,evL r x.f⟩
def each (p : L → Bool) (x : W) := p x.a && p x.b && p x.c && p x.d && p x.e && p x.f
def same (x y : W) := eq x.a y.a && eq x.b y.b && eq x.c y.c && eq x.d y.d &&
  eq x.e y.e && eq x.f y.f
def mov (x : W) (k : I) := x.move D k

theorem sameE {x y : W} (h : same x y) : E r x = E r y := by
  simp only [same,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := h
  simp [E,ee r a,ee r b,ee r c,ee r d,ee r e,ee r f]

theorem signN {x : L} (h : sig x) : sig (-x) := by
  have H : - -x = x := by
    clear h
    obtain ⟨v⟩ := x
    change (⟨opp (opp v)⟩ : L) = ⟨v⟩
    congr 1
    induction v with
    | nil => rfl
    | cons w v ih => obtain ⟨t,c⟩ := w; simp [opp,ih]
  unfold sig at *
  rw [H,Bool.or_comm]; exact h

theorem movE {x : W} (h : each sig x) (k : I) : E r (mov x k) = mu (E r x) k := by
  simp only [each,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := h
  fin_cases k <;> simp [mov,E,mu,Q.move,evD r (signN a) b,evD r (signN a) c,
    evD r (signN b) c, evD r a d,evD r a e,evD r (signN d) e,evD r b (signN d),
    evD r b f,evD r d f,evD r c (signN e),evD r c (signN f),evD r e (signN f)]

theorem atE (q : W) (i j : I) : evL r (q.at' i j) = (E r q).at' i j := by
  fin_cases i <;> fin_cases j <;> simp [Q.at',E]

theorem frE (q : W) (o : Fm) (b : Bool) : E r (q.fr o b) = (E r q).fr o b := by
  cases b <;> simp only [Q.fr,E,Bool.false_eq_true,↓reduceIte,atE]

theorem sorted {q : Z} (h : 0 ≤ q.a ∧ 0 ≤ q.b ∧ 0 ≤ q.c ∧ 0 ≤ q.d ∧ 0 ≤ q.e ∧ 0 ≤ q.f) :
    Acyclic (mat q) := by
  refine ⟨Equiv.refl _,?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [mat,Q.at'] <;> omega

theorem sortedE {x : W} (e : each pos x) : Acyclic (mat (E r x)) := by
  simp only [each,Bool.and_eq_true] at e
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,g⟩,f⟩ := e
  exact sorted ⟨ep r a,ep r b,ep r c,ep r d,ep r g,ep r f⟩

theorem acFr {q : Z} {o : Fm} (h : ok o) (a : Acyclic (mat (q.fr o false))) :
    Acyclic (mat q) := by
  let p := Equiv.ofBijective (ord o)
    (Finite.injective_iff_bijective.mp (fun _ _ e => of_decide_eq_true h _ _ e))
  have he : mat (q.fr o false) = rel p (mat q) := fromSix (x := rel p (mat q))
      (fun i j => sk q _ _)
  rw [he] at a
  obtain ⟨u,a⟩ := a
  exact ⟨p.symm.trans u,fun i j h => a (p.symm i) (p.symm j) (by simpa [rel])⟩

def ordered (x : W) (o : Fm) := ok o && each pos (x.fr o false)
theorem ordE {x : W} {o : Fm} (a : ordered x o) : Acyclic (mat (E r x)) := by
  obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp a
  apply acFr b
  rw [←frE]
  exact sortedE r c

def big (x y : L) := pos (x + -y)
theorem bigE {x y : L} (h : big x y) : evL r y ≤ evL r x := by
  have := ep r (show pos (x + -y) from h)
  rw [evA,evN] at this; omega

def dominates (x y : L) := (pos x && big x y && big x (-y)) ||
    (pos (-x) && big (-x) y && big (-x) (-y))
def fits (x : W) (y : L) := dominates x.a y || dominates x.b y || dominates x.c y ||
    dominates x.d y || dominates x.e y || dominates x.f y

theorem domE {x y : L} (h : dominates x y) : |evL r y| ≤ |evL r x| := by
  simp only [dominates,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ⟨⟨_,a⟩,b⟩|⟨⟨_,a⟩,b⟩ <;> have := bigE r a <;>
    have := bigE r b <;> simp only [evN,abs_eq_max_neg] at * <;> omega

theorem fitsE {x : W} {y : L} (z : ℤ) (h : bd (E r x) z) (w : fits x y) :
    |evL r y| ≤ z := by
  simp only [fits,Bool.or_eq_true] at w
  obtain ⟨a,b,c,d,e,f⟩ := h
  rcases w with ((((l|l)|l)|l)|l)|l
  · exact (domE r l).trans a
  · exact (domE r l).trans b
  · exact (domE r l).trans c
  · exact (domE r l).trans d
  · exact (domE r l).trans e
  · exact (domE r l).trans f

def less (x y : W) := each (fits y) x
theorem lessE {x y : W} (a : less x y) : height (mat (E r x)) ≤ height (mat (E r y)) := by
  simp only [less,each,Bool.and_eq_true] at a
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := a
  apply cover
  intro z h
  exact ⟨fitsE r z h a,fitsE r z h b,fitsE r z h c,fitsE r z h d,fitsE r z h e,fitsE r z h f⟩

def way (y : W) (o : Fm) : W → List I → Bool
  | x, [] => ordered x o
  | x, k::w => each sig x && less (mov x k) y && way y o (mov x k) w

theorem wayE (y : W) (o : Fm) (x : W) (w : List I) (h : way y o x w)
    (htx : height (mat (E r x)) ≤ height (mat (E r y))) :
    Acyclic (runMutations (mat (E r x)) w) ∧ ∀ t ≤ w.length,
      height (runMutations (mat (E r x)) (w.take t)) ≤ height (mat (E r y)) := by
  induction w generalizing x with
  | nil => exact ⟨ordE r h,fun t _ => by simpa [runMutations] using htx⟩
  | cons k w ih =>
    simp only [way,Bool.and_eq_true] at h
    have H := ih _ h.2 (lessE r h.1.2)
    rw [movE r h.1.1,←mm] at H
    refine ⟨H.1,?_⟩
    rintro (_|t) ht
    · exact htx
    exact H.2 t (by simpa using ht)

def Batch (n : ℕ) := ∀ (x : M) (k : I), Sk x → Acyclic (mutate x k) → P n x

def sharp (a b c : L) :=
  big a (K 2) && big b (K 2) && (big a (-c) || big b (-c))
def gate (x : W) :=
  sharp x.b x.f x.c &&
  (sharp x.d x.f x.e || sharp x.b (-x.d) x.a ||
   (big x.d (K (-1)) && big (K 1) x.d &&
    let y := mov x 1
    sharp y.b y.f y.c))

theorem sharpE {a b c : L} (h : sharp a b c) :
    2 ≤ evL r a ∧ 2 ≤ evL r b ∧ -max (evL r a) (evL r b) ≤ evL r c := by
  simp only [sharp,Bool.and_eq_true,Bool.or_eq_true] at h
  obtain ⟨⟨p,q⟩,u|u⟩ := h <;> have := bigE r p <;> have := bigE r q <;>
    have := bigE r u <;> simp only [evK,evN] at * <;> omega

theorem gateE {x : W} (h : gate x) (w : each sig x) (z : A n (E r x)) :
    A n (mu (E r x) 2) := by
  obtain ⟨g,j⟩ := Bool.and_eq_true_iff.mp h
  have g0 : ready (E r x) := sharpE r g
  simp only [Bool.or_eq_true,Bool.and_eq_true] at j
  rcases j with (j|j)|⟨⟨j,k⟩,l⟩
  · have hj := sharpE r j
    apply onward (gates n).1 (gates n).2 z g0
    · omega
    · exact fun _ => hj.2.2
    · intro; intro; omega
  · have hj := sharpE r j
    simp only [evN] at hj
    apply onward (gates n).1 (gates n).2 z g0
    · exact fun _ => hj.2.2
    · omega
    · intro; intro; omega
  · have lo := bigE r j
    have hi := bigE r k
    rw [evK] at lo hi
    have eq : ready (E r (mov x 1)) := sharpE r l
    rw [movE r w] at eq
    exact ((gates n).2 _ lo hi g0 eq z).1

def t0 (h b d : L) : W := ⟨h+b+d,b,-(h+b),K 1,K 1,K 1⟩
def c0 (h b d : L) : W := ⟨h+b+d,-b,-h,K (-1),K 2,K (-1)⟩
theorem evalT (h b d : L) : E r (t0 h b d) = T (evL r h) (evL r b) (evL r d) := by
  simp [T,E,t0]
theorem evalC (h b d : L) : E r (c0 h b d) = C (evL r h) (evL r b) (evL r d) := by
  simp [C,E,c0]

inductive Link where
  | ref (i : ℕ) (o : Fm) (b : Bool)
  | endpt (k : I) (o : Fm)
  | ray (o : Fm) (b c : Bool) (u v w : Link)

def zeroQ : W := ⟨0,0,0,0,0,0⟩

def valid (l : List W) : Link → W → Bool
  | .ref i o b, x => decide (i < l.length) && ok o && same x ((l[i]?.getD zeroQ).fr o b)
  | .endpt k o, x => each sig x && ordered (mov x k) o
  | .ray o b c u v w,x =>
    let q := x.fr o b
    let y := if c then -q.b else q.b
    let h := if c then -q.c else -q.c + -y
    let d := q.a + -(h+y)
    let t := t0 h y d
    let p := c0 h y d
    let s := c0 (h+y) d y
    ok o && big h (K 2) && pos y && pos d && same q (if c then p else t) &&
      each sig t && each sig p && each sig s &&
      valid l u (mov t 3) && valid l v (mov p 3) && valid l w (mov s 3)

theorem validE {l : List W} (base : Batch n) (known : ∀ y ∈ l, A n (E r y))
    (i : Link) {x : W} (h : valid l i x) : A n (E r x) := by
  induction i generalizing x with
  | ref i o b =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hi,ho⟩,e⟩ := h
    rw [sameE r e,frE,changeA o b ho,List.getElem?_eq_getElem hi]
    exact known _ (List.getElem_mem hi)
  | endpt k o =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    apply base _ k (sk _)
    rw [mm,←movE r a]
    exact ordE r b
  | ray o b c u v w hu hv hw =>
    simp only [valid,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,h0⟩,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,a⟩,f⟩,g⟩ := h
    have U := hu a
    have V := hv f
    have W' := hw g
    rw [movE r h4,evalT] at U
    rw [movE r h5,evalC] at V
    rw [movE r h6,evalC,evA] at W'
    have hh := bigE r h0
    rw [evK] at hh
    have H := strip n hh (ep r h1) (ep r h2) U V W'

    rw [←changeA o b e,←frE,sameE r h3]
    cases c
    · simp only [Bool.false_eq_true,↓reduceIte,evalT]; exact H.1
    · simp only [↓reduceIte,evalC]; exact H.2

inductive Edge where
  | via (i : Link)
  | out (o : Fm)

def check (l : List W) (x : W) (k : I) : Edge → Bool
  | .via i => valid l i (mov x k)
  | .out o => ok o && decide (ord o 2 = k) && each sig (x.fr o false) && gate (x.fr o false)

theorem checkE {l : List W} (base : Batch n) (known : ∀ y ∈ l, A n (E r y))
    (x : W) (w : each sig x) (z : A n (E r x)) (k : I) (i : Edge)
    (h : check l x k i) : A n (mu (E r x) k) := by
  cases i with
  | via i =>
    rw [←movE r w]
    exact validE r base known i h
  | out o =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨ho,rfl⟩,s⟩,g⟩ := h
    rw [←changeA o false ho,←mfr o false ho,←frE]
    exact gateE r g s (by rw [frE,changeA o false ho]; exact z)

/- 每行包含一个矩阵族、一条有界的无环化路径、终点的拓扑序和四条边的证书。
   每个邻点或由 single / dual 处理，或重标号后属于同一张表，或一步无环，
   或通过 strip 归约为三个更小的证书。verifyE 对可达距离归纳，允许表内有环。 -/
structure Row where
  q : W
  path : List I
  rank : Fm
  e0 : Edge
  e1 : Edge
  e2 : Edge
  e3 : Edge

def verify (v : List Row) :=
  let l := v.map Row.q
  v.all fun x => each sig x.q && way x.q x.rank x.q x.path &&
    check l x.q 0 x.e0 && check l x.q 1 x.e1 && check l x.q 2 x.e2 && check l x.q 3 x.e3

theorem verifyE (v : List Row) (h : verify v) (m : ℕ) (base : ∀ k, k < m → Batch k) :
    ∀ y ∈ v.map Row.q, A m (E r y) := by
  induction m with
  | zero => exact fun _ _ => trivial
  | succ m ih =>
    have kn := ih (fun k e => base k (by omega))
    intro y hy
    have z := kn _ hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have H := List.all_eq_true.mp h x hx
    simp only [Bool.and_eq_true] at H
    obtain ⟨⟨⟨⟨⟨s,g⟩,a⟩,b⟩,c⟩,d⟩ := H
    have p := checkE r (base m (by omega)) kn x.q s z
    exact pack ⟨_,wayE r _ _ _ _ g le_rfl⟩ (p 0 _ a) (p 1 _ b) (p 2 _ c) (p 3 _ d)

-- 固定拓扑序后，每个初始矩阵元的三种取值为 0、1、2 加独立的自然数参数。
abbrev J := Fin 3
def weight (i : ℕ) (j : J) : L :=
  match j with
  | 0 => 0
  | 1 => K 1
  | 2 => ⟨[([],2),([i],1)]⟩

def seed (a b c d e f : J) : W :=
  ⟨weight 0 a,weight 1 b,weight 2 c,weight 3 d,weight 4 e,weight 5 f⟩

def Covers (a b c d e f : J) := ∀ r : Env, ∀ m : ℕ, (∀ k, k < m → Batch k) →
  A m (mu (E r (seed a b c d e f)) 1)

def meets (a b c d e f : J) (tab : List Row) : Bool :=
  match tab with
  | [] => false
  | x::l => same (mov (seed a b c d e f) 1) x.q && verify (x::l)

theorem posW (i : ℕ) (a : J) : pos (weight i a) := by
  fin_cases a <;> rfl
theorem sigW (i : ℕ) (a : J) : sig (weight i a) :=
  Bool.or_eq_true_iff.mpr (Or.inl (posW i a))

theorem certified {a b c d e f : J} (tab : List Row) (h : meets a b c d e f tab) :
    Covers a b c d e f := by
  intro r m base
  cases tab with
  | nil => contradiction
  | cons x t =>
    obtain ⟨s,v⟩ := Bool.and_eq_true_iff.mp h
    have u : each sig (seed a b c d e f) := by simp [each,seed,sigW]
    rw [←movE r u,sameE r s]
    exact verifyE r _ v _ base _ (by simp)

theorem near {m : ℕ} (base : ∀ k, k < m → Batch k) {x : M} (s : Sk x)
    (h : Acyclic x) : P m x := by
  cases m with
  | zero => trivial
  | succ m =>
    exact ⟨doneA h,fun k => base m (by omega) _ k (ms s k) (by rwa [inv])⟩

-- 首个变异中心为源或汇，或两侧各有一条重边时，可以直接处理。
theorem rest {a b c d e f : J} (z : a = 0 ∨ (d = 0 ∧ e = 0) ∨
    (a = 2 ∧ (d = 2 ∨ e = 2))) : Covers a b c d e f := by
  intro r m base
  have W (i : ℕ) (k : J) : 0 ≤ evL r (weight i k) := ep r (posW i k)
  have B (i : ℕ) : 2 ≤ evL r (weight i 2) := by
    change 2 ≤ evL r ⟨[([],2),([i],1)]⟩
    simp [evL,ev,evM]
  let q := E r (seed a b c d e f)
  have h : A m q := near base (sk _) (sortedE r (by simp [each,seed,posW]))
  have ha : 0 ≤ q.a := W _ _
  have hb : 0 ≤ q.b := W _ _
  have hc : 0 ≤ q.c := W _ _
  have hd : 0 ≤ q.d := W _ _
  have he : 0 ≤ q.e := W _ _
  have hf : 0 ≤ q.f := W _ _
  change A m (mu q 1)
  rcases z with z|⟨z,z'⟩|⟨z,z'⟩
  · have za : q.a = 0 := by subst a; rfl
    apply near base (sk _)
    apply acFr (o:=(0,2,3,1)) (by decide)
    apply sorted
    simp [mu,Q.move,Q.fr,Q.at',za,dm (by omega : -q.d ≤ 0) he]
    omega
  · have zd : q.d = 0 := by subst d; rfl
    have ze : q.e = 0 := by subst e; rfl
    apply near base (sk _)
    apply acFr (o:=(1,0,2,3)) (by decide)
    apply sorted
    simp [mu,Q.move,Q.fr,Q.at',zd,ze]
    omega
  have ha' : 2 ≤ q.a := by change 2 ≤ evL r (weight 0 a); rw [z]; exact B _
  rcases z' with zd|ze
  · have hd' : 2 ≤ q.d := by change 2 ≤ evL r (weight 3 d); rw [zd]; exact B _
    apply go (gates m).1 (gates m).2 (0,3,1,2) false (by decide) rfl h
      q.c q.a q.b (-q.e) (-q.f) q.d rfl
    · omega
    · omega
    · omega
    · intro _ _
      simp [ready,mu,Q.move,dr hc (by omega : -q.e ≤ 0),dr hc (by omega : -q.f ≤ 0),
        dr he (by omega : -q.f ≤ 0)]
      omega
  · have he' : 2 ≤ q.e := by change 2 ≤ evL r (weight 4 e); rw [ze]; exact B _
    apply go (gates m).1 (gates m).2 (0,2,1,3) false (by decide) rfl h
      q.b q.a q.c (-q.d) q.f q.e rfl
    · omega
    · omega
    · omega
    · intro _ _
      simp [ready,mu,Q.move,dr hb (by omega : -q.d ≤ 0),dp hb hf,dp hd hf]
      have := mul_nonneg hb hf
      have := mul_nonneg hd hf
      omega
def o0 : Fm := (0,1,2,3)
def o1 : Fm := (0,1,3,2)
def o2 : Fm := (0,2,1,3)
def o3 : Fm := (0,2,3,1)
def o4 : Fm := (0,3,1,2)
def o5 : Fm := (0,3,2,1)
def o6 : Fm := (1,0,2,3)
def o7 : Fm := (1,0,3,2)
def o8 : Fm := (1,2,0,3)
def o9 : Fm := (1,2,3,0)
def o10 : Fm := (1,3,0,2)
def o11 : Fm := (1,3,2,0)
def o12 : Fm := (2,0,1,3)
def o13 : Fm := (2,0,3,1)
def o14 : Fm := (2,1,0,3)
def o15 : Fm := (2,1,3,0)
def o16 : Fm := (2,3,0,1)
def o17 : Fm := (2,3,1,0)
def o18 : Fm := (3,0,1,2)
def o19 : Fm := (3,0,2,1)
def o20 : Fm := (3,1,0,2)
def o21 : Fm := (3,1,2,0)
def o22 : Fm := (3,2,0,1)
def o23 : Fm := (3,2,1,0)
def p0 : L := ⟨[([],-1)]⟩
def p1 : L := ⟨[([],1)]⟩
def p2 : L := ⟨[([],2),([5],1)]⟩
def p3 : L := ⟨[([],2),([4],1)]⟩
def p4 : L := ⟨[([],-2),([4],-1)]⟩
def p5 : L := ⟨[([],2)]⟩
def p6 : L := ⟨[([],-2)]⟩
def p7 : L := ⟨[([],3),([5],1)]⟩
def p8 : L := ⟨[([],-2),([5],-1)]⟩
def p9 : L := ⟨[([],-3),([5],-1)]⟩
def p10 : L := ⟨[([],3),([4],1)]⟩
def p11 : L := ⟨[([],-3),([4],-1)]⟩
def p12 : L := ⟨[([],4),([4],1),([5],1)]⟩
def p13 : L := ⟨[([],-4),([4],-1),([5],-1)]⟩
def p14 : L := ⟨[([],2),([3],1)]⟩
def p15 : L := ⟨[([],-2),([3],-1)]⟩
def p16 : L := ⟨[([],-3),([3],-1)]⟩
def p17 : L := ⟨[([],3),([3],1)]⟩
def p18 : L := ⟨[([],-4),([3],-1),([5],-1)]⟩
def p19 : L := ⟨[([],4),([3],1),([5],1)]⟩
def p20 : L := ⟨[([],3)]⟩
def p21 : L := ⟨[([],-3)]⟩
def p22 : L := ⟨[([],-7)]⟩
def p23 : L := ⟨[([],4),([5],1)]⟩
def p24 : L := ⟨[([],-4),([5],-1)]⟩
def p25 : L := ⟨[([],4),([4],1)]⟩
def p26 : L := ⟨[([],-4),([4],-1)]⟩
def p27 : L := ⟨[([],5),([4],1),([5],1)]⟩
def p28 : L := ⟨[([],-5),([4],-1),([5],-1)]⟩
def p29 : L := ⟨[([],3),([2],1)]⟩
def p30 : L := ⟨[([],4),([2],1),([4],1)]⟩
def p31 : L := ⟨[([],2),([2],1)]⟩
def p32 : L := ⟨[([],-3),([2],-1)]⟩
def p33 : L := ⟨[([],4),([2],1),([5],1)]⟩
def p34 : L := ⟨[([],-4),([2],-1),([5],-1)]⟩
def p35 : L := ⟨[([],4),([2],1)]⟩
def p36 : L := ⟨[([],-4),([2],-1)]⟩
def p37 : L := ⟨[([],5),([2],1),([5],1)]⟩
def p38 : L := ⟨[([],-5),([2],-1),([5],-1)]⟩
def p39 : L := ⟨[([],-4),([2],-1),([4],-1)]⟩
def p40 : L := ⟨[([],5),([2],1),([4],1)]⟩
def p41 : L := ⟨[([],-5),([2],-1),([4],-1)]⟩
def p42 : L := ⟨[([],6),([2],1),([4],1),([5],1)]⟩
def p43 : L := ⟨[([],-6),([2],-1),([4],-1),([5],-1)]⟩
def p44 : L := ⟨[([],-4),([3],-1)]⟩
def p45 : L := ⟨[([],4),([3],1)]⟩
def p46 : L := ⟨[([],-5),([3],-1),([5],-1)]⟩
def p47 : L := ⟨[([],5),([3],1),([5],1)]⟩
def p48 : L := ⟨[([],7)]⟩
def p49 : L := ⟨[([],4)]⟩
def p50 : L := ⟨[([],5),([5],1)]⟩
def p51 : L := ⟨[([],5),([4],1)]⟩
def p52 : L := ⟨[([],-2),([2],-1)]⟩
def p53 : L := ⟨[([],5),([2],1)]⟩
def p54 : L := ⟨[([],6),([2],1),([4],1)]⟩
def p55 : L := ⟨[([],2),([1],1)]⟩
def p56 : L := ⟨[([],-2),([1],-1)]⟩
def p57 : L := ⟨[([],3),([1],1)]⟩
def p58 : L := ⟨[([],4),([1],1),([4],1)]⟩
def p59 : L := ⟨[([],-3),([1],-1)]⟩
def p60 : L := ⟨[([],4),([1],1)]⟩
def p61 : L := ⟨[([],-4),([1],-1)]⟩
def p62 : L := ⟨[([],-5),([1],-1),([5],-1)]⟩
def p63 : L := ⟨[([],5),([1],1),([5],1)]⟩
def p64 : L := ⟨[([],5),([1],1),([4],1)]⟩
def p65 : L := ⟨[([],4),([1],1),([3],1)]⟩
def p66 : L := ⟨[([],-4),([1],-1),([3],-1)]⟩
def p67 : L := ⟨[([],-5),([1],-1),([3],-1)]⟩
def p68 : L := ⟨[([],5),([1],1),([3],1)]⟩
def p69 : L := ⟨[([],-6),([1],-1),([3],-1),([5],-1)]⟩
def p70 : L := ⟨[([],6),([1],1),([3],1),([5],1)]⟩
def p71 : L := ⟨[([],5),([1],1)]⟩
def p72 : L := ⟨[([],6),([1],1),([5],1)]⟩
def p73 : L := ⟨[([],6),([1],1),([4],1)]⟩
def p74 : L := ⟨[([],5),([1],1),([2],1)]⟩
def p75 : L := ⟨[([],4),([1],1),([2],1)]⟩
def p76 : L := ⟨[([],-5),([1],-1),([2],-1)]⟩
def p77 : L := ⟨[([],-4),([1],-1),([2],-1)]⟩
def p78 : L := ⟨[([],6),([1],1),([2],1),([4],1)]⟩
def p79 : L := ⟨[([],6),([1],1),([2],1)]⟩
def p80 : L := ⟨[([],7),([1],1),([2],1),([4],1)]⟩
def p81 : L := ⟨[([],-2),([0],-1)]⟩
def p82 : L := ⟨[([],2),([0],1)]⟩
def p83 : L := ⟨[([],4),([0],2),([0,5],1),([5],2)]⟩
def p84 : L := ⟨[([],6),([0],3),([0,5],1),([5],2)]⟩
def p85 : L := ⟨[([],3),([0],1)]⟩
def p86 : L := ⟨[([],-3),([0],-1)]⟩
def p87 : L := ⟨[([],5),([0],2),([0,5],1),([5],2)]⟩
def p88 : L := ⟨[([],7),([0],3),([0,5],1),([5],2)]⟩
def p89 : L := ⟨[([],4),([0],1),([2],1)]⟩
def p90 : L := ⟨[([],-4),([0],-1),([2],-1)]⟩
def p91 : L := ⟨[([],6),([0],2),([0,5],1),([2],1),([5],2)]⟩
def p92 : L := ⟨[([],8),([0],3),([0,5],1),([2],1),([5],2)]⟩
def p93 : L := ⟨[([],4),([0],1),([5],1)]⟩
def p94 : L := ⟨[([],6),([0],2),([0,5],1),([5],3)]⟩
def p95 : L := ⟨[([],8),([0],3),([0,5],1),([5],3)]⟩
def p96 : L := ⟨[([],4),([0],1)]⟩
def p97 : L := ⟨[([],-4),([0],-1)]⟩
def p98 : L := ⟨[([],5),([0],1),([5],1)]⟩
def p99 : L := ⟨[([],7),([0],2),([0,5],1),([5],3)]⟩
def p100 : L := ⟨[([],9),([0],3),([0,5],1),([5],3)]⟩
def p101 : L := ⟨[([],5),([0],1),([2],1)]⟩
def p102 : L := ⟨[([],-5),([0],-1),([2],-1)]⟩
def p103 : L := ⟨[([],6),([0],1),([2],1),([5],1)]⟩
def p104 : L := ⟨[([],8),([0],2),([0,5],1),([2],1),([5],3)]⟩
def p105 : L := ⟨[([],10),([0],3),([0,5],1),([2],1),([5],3)]⟩
def p106 : L := ⟨[([],4),([0],1),([1],1)]⟩
def p107 : L := ⟨[([],-4),([0],-1),([1],-1)]⟩
def p108 : L := ⟨[([],5),([0],1),([1],1)]⟩
def p109 : L := ⟨[([],-5),([0],-1),([1],-1)]⟩
def p110 : L := ⟨[([],6),([0],1),([1],1),([2],1)]⟩
def p111 : L := ⟨[([],-6),([0],-1),([1],-1),([2],-1)]⟩
def tab0 : List Row := [
⟨⟨p0,0,p1,0,p0,0⟩,[0],o16,(.via (.endpt 1 o9)),(.via (.endpt 0 o6)),(.via (.ref 0 o21 true)),(.via (.endpt 0 o0))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof0 : meets 1 0 0 0 1 0 tab0 = true := by decide +kernel
def tab1 : List Row := [
⟨⟨p0,0,p1,0,p0,p1⟩,[0],o16,(.via (.endpt 1 o9)),(.via (.endpt 0 o6)),(.via (.ref 0 o6 true)),(.via (.ref 0 o14 true))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof1 : meets 1 0 0 0 1 1 tab1 = true := by decide +kernel
def tab2 : List Row := [
⟨⟨p0,0,p1,0,p0,p2⟩,[0],o16,(.via (.endpt 1 o9)),(.via (.endpt 0 o6)),(.via (.ref 0 o6 true)),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof2 : meets 1 0 0 0 1 2 tab2 = true := by decide +kernel
def tab3 : List Row := [
⟨⟨p0,0,p3,0,p4,0⟩,[0],o16,(.via (.endpt 1 o9)),(.via (.endpt 0 o6)),(.via (.ref 0 o6 true)),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof3 : meets 1 0 0 0 2 0 tab3 = true := by decide +kernel
def tab4 : List Row := [
⟨⟨p0,0,p3,0,p4,p1⟩,[0],o16,(.via (.endpt 1 o9)),(.via (.endpt 0 o6)),(.via (.ref 0 o6 true)),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof4 : meets 1 0 0 0 2 1 tab4 = true := by decide +kernel
def tab5 : List Row := [
⟨⟨p0,0,p3,0,p4,p2⟩,[0],o16,(.via (.endpt 1 o9)),(.via (.endpt 0 o6)),(.via (.ref 0 o6 true)),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof5 : meets 1 0 0 0 2 2 tab5 = true := by decide +kernel
def tab6 : List Row := [
⟨⟨p0,p1,0,p0,0,0⟩,[0],o12,(.via (.endpt 1 o8)),(.via (.endpt 0 o6)),(.via (.endpt 0 o0)),(.via (.ref 0 o14 true))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof6 : meets 1 0 0 1 0 0 tab6 = true := by decide +kernel
def tab7 : List Row := [
⟨⟨p0,p1,0,p0,0,p1⟩,[0],o12,(.via (.endpt 1 o8)),(.via (.endpt 0 o6)),(.via (.ref 0 o5 true)),(.via (.ref 0 o6 true))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof7 : meets 1 0 0 1 0 1 tab7 = true := by decide +kernel
def tab8 : List Row := [
⟨⟨p0,p1,0,p0,0,p2⟩,[0],o12,(.via (.endpt 1 o8)),(.via (.endpt 0 o6)),(.via (.endpt 0 o10)),(.via (.ref 0 o6 true))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof8 : meets 1 0 0 1 0 2 tab8 = true := by decide +kernel
def tab9 : List Row := [
⟨⟨p0,p1,p1,p0,p0,0⟩,[0],o16,(.via (.endpt 1 o9)),(.via (.endpt 0 o6)),(.via (.ref 1 o23 true)),(.via (.ref 1 o23 false))⟩,
⟨⟨0,p0,p1,p1,p0,0⟩,[0,2],o22,(.via (.ref 0 o23 false)),(.via (.ref 0 o23 true)),(.via (.ref 0 o7 true)),(.via (.ref 0 o7 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof9 : meets 1 0 0 1 1 0 tab9 = true := by decide +kernel
def tab10 : List Row := [
⟨⟨p0,p1,p1,p0,p0,p1⟩,[0],o16,(.via (.endpt 1 o9)),(.via (.endpt 0 o6)),(.via (.ref 1 o0 false)),(.via (.ref 1 o7 true))⟩,
⟨⟨0,p0,p5,p1,p0,p0⟩,[0,2],o22,(.via (.endpt 2 o22)),(.via (.ref 2 o0 false)),(.via (.ref 0 o7 true)),(.via (.ref 3 o0 false))⟩,
⟨⟨0,p0,p5,p0,p1,p6⟩,[2,1],o2,(.via (.ref 4 o23 true)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.via (.ray o2 false true (.ref 3 o3 false) (.ref 2 o2 false) (.ref 3 o11 true)))⟩,
⟨⟨p5,p1,p6,p1,p1,p1⟩,[3,0,2],o22,(.via (.ray o11 true true (.ray o4 false false (.ref 3 o3 false) (.ref 2 o2 false) (.ref 3 o11 true)) (.ref 3 o11 true) (.ray o5 false true (.ref 3 o3 false) (.ref 2 o2 false) (.ref 3 o11 true)))),(.via (.ray o3 false false (.ref 3 o3 false) (.ref 2 o2 false) (.ref 3 o11 true))),(.via (.ref 3 o6 true)),(.via (.ref 1 o0 false))⟩,
⟨⟨0,p1,p6,p0,p1,0⟩,[1,2],o22,(.via (.ref 2 o0 false)),(.via (.endpt 2 o22)),(.via (.endpt 1 o17)),(.via (.ref 2 o23 true))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof10 : meets 1 0 0 1 1 1 tab10 = true := by decide +kernel
def tab11 : List Row := [
⟨⟨p0,p1,p1,p0,p0,p2⟩,[0],o16,(.via (.endpt 1 o9)),(.via (.endpt 0 o6)),(.via (.ref 1 o0 false)),(.via (.ref 1 o7 true))⟩,
⟨⟨0,p0,p7,p1,p0,p8⟩,[0,2],o22,(.via (.endpt 2 o22)),(.via (.ref 2 o0 false)),(.via (.ref 0 o7 true)),(.out o1)⟩,
⟨⟨0,p0,p7,p0,p1,p9⟩,[2,1],o2,(.via (.ref 3 o23 true)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.out o1)⟩,
⟨⟨0,p1,p9,p0,p1,0⟩,[1,2],o22,(.via (.ref 2 o0 false)),(.via (.endpt 2 o22)),(.via (.endpt 1 o17)),(.via (.ref 2 o23 true))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof11 : meets 1 0 0 1 1 2 tab11 = true := by decide +kernel
def tab12 : List Row := [
⟨⟨p0,p1,p3,p0,p4,0⟩,[0],o16,(.via (.endpt 1 o9)),(.via (.endpt 0 o6)),(.via (.ref 1 o6 true)),(.out o3)⟩,
⟨⟨0,p0,p3,p1,p4,0⟩,[0,2],o22,(.via (.endpt 2 o22)),(.via (.endpt 2 o0)),(.via (.ref 0 o6 true)),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof12 : meets 1 0 0 1 2 0 tab12 = true := by decide +kernel
def tab13 : List Row := [
⟨⟨p0,p1,p3,p0,p4,p1⟩,[0],o16,(.via (.endpt 1 o9)),(.via (.endpt 0 o6)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨0,p0,p10,p1,p4,p0⟩,[0,2],o22,(.via (.endpt 2 o22)),(.via (.ref 2 o0 false)),(.via (.ref 0 o0 false)),(.out o3)⟩,
⟨⟨0,p0,p10,p0,p3,p11⟩,[2,1],o2,(.via (.ref 3 o0 false)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.out o1)⟩,
⟨⟨0,p1,p11,p0,p3,0⟩,[1,2],o22,(.via (.ref 2 o0 false)),(.via (.endpt 2 o22)),(.via (.endpt 1 o17)),(.out o9)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof13 : meets 1 0 0 1 2 1 tab13 = true := by decide +kernel
def tab14 : List Row := [
⟨⟨p0,p1,p3,p0,p4,p2⟩,[0],o16,(.via (.endpt 1 o9)),(.via (.endpt 0 o6)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨0,p0,p12,p1,p4,p8⟩,[0,2],o22,(.via (.endpt 2 o22)),(.via (.ref 2 o0 false)),(.via (.ref 0 o0 false)),(.out o1)⟩,
⟨⟨0,p0,p12,p0,p3,p13⟩,[2,1],o2,(.via (.ref 3 o0 false)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.out o1)⟩,
⟨⟨0,p1,p13,p0,p3,0⟩,[1,2],o22,(.via (.ref 2 o0 false)),(.via (.endpt 2 o22)),(.via (.endpt 1 o17)),(.out o9)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof14 : meets 1 0 0 1 2 2 tab14 = true := by decide +kernel
def tab15 : List Row := [
⟨⟨p0,p14,0,p15,0,0⟩,[0],o12,(.via (.endpt 1 o8)),(.via (.endpt 0 o6)),(.out o5),(.via (.ref 0 o6 true))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof15 : meets 1 0 0 2 0 0 tab15 = true := by decide +kernel
def tab16 : List Row := [
⟨⟨p0,p14,0,p15,0,p1⟩,[0],o12,(.via (.endpt 1 o8)),(.via (.endpt 0 o6)),(.out o5),(.via (.ref 0 o6 true))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof16 : meets 1 0 0 2 0 1 tab16 = true := by decide +kernel
def tab17 : List Row := [
⟨⟨p0,p14,0,p15,0,p2⟩,[0],o12,(.via (.endpt 1 o8)),(.via (.endpt 0 o6)),(.out o0),(.via (.ref 0 o6 true))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof17 : meets 1 0 0 2 0 2 tab17 = true := by decide +kernel
def tab18 : List Row := [
⟨⟨p0,p14,p1,p15,p0,0⟩,[0],o16,(.via (.endpt 1 o9)),(.via (.endpt 0 o6)),(.out o5),(.via (.ref 1 o6 true))⟩,
⟨⟨0,p14,p0,p15,p1,0⟩,[0,3],o16,(.via (.endpt 3 o16)),(.via (.endpt 3 o1)),(.out o5),(.via (.ref 0 o6 true))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof18 : meets 1 0 0 2 1 0 tab18 = true := by decide +kernel
def tab19 : List Row := [
⟨⟨p0,p14,p1,p15,p0,p1⟩,[0],o16,(.via (.endpt 1 o9)),(.via (.endpt 0 o6)),(.out o5),(.via (.ref 1 o0 false))⟩,
⟨⟨0,p14,p0,p16,p1,p0⟩,[1,3],o1,(.via (.ref 2 o0 false)),(.via (.endpt 3 o1)),(.out o5),(.via (.ref 0 o0 false))⟩,
⟨⟨0,p15,p1,p16,p1,p16⟩,[3,0],o13,(.via (.ref 1 o0 false)),(.via (.ref 3 o0 false)),(.out o19),(.via (.endpt 0 o13))⟩,
⟨⟨0,p15,p1,p17,p0,0⟩,[0,3],o1,(.via (.endpt 3 o1)),(.via (.ref 2 o0 false)),(.out o11),(.via (.endpt 0 o6))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof19 : meets 1 0 0 2 1 1 tab19 = true := by decide +kernel
def tab20 : List Row := [
⟨⟨p0,p14,p1,p15,p0,p2⟩,[0],o16,(.via (.endpt 1 o9)),(.via (.endpt 0 o6)),(.out o0),(.via (.ref 1 o0 false))⟩,
⟨⟨0,p14,p0,p18,p1,p8⟩,[1,3],o1,(.via (.ref 2 o0 false)),(.via (.endpt 3 o1)),(.out o5),(.via (.ref 0 o0 false))⟩,
⟨⟨0,p15,p1,p18,p1,p18⟩,[3,0],o13,(.via (.ref 1 o0 false)),(.via (.ref 3 o0 false)),(.out o19),(.via (.endpt 0 o13))⟩,
⟨⟨0,p15,p1,p19,p0,0⟩,[0,3],o1,(.via (.endpt 3 o1)),(.via (.ref 2 o0 false)),(.out o11),(.via (.endpt 0 o6))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof20 : meets 1 0 0 2 1 2 tab20 = true := by decide +kernel
def tab21 : List Row := [
⟨⟨p0,p14,p3,p15,p4,0⟩,[0],o16,(.via (.endpt 1 o9)),(.via (.endpt 0 o6)),(.out o5),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof21 : meets 1 0 0 2 2 0 tab21 = true := by decide +kernel
def tab22 : List Row := [
⟨⟨p0,p14,p3,p15,p4,p1⟩,[0],o16,(.via (.endpt 1 o9)),(.via (.endpt 0 o6)),(.out o5),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof22 : meets 1 0 0 2 2 1 tab22 = true := by decide +kernel
def tab23 : List Row := [
⟨⟨p0,p14,p3,p15,p4,p2⟩,[0],o16,(.via (.endpt 1 o9)),(.via (.endpt 0 o6)),(.out o0),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof23 : meets 1 0 0 2 2 2 tab23 = true := by decide +kernel
def tab24 : List Row := [
⟨⟨p0,0,p5,0,p0,0⟩,[1],o0,(.via (.ref 0 o21 false)),(.via (.endpt 0 o9)),(.via (.ref 0 o21 true)),(.via (.ref 0 o21 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof24 : meets 1 0 1 0 1 0 tab24 = true := by decide +kernel
def tab25 : List Row := [
⟨⟨p0,0,p5,0,p0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.endpt 1 o1)),(.via (.endpt 1 o20))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof25 : meets 1 0 1 0 1 1 tab25 = true := by decide +kernel
def tab26 : List Row := [
⟨⟨p0,0,p5,0,p0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.endpt 1 o1)),(.via (.endpt 1 o20))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof26 : meets 1 0 1 0 1 2 tab26 = true := by decide +kernel
def tab27 : List Row := [
⟨⟨p0,0,p10,0,p4,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 0 o0 false)),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof27 : meets 1 0 1 0 2 0 tab27 = true := by decide +kernel
def tab28 : List Row := [
⟨⟨p0,0,p10,0,p4,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.endpt 1 o1)),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof28 : meets 1 0 1 0 2 1 tab28 = true := by decide +kernel
def tab29 : List Row := [
⟨⟨p0,0,p10,0,p4,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.endpt 1 o1)),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof29 : meets 1 0 1 0 2 2 tab29 = true := by decide +kernel
def tab30 : List Row := [
⟨⟨p0,p1,p1,p0,0,0⟩,[1],o0,(.via (.ref 0 o1 true)),(.via (.endpt 0 o9)),(.via (.endpt 1 o12)),(.via (.ref 0 o2 true))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof30 : meets 1 0 1 1 0 0 tab30 = true := by decide +kernel
def tab31 : List Row := [
⟨⟨p0,p1,p1,p0,0,p1⟩,[1],o0,(.via (.ref 0 o1 true)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.ref 0 o14 true))⟩,
⟨⟨0,p0,p5,p1,0,p0⟩,[2,1],o0,(.via (.ref 1 o21 false)),(.via (.ref 1 o21 true)),(.via (.ref 0 o0 false)),(.via (.ref 1 o21 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof31 : meets 1 0 1 1 0 1 tab31 = true := by decide +kernel
def tab32 : List Row := [
⟨⟨p0,p1,p1,p0,0,p2⟩,[1],o0,(.via (.ref 0 o1 true)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o18))⟩,
⟨⟨0,p0,p7,p1,0,p8⟩,[2,1],o0,(.via (.ref 2 o0 false)),(.via (.ref 3 o0 false)),(.via (.ref 0 o0 false)),(.out o1)⟩,
⟨⟨0,p1,p9,p1,0,p1⟩,[2,1],o21,(.via (.ref 1 o0 false)),(.via (.ref 2 o21 true)),(.via (.endpt 1 o21)),(.via (.ref 3 o21 true))⟩,
⟨⟨0,p0,p7,p0,0,p8⟩,[2,1],o2,(.via (.ref 2 o21 true)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.out o1)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof32 : meets 1 0 1 1 0 2 tab32 = true := by decide +kernel
def tab33 : List Row := [
⟨⟨p0,p1,p5,p0,p0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o23 true)),(.via (.ref 2 o0 false))⟩,
⟨⟨0,p0,p5,p1,p0,0⟩,[1,2],o0,(.via (.ref 3 o0 false)),(.via (.ref 0 o23 true)),(.via (.ref 0 o0 false)),(.via (.ref 3 o23 true))⟩,
⟨⟨p1,p1,p6,p0,p1,0⟩,[1,2],o23,(.via (.ref 4 o0 false)),(.via (.endpt 2 o23)),(.via (.ref 3 o23 true)),(.via (.ref 0 o0 false))⟩,
⟨⟨0,p1,p6,p1,p0,p5⟩,[2,1],o21,(.via (.ref 1 o23 true)),(.via (.ref 2 o23 true)),(.via (.endpt 1 o21)),(.via (.ray o2 true true (.ref 4 o20 false) (.ref 3 o2 true) (.ref 4 o12 true)))⟩,
⟨⟨p0,p0,p5,p0,p0,p6⟩,[0,1,2],o23,(.via (.ref 2 o0 false)),(.via (.ref 4 o1 true)),(.via (.ray o20 false false (.ref 4 o20 false) (.ref 3 o2 true) (.ref 4 o12 true))),(.via (.ray o12 true true (.ray o4 false false (.ref 4 o20 false) (.ref 3 o2 true) (.ref 4 o12 true)) (.ref 4 o12 true) (.ray o5 false true (.ref 4 o20 false) (.ref 3 o2 true) (.ref 4 o12 true))))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof33 : meets 1 0 1 1 1 0 tab33 = true := by decide +kernel
def tab34 : List Row := [
⟨⟨p0,p1,p5,p0,p0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.ref 2 o16 true))⟩,
⟨⟨0,p0,p20,p1,p0,p0⟩,[2,1],o0,(.via (.ref 3 o0 false)),(.via (.ref 3 o0 true)),(.via (.ref 0 o0 false)),(.via (.ref 4 o0 false))⟩,
⟨⟨p1,p1,p6,p6,p1,p0⟩,[1,3],o7,(.via (.ref 5 o0 false)),(.via (.ref 0 o16 true)),(.via (.ref 5 o16 true)),(.via (.ref 0 o0 false))⟩,
⟨⟨0,p1,p21,p1,p0,p5⟩,[2,1],o21,(.via (.ref 1 o0 false)),(.via (.ref 1 o0 true)),(.via (.endpt 1 o21)),(.via (.ray o2 true true (.ref 4 o3 false) (.ref 3 o2 true) (.ref 5 o12 true)))⟩,
⟨⟨p20,p5,p21,p1,p1,p1⟩,[3,2,1],o0,(.out o20),(.via (.ray o3 false false (.ref 4 o3 false) (.ref 3 o2 true) (.ref 5 o12 true))),(.via (.ref 5 o17 true)),(.via (.ref 1 o0 false))⟩,
⟨⟨p0,p0,p5,p6,p0,p21⟩,[0,1,3],o7,(.via (.ref 2 o16 true)),(.via (.ref 4 o22 true)),(.via (.ref 6 o0 false)),(.via (.ray o12 true true (.ray o4 false false (.ref 4 o3 false) (.ref 3 o2 true) (.ref 5 o12 true)) (.ref 5 o12 true) (.ray o5 false true (.ref 4 o3 false) (.ref 3 o2 true) (.ref 5 o12 true))))⟩,
⟨⟨p0,p1,p0,p5,p22,p20⟩,[2,0,1,3],o7,(.via (.ref 6 o5 true)),(.out o18),(.via (.ref 5 o0 false)),(.out o13)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof34 : meets 1 0 1 1 1 1 tab34 = true := by decide +kernel
def tab35 : List Row := [
⟨⟨p0,p1,p5,p0,p0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨0,p0,p23,p1,p0,p8⟩,[2,1],o0,(.via (.ref 3 o0 false)),(.via (.ref 4 o0 false)),(.via (.ref 0 o0 false)),(.out o1)⟩,
⟨⟨p1,p1,p6,p9,p1,p8⟩,[1,3],o7,(.via (.ref 5 o0 false)),(.via (.endpt 3 o7)),(.out o19),(.via (.ref 0 o0 false))⟩,
⟨⟨0,p1,p24,p1,p0,p5⟩,[2,1],o21,(.via (.ref 1 o0 false)),(.via (.ref 6 o0 false)),(.via (.endpt 1 o21)),(.via (.ray o2 true true (.ref 7 o0 false) (.ref 3 o2 true) (.ref 5 o12 true)))⟩,
⟨⟨0,p0,p23,p0,p1,p9⟩,[2,1],o2,(.via (.ref 6 o0 false)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.out o1)⟩,
⟨⟨p0,p0,p5,p9,p0,p24⟩,[0,1,3],o7,(.via (.ref 2 o0 false)),(.via (.ref 7 o14 true)),(.out o19),(.via (.ray o12 true true (.ray o4 false false (.ref 7 o0 false) (.ref 3 o2 true) (.ref 5 o12 true)) (.ref 5 o12 true) (.ray o5 false true (.ref 7 o0 false) (.ref 3 o2 true) (.ref 5 o12 true))))⟩,
⟨⟨0,p1,p24,p0,p1,p1⟩,[2,1],o23,(.via (.ref 4 o0 false)),(.via (.ref 3 o0 false)),(.via (.endpt 1 o23)),(.via (.ref 7 o4 true))⟩,
⟨⟨p7,p24,p23,p1,p0,p0⟩,[2,1,3],o4,(.out o14),(.via (.ref 5 o14 true)),(.via (.ref 6 o3 true)),(.via (.ray o0 false false (.ref 7 o0 false) (.ref 3 o2 true) (.ref 5 o12 true)))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof35 : meets 1 0 1 1 1 2 tab35 = true := by decide +kernel
def tab36 : List Row := [
⟨⟨p0,p1,p10,p0,p4,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨0,p0,p10,p1,p4,0⟩,[1,2],o0,(.via (.ref 2 o0 false)),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.out o3)⟩,
⟨⟨0,p1,p11,p1,p4,p10⟩,[2,1],o21,(.via (.ref 1 o0 false)),(.via (.ref 3 o0 false)),(.via (.endpt 1 o21)),(.out o13)⟩,
⟨⟨0,p1,p11,p0,p3,p1⟩,[0,2],o0,(.via (.endpt 2 o0)),(.via (.ref 2 o0 false)),(.via (.endpt 0 o7)),(.out o9)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof36 : meets 1 0 1 1 2 0 tab36 = true := by decide +kernel
def tab37 : List Row := [
⟨⟨p0,p1,p10,p0,p4,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨0,p0,p25,p1,p4,p0⟩,[2,1],o0,(.via (.ref 2 o0 false)),(.via (.ref 2 o0 true)),(.via (.ref 0 o0 false)),(.out o3)⟩,
⟨⟨0,p1,p26,p1,p4,p10⟩,[2,1],o21,(.via (.ref 1 o0 false)),(.via (.ref 1 o0 true)),(.via (.endpt 1 o21)),(.out o13)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof37 : meets 1 0 1 1 2 1 tab37 = true := by decide +kernel
def tab38 : List Row := [
⟨⟨p0,p1,p10,p0,p4,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨0,p0,p27,p1,p4,p8⟩,[2,1],o0,(.via (.ref 2 o0 false)),(.via (.ref 3 o0 false)),(.via (.ref 0 o0 false)),(.out o1)⟩,
⟨⟨0,p1,p28,p1,p4,p10⟩,[2,1],o21,(.via (.ref 1 o0 false)),(.via (.ref 4 o0 false)),(.via (.endpt 1 o21)),(.out o13)⟩,
⟨⟨0,p0,p27,p0,p3,p13⟩,[2,1],o2,(.via (.ref 4 o0 false)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.out o1)⟩,
⟨⟨0,p1,p28,p0,p3,p1⟩,[2,1],o23,(.via (.ref 3 o0 false)),(.via (.ref 2 o0 false)),(.via (.endpt 1 o23)),(.out o9)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof38 : meets 1 0 1 1 2 2 tab38 = true := by decide +kernel
def tab39 : List Row := [
⟨⟨p0,p14,p1,p15,0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof39 : meets 1 0 1 2 0 0 tab39 = true := by decide +kernel
def tab40 : List Row := [
⟨⟨p0,p14,p1,p15,0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof40 : meets 1 0 1 2 0 1 tab40 = true := by decide +kernel
def tab41 : List Row := [
⟨⟨p0,p14,p1,p15,0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof41 : meets 1 0 1 2 0 2 tab41 = true := by decide +kernel
def tab42 : List Row := [
⟨⟨p0,p14,p5,p15,p0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.via (.ref 1 o0 false))⟩,
⟨⟨p1,p14,p6,p15,p1,0⟩,[1,3],o7,(.via (.ray o17 true true (.ray o4 false false (.endpt 2 o3) (.endpt 2 o5) (.ref 1 o17 true)) (.ref 1 o17 true) (.ray o5 false true (.endpt 2 o3) (.endpt 2 o5) (.ref 1 o17 true)))),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof42 : meets 1 0 1 2 1 0 tab42 = true := by decide +kernel
def tab43 : List Row := [
⟨⟨p0,p14,p5,p15,p0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.via (.ref 1 o0 false))⟩,
⟨⟨p1,p14,p6,p16,p1,p0⟩,[1,3],o7,(.via (.ray o17 true true (.ray o4 false false (.endpt 2 o3) (.endpt 2 o5) (.ref 1 o17 true)) (.ref 1 o17 true) (.ray o5 false true (.endpt 2 o3) (.endpt 2 o5) (.ref 1 o17 true)))),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof43 : meets 1 0 1 2 1 1 tab43 = true := by decide +kernel
def tab44 : List Row := [
⟨⟨p0,p14,p5,p15,p0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.via (.ref 1 o0 false))⟩,
⟨⟨p1,p14,p6,p18,p1,p8⟩,[1,3],o7,(.via (.ray o17 true true (.ray o4 false false (.endpt 2 o3) (.endpt 2 o5) (.ref 1 o17 true)) (.ref 1 o17 true) (.ray o5 false true (.endpt 2 o3) (.endpt 2 o5) (.ref 1 o17 true)))),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof44 : meets 1 0 1 2 1 2 tab44 = true := by decide +kernel
def tab45 : List Row := [
⟨⟨p0,p14,p10,p15,p4,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof45 : meets 1 0 1 2 2 0 tab45 = true := by decide +kernel
def tab46 : List Row := [
⟨⟨p0,p14,p10,p15,p4,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof46 : meets 1 0 1 2 2 1 tab46 = true := by decide +kernel
def tab47 : List Row := [
⟨⟨p0,p14,p10,p15,p4,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof47 : meets 1 0 1 2 2 2 tab47 = true := by decide +kernel
def tab48 : List Row := [
⟨⟨p0,0,p29,0,p0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 0 o21 true)),(.via (.endpt 1 o17))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof48 : meets 1 0 2 0 1 0 tab48 = true := by decide +kernel
def tab49 : List Row := [
⟨⟨p0,0,p29,0,p0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.endpt 1 o1)),(.via (.endpt 1 o20))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof49 : meets 1 0 2 0 1 1 tab49 = true := by decide +kernel
def tab50 : List Row := [
⟨⟨p0,0,p29,0,p0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.endpt 1 o1)),(.via (.endpt 1 o20))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof50 : meets 1 0 2 0 1 2 tab50 = true := by decide +kernel
def tab51 : List Row := [
⟨⟨p0,0,p30,0,p4,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 0 o0 false)),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof51 : meets 1 0 2 0 2 0 tab51 = true := by decide +kernel
def tab52 : List Row := [
⟨⟨p0,0,p30,0,p4,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.endpt 1 o1)),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof52 : meets 1 0 2 0 2 1 tab52 = true := by decide +kernel
def tab53 : List Row := [
⟨⟨p0,0,p30,0,p4,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.endpt 1 o1)),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof53 : meets 1 0 2 0 2 2 tab53 = true := by decide +kernel
def tab54 : List Row := [
⟨⟨p0,p1,p31,p0,0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.endpt 1 o12)),(.via (.ref 0 o2 true))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof54 : meets 1 0 2 1 0 0 tab54 = true := by decide +kernel
def tab55 : List Row := [
⟨⟨p0,p1,p31,p0,0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o18))⟩,
⟨⟨0,p0,p29,p1,0,p0⟩,[2,1],o0,(.via (.ref 2 o0 false)),(.via (.ref 1 o21 true)),(.via (.ref 0 o0 false)),(.via (.ref 3 o0 false))⟩,
⟨⟨0,p1,p32,p1,0,p31⟩,[2,1],o21,(.via (.ref 1 o0 false)),(.via (.ref 3 o21 true)),(.via (.endpt 1 o21)),(.out o15)⟩,
⟨⟨0,p31,p32,p1,0,p1⟩,[2,1],o21,(.out o20),(.via (.ref 2 o21 true)),(.via (.endpt 1 o21)),(.via (.ref 1 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof55 : meets 1 0 2 1 0 1 tab55 = true := by decide +kernel
def tab56 : List Row := [
⟨⟨p0,p1,p31,p0,0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o18))⟩,
⟨⟨0,p0,p33,p1,0,p8⟩,[2,1],o0,(.via (.ref 2 o0 false)),(.via (.ref 3 o0 false)),(.via (.ref 0 o0 false)),(.out o1)⟩,
⟨⟨0,p1,p34,p1,0,p31⟩,[2,1],o21,(.via (.ref 1 o0 false)),(.via (.ref 4 o0 false)),(.via (.endpt 1 o21)),(.out o15)⟩,
⟨⟨0,p0,p33,p0,0,p8⟩,[2,1],o2,(.via (.ref 4 o0 false)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.out o1)⟩,
⟨⟨0,p1,p34,p0,0,p31⟩,[2,1],o23,(.via (.ref 3 o0 false)),(.via (.ref 2 o0 false)),(.via (.endpt 1 o23)),(.out o15)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof56 : meets 1 0 2 1 0 2 tab56 = true := by decide +kernel
def tab57 : List Row := [
⟨⟨p0,p1,p29,p0,p0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o23 true)),(.via (.ref 2 o0 false))⟩,
⟨⟨0,p0,p29,p1,p0,0⟩,[1,2],o0,(.via (.ref 3 o0 false)),(.via (.ref 0 o23 true)),(.via (.ref 0 o0 false)),(.via (.ref 3 o23 true))⟩,
⟨⟨p31,p1,p32,p0,p1,0⟩,[1,2],o23,(.out o22),(.via (.endpt 2 o23)),(.via (.ref 3 o23 true)),(.via (.ref 0 o0 false))⟩,
⟨⟨0,p1,p32,p1,p0,p29⟩,[2,1],o21,(.via (.ref 1 o23 true)),(.via (.ref 2 o23 true)),(.via (.endpt 1 o21)),(.out o15)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof57 : meets 1 0 2 1 1 0 tab57 = true := by decide +kernel
def tab58 : List Row := [
⟨⟨p0,p1,p29,p0,p0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨0,p0,p35,p1,p0,p0⟩,[2,1],o0,(.via (.ref 3 o0 false)),(.via (.ref 4 o0 false)),(.via (.ref 0 o0 false)),(.via (.ref 5 o0 false))⟩,
⟨⟨p31,p1,p32,p6,p1,p0⟩,[1,3],o7,(.out o22),(.via (.endpt 3 o7)),(.via (.ref 6 o0 false)),(.via (.ref 0 o0 false))⟩,
⟨⟨0,p1,p36,p1,p0,p29⟩,[2,1],o21,(.via (.ref 1 o0 false)),(.via (.ref 7 o0 false)),(.via (.endpt 1 o21)),(.out o15)⟩,
⟨⟨0,p0,p35,p0,p1,p6⟩,[2,1],o2,(.via (.ref 7 o0 false)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.via (.ray o2 false true (.ref 5 o3 false) (.ref 4 o2 false) (.ref 6 o3 false)))⟩,
⟨⟨p35,p29,p36,p1,p1,p1⟩,[3,2,1],o0,(.out o20),(.via (.ray o3 false false (.ref 5 o3 false) (.ref 4 o2 false) (.ref 6 o3 false))),(.via (.ref 6 o1 false)),(.via (.ref 1 o0 false))⟩,
⟨⟨p35,p0,p32,p5,p0,p1⟩,[2,1,3],o7,(.out o22),(.via (.ray o3 false true (.ray o4 false false (.ref 5 o3 false) (.ref 4 o2 false) (.ref 6 o3 false)) (.ref 6 o3 false) (.ray o5 false true (.ref 5 o3 false) (.ref 4 o2 false) (.ref 6 o3 false)))),(.via (.ref 2 o0 false)),(.via (.ref 5 o1 false))⟩,
⟨⟨0,p1,p36,p0,p1,p31⟩,[2,1],o23,(.via (.ref 4 o0 false)),(.via (.ref 3 o0 false)),(.via (.endpt 1 o23)),(.out o15)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof58 : meets 1 0 2 1 1 1 tab58 = true := by decide +kernel
def tab59 : List Row := [
⟨⟨p0,p1,p29,p0,p0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨0,p0,p37,p1,p0,p8⟩,[2,1],o0,(.via (.ref 3 o0 false)),(.via (.ref 4 o0 false)),(.via (.ref 0 o0 false)),(.out o1)⟩,
⟨⟨p31,p1,p32,p9,p1,p8⟩,[1,3],o7,(.out o22),(.via (.endpt 3 o7)),(.out o19),(.via (.ref 0 o0 false))⟩,
⟨⟨0,p1,p38,p1,p0,p29⟩,[2,1],o21,(.via (.ref 1 o0 false)),(.via (.ref 5 o0 false)),(.via (.endpt 1 o21)),(.out o15)⟩,
⟨⟨0,p0,p37,p0,p1,p9⟩,[2,1],o2,(.via (.ref 5 o0 false)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.out o1)⟩,
⟨⟨0,p1,p38,p0,p1,p31⟩,[2,1],o23,(.via (.ref 4 o0 false)),(.via (.ref 3 o0 false)),(.via (.endpt 1 o23)),(.out o15)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof59 : meets 1 0 2 1 1 2 tab59 = true := by decide +kernel
def tab60 : List Row := [
⟨⟨p0,p1,p30,p0,p4,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨0,p0,p30,p1,p4,0⟩,[1,2],o0,(.via (.ref 2 o0 false)),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.out o3)⟩,
⟨⟨0,p1,p39,p1,p4,p30⟩,[2,1],o21,(.via (.ref 1 o0 false)),(.via (.ref 3 o0 false)),(.via (.endpt 1 o21)),(.out o13)⟩,
⟨⟨0,p1,p39,p0,p3,p31⟩,[0,2],o0,(.via (.endpt 2 o0)),(.via (.ref 2 o0 false)),(.via (.endpt 0 o7)),(.out o9)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof60 : meets 1 0 2 1 2 0 tab60 = true := by decide +kernel
def tab61 : List Row := [
⟨⟨p0,p1,p30,p0,p4,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨0,p0,p40,p1,p4,p0⟩,[2,1],o0,(.via (.ref 2 o0 false)),(.via (.ref 3 o0 false)),(.via (.ref 0 o0 false)),(.out o3)⟩,
⟨⟨0,p1,p41,p1,p4,p30⟩,[2,1],o21,(.via (.ref 1 o0 false)),(.via (.ref 4 o0 false)),(.via (.endpt 1 o21)),(.out o13)⟩,
⟨⟨0,p0,p40,p0,p3,p11⟩,[2,1],o2,(.via (.ref 4 o0 false)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.out o1)⟩,
⟨⟨0,p1,p41,p0,p3,p31⟩,[2,1],o23,(.via (.ref 3 o0 false)),(.via (.ref 2 o0 false)),(.via (.endpt 1 o23)),(.out o9)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof61 : meets 1 0 2 1 2 1 tab61 = true := by decide +kernel
def tab62 : List Row := [
⟨⟨p0,p1,p30,p0,p4,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨0,p0,p42,p1,p4,p8⟩,[2,1],o0,(.via (.ref 2 o0 false)),(.via (.ref 3 o0 false)),(.via (.ref 0 o0 false)),(.out o1)⟩,
⟨⟨0,p1,p43,p1,p4,p30⟩,[2,1],o21,(.via (.ref 1 o0 false)),(.via (.ref 4 o0 false)),(.via (.endpt 1 o21)),(.out o13)⟩,
⟨⟨0,p0,p42,p0,p3,p13⟩,[2,1],o2,(.via (.ref 4 o0 false)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.out o1)⟩,
⟨⟨0,p1,p43,p0,p3,p31⟩,[2,1],o23,(.via (.ref 3 o0 false)),(.via (.ref 2 o0 false)),(.via (.endpt 1 o23)),(.out o9)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof62 : meets 1 0 2 1 2 2 tab62 = true := by decide +kernel
def tab63 : List Row := [
⟨⟨p0,p14,p31,p15,0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof63 : meets 1 0 2 2 0 0 tab63 = true := by decide +kernel
def tab64 : List Row := [
⟨⟨p0,p14,p31,p15,0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof64 : meets 1 0 2 2 0 1 tab64 = true := by decide +kernel
def tab65 : List Row := [
⟨⟨p0,p14,p31,p15,0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof65 : meets 1 0 2 2 0 2 tab65 = true := by decide +kernel
def tab66 : List Row := [
⟨⟨p0,p14,p29,p15,p0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.via (.ref 1 o0 false))⟩,
⟨⟨p31,p14,p32,p15,p1,0⟩,[1,3],o7,(.out o20),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof66 : meets 1 0 2 2 1 0 tab66 = true := by decide +kernel
def tab67 : List Row := [
⟨⟨p0,p14,p29,p15,p0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.via (.ref 1 o0 false))⟩,
⟨⟨p31,p14,p32,p16,p1,p0⟩,[1,3],o7,(.out o20),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof67 : meets 1 0 2 2 1 1 tab67 = true := by decide +kernel
def tab68 : List Row := [
⟨⟨p0,p14,p29,p15,p0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.via (.ref 1 o0 false))⟩,
⟨⟨p31,p14,p32,p18,p1,p8⟩,[1,3],o7,(.out o20),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof68 : meets 1 0 2 2 1 2 tab68 = true := by decide +kernel
def tab69 : List Row := [
⟨⟨p0,p14,p30,p15,p4,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof69 : meets 1 0 2 2 2 0 tab69 = true := by decide +kernel
def tab70 : List Row := [
⟨⟨p0,p14,p30,p15,p4,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof70 : meets 1 0 2 2 2 1 tab70 = true := by decide +kernel
def tab71 : List Row := [
⟨⟨p0,p14,p30,p15,p4,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof71 : meets 1 0 2 2 2 2 tab71 = true := by decide +kernel
def tab72 : List Row := [
⟨⟨p0,p1,p1,0,p0,0⟩,[1],o0,(.via (.ref 0 o1 true)),(.via (.endpt 0 o8)),(.via (.ref 0 o5 true)),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof72 : meets 1 1 0 0 1 0 tab72 = true := by decide +kernel
def tab73 : List Row := [
⟨⟨p0,p1,p1,0,p0,p1⟩,[1],o0,(.via (.ref 0 o20 false)),(.via (.endpt 0 o8)),(.via (.ref 1 o23 true)),(.via (.ref 0 o15 false))⟩,
⟨⟨p0,p0,p5,0,p0,p0⟩,[1,2],o0,(.via (.ref 1 o23 false)),(.via (.ref 0 o23 true)),(.via (.ref 0 o21 true)),(.via (.ref 1 o23 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof73 : meets 1 1 0 0 1 1 tab73 = true := by decide +kernel
def tab74 : List Row := [
⟨⟨p0,p1,p1,0,p0,p2⟩,[1],o0,(.via (.ref 0 o1 true)),(.via (.endpt 0 o8)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o18))⟩,
⟨⟨p0,p0,p7,0,p0,p8⟩,[1,2],o0,(.via (.ref 1 o2 true)),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.out o1)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof74 : meets 1 1 0 0 1 2 tab74 = true := by decide +kernel
def tab75 : List Row := [
⟨⟨p0,p1,p3,0,p4,0⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.via (.endpt 1 o12)),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof75 : meets 1 1 0 0 2 0 tab75 = true := by decide +kernel
def tab76 : List Row := [
⟨⟨p0,p1,p3,0,p4,p1⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨p0,p0,p10,0,p4,p0⟩,[1,2],o0,(.via (.ref 1 o2 true)),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof76 : meets 1 1 0 0 2 1 tab76 = true := by decide +kernel
def tab77 : List Row := [
⟨⟨p0,p1,p3,0,p4,p2⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨p0,p0,p12,0,p4,p8⟩,[1,2],o0,(.via (.ref 1 o2 true)),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.out o1)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof77 : meets 1 1 0 0 2 2 tab77 = true := by decide +kernel
def tab78 : List Row := [
⟨⟨p0,p5,0,p0,0,0⟩,[1],o0,(.via (.ref 0 o14 false)),(.via (.endpt 0 o8)),(.via (.ref 0 o14 false)),(.via (.ref 0 o14 true))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof78 : meets 1 1 0 1 0 0 tab78 = true := by decide +kernel
def tab79 : List Row := [
⟨⟨p0,p5,0,p0,0,p1⟩,[1],o0,(.via (.endpt 1 o14)),(.via (.endpt 0 o8)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o1))⟩,
⟨⟨p1,p6,p5,p1,0,p0⟩,[2,1],o0,(.via (.ray o23 true true (.ref 2 o0 false) (.ref 1 o23 true) (.ref 2 o23 true))),(.via (.ref 3 o0 false)),(.via (.ref 0 o0 false)),(.via (.ref 4 o23 true))⟩,
⟨⟨p1,p6,p5,p1,p0,p0⟩,[2,0,1],o14,(.via (.ray o23 true true (.ray o4 false false (.ref 2 o0 false) (.ref 1 o23 true) (.ref 2 o23 true)) (.ref 2 o23 true) (.ray o5 false true (.ref 2 o0 false) (.ref 1 o23 true) (.ref 2 o23 true)))),(.via (.ref 2 o21 true)),(.via (.ref 3 o22 true)),(.via (.ray o0 false false (.ref 2 o0 false) (.ref 1 o23 true) (.ref 2 o23 true)))⟩,
⟨⟨p0,p0,p5,p0,0,p0⟩,[2,1],o2,(.via (.ref 2 o17 true)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.via (.endpt 2 o11))⟩,
⟨⟨p1,0,p6,p1,0,p1⟩,[1,2],o11,(.via (.ref 1 o23 true)),(.via (.endpt 2 o11)),(.via (.endpt 1 o20)),(.via (.ref 1 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof79 : meets 1 1 0 1 0 1 tab79 = true := by decide +kernel
def tab80 : List Row := [
⟨⟨p0,p5,0,p0,0,p2⟩,[1],o0,(.via (.endpt 1 o14)),(.via (.endpt 0 o8)),(.via (.ray o18 true true (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false))),(.via (.endpt 1 o1))⟩,
⟨⟨0,p8,p2,p1,p6,p1⟩,[1,2],o0,(.out o14),(.via (.endpt 2 o0)),(.via (.endpt 1 o1)),(.via (.ray o0 false true (.ray o4 false false (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false)) (.ref 1 o0 false) (.ray o5 false true (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false))))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof80 : meets 1 1 0 1 0 2 tab80 = true := by decide +kernel
def tab81 : List Row := [
⟨⟨p0,p5,p1,p0,p0,0⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.via (.ref 1 o0 false)),(.via (.ref 2 o16 true))⟩,
⟨⟨p1,p6,p1,p1,p0,0⟩,[1,2],o6,(.via (.ref 3 o0 false)),(.via (.endpt 2 o6)),(.via (.ref 0 o0 false)),(.via (.ref 4 o0 false))⟩,
⟨⟨0,p5,p0,p0,p1,0⟩,[1,3],o1,(.via (.ref 4 o16 true)),(.via (.ref 0 o16 true)),(.via (.ref 4 o0 false)),(.via (.ref 0 o0 false))⟩,
⟨⟨p0,p5,p0,p0,p0,p5⟩,[0,1,2],o6,(.via (.ref 1 o0 false)),(.via (.ref 3 o1 true)),(.via (.ray o18 true true (.ray o4 false false (.ref 3 o14 false) (.ref 4 o15 false) (.ref 3 o18 true)) (.ref 3 o18 true) (.ray o5 false true (.ref 3 o14 false) (.ref 4 o15 false) (.ref 3 o18 true)))),(.via (.ray o14 false false (.ref 3 o14 false) (.ref 4 o15 false) (.ref 3 o18 true)))⟩,
⟨⟨p5,p6,p0,p1,p1,0⟩,[1,3],o15,(.via (.ray o15 false true (.ref 3 o14 false) (.ref 4 o15 false) (.ref 3 o18 true))),(.via (.endpt 3 o15)),(.via (.ref 2 o16 true)),(.via (.ref 1 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof81 : meets 1 1 0 1 1 0 tab81 = true := by decide +kernel
def tab82 : List Row := [
⟨⟨p0,p5,p1,p0,p0,p1⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.via (.ref 1 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨p1,p6,p20,p1,p0,p0⟩,[2,1],o0,(.via (.ray o23 true true (.ray o4 false false (.ref 1 o0 false) (.ref 2 o1 false) (.ref 1 o23 true)) (.ref 1 o23 true) (.ray o5 false true (.ref 1 o0 false) (.ref 2 o1 false) (.ref 1 o23 true)))),(.via (.ref 1 o21 true)),(.via (.ref 0 o0 false)),(.via (.ray o0 false false (.ref 1 o0 false) (.ref 2 o1 false) (.ref 1 o23 true)))⟩,
⟨⟨0,p5,p0,p6,p1,p0⟩,[1,3],o1,(.via (.ref 3 o6 false)),(.via (.endpt 3 o1)),(.via (.ray o1 false true (.ref 1 o0 false) (.ref 2 o1 false) (.ref 1 o23 true))),(.via (.ref 0 o0 false))⟩,
⟨⟨0,p6,p1,p6,p1,p21⟩,[0,1,3],o1,(.via (.ref 2 o0 false)),(.via (.ref 2 o6 false)),(.out o19),(.via (.ref 4 o7 true))⟩,
⟨⟨0,p1,p0,p1,p0,p20⟩,[0,1],o12,(.via (.endpt 1 o12)),(.via (.endpt 0 o12)),(.via (.ref 3 o7 true)),(.via (.ref 3 o6 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof82 : meets 1 1 0 1 1 1 tab82 = true := by decide +kernel
def tab83 : List Row := [
⟨⟨p0,p5,p1,p0,p0,p2⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.via (.ray o18 true true (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false))),(.via (.ref 2 o0 false))⟩,
⟨⟨0,p8,p7,p1,p6,p1⟩,[1,2],o0,(.out o14),(.via (.endpt 2 o0)),(.via (.endpt 1 o1)),(.via (.ray o0 false true (.ray o4 false false (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false)) (.ref 1 o0 false) (.ray o5 false true (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false))))⟩,
⟨⟨0,p5,p0,p9,p1,p8⟩,[1,3],o1,(.via (.ref 3 o0 false)),(.via (.endpt 3 o1)),(.out o5),(.via (.ref 0 o0 false))⟩,
⟨⟨0,p6,p1,p9,p1,p24⟩,[0,1,3],o1,(.via (.ref 2 o0 false)),(.via (.ref 4 o0 false)),(.out o19),(.via (.ref 5 o0 false))⟩,
⟨⟨0,p6,p1,p7,p0,p0⟩,[0,3],o1,(.via (.endpt 3 o1)),(.via (.ref 3 o0 false)),(.via (.ray o7 false true (.ref 6 o0 false) (.ref 4 o7 false) (.ref 7 o0 false))),(.via (.endpt 0 o6))⟩,
⟨⟨0,p2,p0,p1,p0,p23⟩,[0,1],o12,(.via (.endpt 1 o12)),(.via (.endpt 0 o12)),(.out o0),(.via (.ref 3 o0 false))⟩,
⟨⟨p2,p9,p23,p1,p0,p0⟩,[2,1],o0,(.out o14),(.via (.ref 7 o2 false)),(.via (.endpt 1 o0)),(.via (.ray o0 false false (.ref 6 o0 false) (.ref 4 o7 false) (.ref 7 o0 false)))⟩,
⟨⟨p0,p8,p23,p1,p6,p1⟩,[1,2],o0,(.out o14),(.via (.endpt 2 o0)),(.via (.ref 6 o2 false)),(.via (.ray o0 false true (.ray o4 false false (.ref 6 o0 false) (.ref 4 o7 false) (.ref 7 o0 false)) (.ref 7 o0 false) (.ray o5 false true (.ref 6 o0 false) (.ref 4 o7 false) (.ref 7 o0 false))))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof83 : meets 1 1 0 1 1 2 tab83 = true := by decide +kernel
def tab84 : List Row := [
⟨⟨p0,p5,p3,p0,p4,0⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨p1,p6,p3,p1,p4,0⟩,[1,2],o6,(.via (.ray o23 true true (.ray o4 false false (.endpt 2 o3) (.endpt 2 o5) (.ref 1 o23 true)) (.ref 1 o23 true) (.ray o5 false true (.endpt 2 o3) (.endpt 2 o5) (.ref 1 o23 true)))),(.via (.endpt 2 o6)),(.via (.ref 0 o0 false)),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof84 : meets 1 1 0 1 2 0 tab84 = true := by decide +kernel
def tab85 : List Row := [
⟨⟨p0,p5,p3,p0,p4,p1⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨p1,p6,p25,p1,p4,p0⟩,[2,1],o0,(.via (.ray o23 true true (.ray o4 false false (.ref 2 o0 false) (.ref 3 o0 false) (.ref 1 o23 true)) (.ref 1 o23 true) (.ray o5 false true (.ref 2 o0 false) (.ref 3 o0 false) (.ref 1 o23 true)))),(.via (.ref 2 o21 true)),(.via (.ref 0 o0 false)),(.out o3)⟩,
⟨⟨p3,p11,p25,p1,p0,p0⟩,[2,1],o0,(.out o14),(.via (.ref 1 o21 true)),(.via (.endpt 1 o0)),(.via (.ray o0 false false (.ref 2 o0 false) (.ref 3 o0 false) (.ref 1 o23 true)))⟩,
⟨⟨0,p0,p10,p1,p6,p1⟩,[1,2],o0,(.via (.ref 4 o0 false)),(.via (.endpt 2 o0)),(.via (.endpt 1 o1)),(.via (.ray o0 false true (.ref 2 o0 false) (.ref 3 o0 false) (.ref 1 o23 true)))⟩,
⟨⟨0,p1,p11,p1,p6,p25⟩,[0,1,2],o0,(.via (.ref 3 o0 false)),(.via (.ref 5 o0 false)),(.via (.ref 6 o0 false)),(.out o13)⟩,
⟨⟨0,p1,p11,p0,p5,p3⟩,[0,2],o0,(.via (.endpt 2 o0)),(.via (.ref 4 o0 false)),(.via (.endpt 0 o7)),(.out o9)⟩,
⟨⟨0,p0,p1,p0,p3,p26⟩,[0,1],o18,(.via (.endpt 1 o18)),(.via (.endpt 0 o18)),(.via (.ref 4 o0 false)),(.out o7)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof85 : meets 1 1 0 1 2 1 tab85 = true := by decide +kernel
def tab86 : List Row := [
⟨⟨p0,p5,p3,p0,p4,p2⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.via (.ray o18 true true (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false))),(.out o3)⟩,
⟨⟨0,p8,p12,p1,p6,p1⟩,[1,2],o0,(.out o14),(.via (.endpt 2 o0)),(.via (.endpt 1 o1)),(.via (.ray o0 false true (.ray o4 false false (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false)) (.ref 1 o0 false) (.ray o5 false true (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false))))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof86 : meets 1 1 0 1 2 2 tab86 = true := by decide +kernel
def tab87 : List Row := [
⟨⟨p0,p17,0,p15,0,0⟩,[1],o0,(.via (.endpt 1 o14)),(.via (.endpt 0 o8)),(.out o5),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof87 : meets 1 1 0 2 0 0 tab87 = true := by decide +kernel
def tab88 : List Row := [
⟨⟨p0,p17,0,p15,0,p1⟩,[1],o0,(.via (.endpt 1 o14)),(.via (.endpt 0 o8)),(.out o5),(.via (.endpt 1 o1))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof88 : meets 1 1 0 2 0 1 tab88 = true := by decide +kernel
def tab89 : List Row := [
⟨⟨p0,p17,0,p15,0,p2⟩,[1],o0,(.via (.endpt 1 o14)),(.via (.endpt 0 o8)),(.out o0),(.via (.endpt 1 o1))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof89 : meets 1 1 0 2 0 2 tab89 = true := by decide +kernel
def tab90 : List Row := [
⟨⟨p0,p17,p1,p15,p0,0⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.out o5),(.via (.ref 1 o0 false))⟩,
⟨⟨0,p17,p0,p15,p1,0⟩,[1,3],o1,(.via (.ref 2 o0 false)),(.via (.endpt 3 o1)),(.out o5),(.via (.ref 0 o0 false))⟩,
⟨⟨0,p16,p1,p15,p1,p16⟩,[3,1],o15,(.via (.ref 1 o0 false)),(.via (.ref 3 o0 false)),(.out o19),(.via (.endpt 1 o15))⟩,
⟨⟨0,p16,p1,p14,p0,p0⟩,[0,3],o1,(.via (.endpt 3 o1)),(.via (.ref 2 o0 false)),(.out o11),(.via (.endpt 0 o6))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof90 : meets 1 1 0 2 1 0 tab90 = true := by decide +kernel
def tab91 : List Row := [
⟨⟨p0,p17,p1,p15,p0,p1⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.out o5),(.via (.ref 1 o0 false))⟩,
⟨⟨0,p17,p0,p16,p1,p0⟩,[1,3],o1,(.via (.ref 2 o6 false)),(.via (.endpt 3 o1)),(.out o5),(.via (.ref 0 o0 false))⟩,
⟨⟨0,p16,p1,p16,p1,p44⟩,[0,1,3],o1,(.via (.ref 1 o0 false)),(.via (.ref 1 o6 false)),(.out o19),(.via (.ref 3 o7 true))⟩,
⟨⟨0,p1,p0,p1,p0,p45⟩,[0,1],o12,(.via (.endpt 1 o12)),(.via (.endpt 0 o12)),(.via (.ref 2 o7 true)),(.via (.ref 2 o6 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof91 : meets 1 1 0 2 1 1 tab91 = true := by decide +kernel
def tab92 : List Row := [
⟨⟨p0,p17,p1,p15,p0,p2⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.out o0),(.via (.ref 1 o0 false))⟩,
⟨⟨0,p17,p0,p18,p1,p8⟩,[1,3],o1,(.via (.ref 2 o0 false)),(.via (.endpt 3 o1)),(.out o5),(.via (.ref 0 o0 false))⟩,
⟨⟨0,p16,p1,p18,p1,p46⟩,[0,1,3],o1,(.via (.ref 1 o0 false)),(.via (.ref 3 o0 false)),(.out o19),(.via (.ref 4 o0 false))⟩,
⟨⟨0,p16,p1,p19,p0,p0⟩,[0,3],o1,(.via (.endpt 3 o1)),(.via (.ref 2 o0 false)),(.out o11),(.via (.endpt 0 o6))⟩,
⟨⟨0,p2,p0,p1,p0,p47⟩,[0,1],o12,(.via (.endpt 1 o12)),(.via (.endpt 0 o12)),(.out o0),(.via (.ref 2 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof92 : meets 1 1 0 2 1 2 tab92 = true := by decide +kernel
def tab93 : List Row := [
⟨⟨p0,p17,p3,p15,p4,0⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.out o5),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof93 : meets 1 1 0 2 2 0 tab93 = true := by decide +kernel
def tab94 : List Row := [
⟨⟨p0,p17,p3,p15,p4,p1⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.out o5),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof94 : meets 1 1 0 2 2 1 tab94 = true := by decide +kernel
def tab95 : List Row := [
⟨⟨p0,p17,p3,p15,p4,p2⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.out o0),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof95 : meets 1 1 0 2 2 2 tab95 = true := by decide +kernel
def tab96 : List Row := [
⟨⟨p0,p1,p5,0,p0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.endpt 1 o12)),(.via (.endpt 1 o20))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof96 : meets 1 1 1 0 1 0 tab96 = true := by decide +kernel
def tab97 : List Row := [
⟨⟨p0,p1,p5,0,p0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o23 true)),(.via (.endpt 1 o20))⟩,
⟨⟨p0,p0,p20,0,p0,p0⟩,[1,2],o0,(.via (.ref 2 o2 false)),(.via (.ref 0 o23 true)),(.via (.ref 0 o21 true)),(.via (.ref 2 o23 true))⟩,
⟨⟨p1,p1,p21,0,p5,p5⟩,[0,1,2],o0,(.via (.ref 1 o23 true)),(.via (.ref 3 o0 false)),(.via (.ref 3 o2 false)),(.out o9)⟩,
⟨⟨p0,p1,p0,0,p6,p5⟩,[0,2],o5,(.via (.endpt 2 o5)),(.via (.ref 2 o2 false)),(.via (.endpt 0 o18)),(.via (.ray o8 true true (.ref 4 o0 false) (.ref 3 o8 true) (.ref 4 o23 true)))⟩,
⟨⟨p1,p6,p20,p1,p0,p0⟩,[2,1],o0,(.via (.ray o23 true true (.ray o4 false false (.ref 4 o0 false) (.ref 3 o8 true) (.ref 4 o23 true)) (.ref 4 o23 true) (.ray o5 false true (.ref 4 o0 false) (.ref 3 o8 true) (.ref 4 o23 true)))),(.via (.ref 4 o21 true)),(.via (.endpt 1 o0)),(.via (.ray o0 false false (.ref 4 o0 false) (.ref 3 o8 true) (.ref 4 o23 true)))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof97 : meets 1 1 1 0 1 1 tab97 = true := by decide +kernel
def tab98 : List Row := [
⟨⟨p0,p1,p5,0,p0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o20))⟩,
⟨⟨p0,p0,p23,0,p0,p8⟩,[1,2],o0,(.via (.ref 2 o0 false)),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.out o1)⟩,
⟨⟨p1,p1,p24,0,p7,p5⟩,[0,1,2],o0,(.via (.ref 1 o0 false)),(.via (.ref 3 o0 false)),(.via (.ref 4 o0 false)),(.out o9)⟩,
⟨⟨p0,p1,p0,0,p9,p5⟩,[0,2],o5,(.via (.endpt 2 o5)),(.via (.ref 2 o0 false)),(.via (.endpt 0 o18)),(.via (.ray o8 true true (.ref 5 o0 false) (.ref 3 o8 true) (.ref 6 o0 false)))⟩,
⟨⟨p1,p0,p8,0,p7,p6⟩,[0,1],o4,(.via (.endpt 1 o4)),(.via (.endpt 0 o18)),(.via (.ref 2 o0 false)),(.out o7)⟩,
⟨⟨p2,p9,p23,p1,p0,p0⟩,[2,1],o0,(.out o14),(.via (.ref 6 o2 false)),(.via (.endpt 1 o0)),(.via (.ray o0 false false (.ref 5 o0 false) (.ref 3 o8 true) (.ref 6 o0 false)))⟩,
⟨⟨p0,p8,p23,p1,p6,p1⟩,[1,2],o0,(.out o14),(.via (.endpt 2 o0)),(.via (.ref 5 o2 false)),(.via (.ray o0 false true (.ray o4 false false (.ref 5 o0 false) (.ref 3 o8 true) (.ref 6 o0 false)) (.ref 6 o0 false) (.ray o5 false true (.ref 5 o0 false) (.ref 3 o8 true) (.ref 6 o0 false))))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof98 : meets 1 1 1 0 1 2 tab98 = true := by decide +kernel
def tab99 : List Row := [
⟨⟨p0,p1,p10,0,p4,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.endpt 1 o12)),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof99 : meets 1 1 1 0 2 0 tab99 = true := by decide +kernel
def tab100 : List Row := [
⟨⟨p0,p1,p10,0,p4,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨p0,p0,p25,0,p4,p0⟩,[1,2],o0,(.via (.ref 2 o0 false)),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.out o3)⟩,
⟨⟨p1,p1,p26,0,p5,p10⟩,[0,1,2],o0,(.via (.ref 1 o0 false)),(.via (.ref 3 o0 false)),(.via (.ref 4 o0 false)),(.out o9)⟩,
⟨⟨p0,p1,p4,0,p6,p10⟩,[0,2],o5,(.via (.endpt 2 o5)),(.via (.ref 2 o0 false)),(.via (.endpt 0 o18)),(.out o13)⟩,
⟨⟨p1,p0,p0,0,p5,p11⟩,[0,1],o4,(.via (.endpt 1 o4)),(.via (.endpt 0 o18)),(.via (.ref 2 o0 false)),(.via (.ray o14 true true (.ref 5 o0 false) (.ref 4 o14 true) (.ref 6 o0 false)))⟩,
⟨⟨p3,p11,p25,p1,p0,p0⟩,[2,1],o0,(.out o14),(.via (.ref 6 o2 false)),(.via (.endpt 1 o0)),(.via (.ray o0 false false (.ref 5 o0 false) (.ref 4 o14 true) (.ref 6 o0 false)))⟩,
⟨⟨p0,p4,p25,p1,p6,p1⟩,[1,2],o0,(.out o14),(.via (.endpt 2 o0)),(.via (.ref 5 o2 false)),(.via (.ray o0 false true (.ray o4 false false (.ref 5 o0 false) (.ref 4 o14 true) (.ref 6 o0 false)) (.ref 6 o0 false) (.ray o5 false true (.ref 5 o0 false) (.ref 4 o14 true) (.ref 6 o0 false))))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof100 : meets 1 1 1 0 2 1 tab100 = true := by decide +kernel
def tab101 : List Row := [
⟨⟨p0,p1,p10,0,p4,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨p0,p0,p27,0,p4,p8⟩,[1,2],o0,(.via (.ref 2 o0 false)),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.out o1)⟩,
⟨⟨p1,p1,p28,0,p7,p10⟩,[0,1,2],o0,(.via (.ref 1 o0 false)),(.via (.ref 3 o0 false)),(.via (.ref 4 o0 false)),(.out o9)⟩,
⟨⟨p0,p1,p4,0,p9,p10⟩,[0,2],o5,(.via (.endpt 2 o5)),(.via (.ref 2 o0 false)),(.via (.endpt 0 o18)),(.out o13)⟩,
⟨⟨p1,p0,p8,0,p7,p11⟩,[0,1],o4,(.via (.endpt 1 o4)),(.via (.endpt 0 o18)),(.via (.ref 2 o0 false)),(.out o7)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof101 : meets 1 1 1 0 2 2 tab101 = true := by decide +kernel
def tab102 : List Row := [
⟨⟨p0,p5,p1,p0,0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.endpt 1 o14)),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof102 : meets 1 1 1 1 0 0 tab102 = true := by decide +kernel
def tab103 : List Row := [
⟨⟨p0,p5,p1,p0,0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.ref 0 o14 true))⟩,
⟨⟨p1,p6,p20,p1,0,p0⟩,[2,1],o0,(.via (.ray o23 true true (.ref 2 o0 false) (.ref 1 o23 true) (.ref 3 o0 false))),(.via (.ref 4 o0 false)),(.via (.ref 0 o0 false)),(.via (.ref 4 o0 true))⟩,
⟨⟨p5,p21,p20,p1,p0,p0⟩,[2,1,3],o4,(.out o14),(.via (.ref 3 o2 false)),(.via (.ref 4 o22 true)),(.via (.ray o0 false false (.ref 2 o0 false) (.ref 1 o23 true) (.ref 3 o0 false)))⟩,
⟨⟨p0,p6,p20,p1,p6,p1⟩,[1,2,3],o4,(.via (.ref 5 o0 false)),(.via (.ref 6 o7 true)),(.via (.ref 2 o2 false)),(.via (.ray o0 false true (.ray o4 false false (.ref 2 o0 false) (.ref 1 o23 true) (.ref 3 o0 false)) (.ref 3 o0 false) (.ray o5 false true (.ref 2 o0 false) (.ref 1 o23 true) (.ref 3 o0 false))))⟩,
⟨⟨p0,p0,p20,p0,0,p0⟩,[2,1],o2,(.via (.ref 2 o17 true)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.via (.ref 1 o0 true))⟩,
⟨⟨p1,p5,p21,p1,p1,p48⟩,[0,1,2,3],o4,(.via (.ref 3 o0 false)),(.via (.ref 5 o1 true)),(.out o0),(.out o15)⟩,
⟨⟨p1,p6,p1,p0,p5,p0⟩,[2,3],o4,(.via (.ref 3 o7 true)),(.via (.ref 3 o0 false)),(.via (.endpt 3 o4)),(.via (.endpt 2 o19))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof103 : meets 1 1 1 1 0 1 tab103 = true := by decide +kernel
def tab104 : List Row := [
⟨⟨p0,p5,p1,p0,0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ray o18 true true (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false))),(.via (.endpt 1 o18))⟩,
⟨⟨p1,p9,p2,p1,p6,p1⟩,[1,2],o6,(.out o14),(.via (.endpt 2 o6)),(.via (.endpt 1 o1)),(.via (.ray o0 false true (.ray o4 false false (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false)) (.ref 1 o0 false) (.ray o5 false true (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false))))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof104 : meets 1 1 1 1 0 2 tab104 = true := by decide +kernel
def tab105 : List Row := [
⟨⟨p0,p5,p5,p0,p0,0⟩,[1],o0,(.via (.ref 0 o1 true)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.ref 1 o1 false))⟩,
⟨⟨p1,p6,p5,p1,p0,0⟩,[1,2],o6,(.via (.ray o23 true true (.ref 2 o0 false) (.ref 1 o23 true) (.ref 2 o23 true))),(.via (.endpt 2 o6)),(.via (.ref 0 o1 false)),(.via (.ref 3 o1 false))⟩,
⟨⟨p1,p6,p20,p1,p0,p0⟩,[2,1],o0,(.via (.ray o23 true true (.ray o4 false false (.ref 2 o0 false) (.ref 1 o23 true) (.ref 2 o23 true)) (.ref 2 o23 true) (.ray o5 false true (.ref 2 o0 false) (.ref 1 o23 true) (.ref 2 o23 true)))),(.via (.ref 2 o21 true)),(.via (.endpt 1 o0)),(.via (.ray o0 false false (.ref 2 o0 false) (.ref 1 o23 true) (.ref 2 o23 true)))⟩,
⟨⟨p20,p6,p6,p1,p1,0⟩,[1,2,3],o9,(.out o16),(.via (.ref 4 o7 true)),(.via (.ref 1 o1 false)),(.via (.ref 1 o0 false))⟩,
⟨⟨p21,p1,p1,p0,p0,0⟩,[2,3],o9,(.via (.ref 3 o7 true)),(.via (.ref 3 o1 false)),(.via (.endpt 3 o9)),(.via (.endpt 2 o9))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof105 : meets 1 1 1 1 1 0 tab105 = true := by decide +kernel
def tab106 : List Row := [
⟨⟨p0,p5,p5,p0,p0,p1⟩,[1],o0,(.via (.ref 0 o1 true)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.ref 2 o16 true))⟩,
⟨⟨p1,p6,p49,p1,p0,p0⟩,[2,1],o0,(.via (.ray o23 true true (.ray o4 false false (.ref 1 o0 false) (.ref 2 o17 true) (.ref 1 o23 true)) (.ref 1 o23 true) (.ray o5 false true (.ref 1 o0 false) (.ref 2 o17 true) (.ref 1 o23 true)))),(.via (.ref 1 o21 true)),(.via (.ref 0 o0 false)),(.via (.ray o0 false false (.ref 1 o0 false) (.ref 2 o17 true) (.ref 1 o23 true)))⟩,
⟨⟨p1,p5,p6,p6,p1,p0⟩,[1,3],o7,(.via (.ray o17 true true (.ref 1 o0 false) (.ref 2 o17 true) (.ref 1 o23 true))),(.via (.ref 0 o16 true)),(.via (.ray o1 false true (.ref 1 o0 false) (.ref 2 o17 true) (.ref 1 o23 true))),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof106 : meets 1 1 1 1 1 1 tab106 = true := by decide +kernel
def tab107 : List Row := [
⟨⟨p0,p5,p5,p0,p0,p2⟩,[1],o0,(.via (.ref 0 o1 true)),(.via (.endpt 0 o9)),(.via (.ray o18 true true (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false))),(.via (.ref 2 o0 false))⟩,
⟨⟨p1,p9,p7,p1,p6,p1⟩,[1,2],o6,(.out o14),(.via (.endpt 2 o6)),(.via (.endpt 1 o1)),(.via (.ray o0 false true (.ray o4 false false (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false)) (.ref 1 o0 false) (.ray o5 false true (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false))))⟩,
⟨⟨p1,p5,p6,p9,p1,p8⟩,[1,3],o7,(.via (.ray o17 true true (.ref 3 o0 false) (.ref 2 o17 true) (.ref 3 o23 true))),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩,
⟨⟨p1,p6,p50,p1,p0,p0⟩,[2,1],o0,(.via (.ray o23 true true (.ray o4 false false (.ref 3 o0 false) (.ref 2 o17 true) (.ref 3 o23 true)) (.ref 3 o23 true) (.ray o5 false true (.ref 3 o0 false) (.ref 2 o17 true) (.ref 3 o23 true)))),(.via (.ref 3 o21 true)),(.via (.endpt 1 o0)),(.via (.ray o0 false false (.ref 3 o0 false) (.ref 2 o17 true) (.ref 3 o23 true)))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof107 : meets 1 1 1 1 1 2 tab107 = true := by decide +kernel
def tab108 : List Row := [
⟨⟨p0,p5,p10,p0,p4,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨p1,p6,p10,p1,p4,0⟩,[1,2],o6,(.via (.ray o23 true true (.ray o4 false false (.endpt 2 o3) (.endpt 2 o5) (.ref 1 o23 true)) (.ref 1 o23 true) (.ray o5 false true (.endpt 2 o3) (.endpt 2 o5) (.ref 1 o23 true)))),(.via (.endpt 2 o6)),(.via (.ref 0 o0 false)),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof108 : meets 1 1 1 1 2 0 tab108 = true := by decide +kernel
def tab109 : List Row := [
⟨⟨p0,p5,p10,p0,p4,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨p1,p6,p51,p1,p4,p0⟩,[2,1],o0,(.via (.ray o23 true true (.ray o4 false false (.ref 2 o0 false) (.ref 3 o23 true) (.ref 1 o23 true)) (.ref 1 o23 true) (.ray o5 false true (.ref 2 o0 false) (.ref 3 o23 true) (.ref 1 o23 true)))),(.via (.ref 2 o21 true)),(.via (.ref 0 o0 false)),(.out o3)⟩,
⟨⟨p3,p11,p51,p1,p0,p0⟩,[2,1],o0,(.out o14),(.via (.ref 1 o21 true)),(.via (.endpt 1 o0)),(.via (.ray o0 false false (.ref 2 o0 false) (.ref 3 o23 true) (.ref 1 o23 true)))⟩,
⟨⟨p1,p6,p10,p1,p6,p1⟩,[1,2],o6,(.via (.ray o23 true true (.ref 2 o0 false) (.ref 3 o23 true) (.ref 1 o23 true))),(.via (.endpt 2 o6)),(.via (.endpt 1 o1)),(.via (.ray o0 false true (.ref 2 o0 false) (.ref 3 o23 true) (.ref 1 o23 true)))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof109 : meets 1 1 1 1 2 1 tab109 = true := by decide +kernel
def tab110 : List Row := [
⟨⟨p0,p5,p10,p0,p4,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ray o18 true true (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false))),(.out o3)⟩,
⟨⟨p1,p9,p12,p1,p6,p1⟩,[1,2],o6,(.out o14),(.via (.endpt 2 o6)),(.via (.endpt 1 o1)),(.via (.ray o0 false true (.ray o4 false false (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false)) (.ref 1 o0 false) (.ray o5 false true (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false))))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof110 : meets 1 1 1 1 2 2 tab110 = true := by decide +kernel
def tab111 : List Row := [
⟨⟨p0,p17,p1,p15,0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof111 : meets 1 1 1 2 0 0 tab111 = true := by decide +kernel
def tab112 : List Row := [
⟨⟨p0,p17,p1,p15,0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof112 : meets 1 1 1 2 0 1 tab112 = true := by decide +kernel
def tab113 : List Row := [
⟨⟨p0,p17,p1,p15,0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof113 : meets 1 1 1 2 0 2 tab113 = true := by decide +kernel
def tab114 : List Row := [
⟨⟨p0,p17,p5,p15,p0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.via (.ref 1 o0 false))⟩,
⟨⟨p1,p17,p6,p15,p1,0⟩,[1,3],o7,(.via (.ray o17 true true (.ray o4 false false (.endpt 2 o3) (.endpt 2 o5) (.ref 1 o17 true)) (.ref 1 o17 true) (.ray o5 false true (.endpt 2 o3) (.endpt 2 o5) (.ref 1 o17 true)))),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof114 : meets 1 1 1 2 1 0 tab114 = true := by decide +kernel
def tab115 : List Row := [
⟨⟨p0,p17,p5,p15,p0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.via (.ref 1 o0 false))⟩,
⟨⟨p1,p17,p6,p16,p1,p0⟩,[1,3],o7,(.via (.ray o17 true true (.ray o4 false false (.endpt 2 o3) (.endpt 2 o5) (.ref 1 o17 true)) (.ref 1 o17 true) (.ray o5 false true (.endpt 2 o3) (.endpt 2 o5) (.ref 1 o17 true)))),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof115 : meets 1 1 1 2 1 1 tab115 = true := by decide +kernel
def tab116 : List Row := [
⟨⟨p0,p17,p5,p15,p0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.via (.ref 1 o0 false))⟩,
⟨⟨p1,p17,p6,p18,p1,p8⟩,[1,3],o7,(.via (.ray o17 true true (.ray o4 false false (.endpt 2 o3) (.endpt 2 o5) (.ref 1 o17 true)) (.ref 1 o17 true) (.ray o5 false true (.endpt 2 o3) (.endpt 2 o5) (.ref 1 o17 true)))),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof116 : meets 1 1 1 2 1 2 tab116 = true := by decide +kernel
def tab117 : List Row := [
⟨⟨p0,p17,p10,p15,p4,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof117 : meets 1 1 1 2 2 0 tab117 = true := by decide +kernel
def tab118 : List Row := [
⟨⟨p0,p17,p10,p15,p4,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof118 : meets 1 1 1 2 2 1 tab118 = true := by decide +kernel
def tab119 : List Row := [
⟨⟨p0,p17,p10,p15,p4,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof119 : meets 1 1 1 2 2 2 tab119 = true := by decide +kernel
def tab120 : List Row := [
⟨⟨p0,p1,p29,0,p0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.endpt 1 o12)),(.via (.endpt 1 o20))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof120 : meets 1 1 2 0 1 0 tab120 = true := by decide +kernel
def tab121 : List Row := [
⟨⟨p0,p1,p29,0,p0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o23 true)),(.via (.endpt 1 o20))⟩,
⟨⟨p0,p0,p35,0,p0,p0⟩,[1,2],o0,(.via (.ref 2 o2 false)),(.via (.ref 0 o23 true)),(.via (.ref 0 o21 true)),(.via (.ref 2 o23 true))⟩,
⟨⟨p1,p1,p36,0,p29,p29⟩,[0,1,2],o0,(.via (.ref 1 o23 true)),(.via (.ref 3 o0 false)),(.via (.ref 3 o2 false)),(.out o9)⟩,
⟨⟨p0,p1,p0,0,p32,p29⟩,[0,2],o5,(.via (.endpt 2 o5)),(.via (.ref 2 o2 false)),(.via (.endpt 0 o18)),(.out o13)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof121 : meets 1 1 2 0 1 1 tab121 = true := by decide +kernel
def tab122 : List Row := [
⟨⟨p0,p1,p29,0,p0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o20))⟩,
⟨⟨p0,p0,p37,0,p0,p8⟩,[1,2],o0,(.via (.ref 2 o0 false)),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.out o1)⟩,
⟨⟨p1,p1,p38,0,p33,p29⟩,[0,1,2],o0,(.via (.ref 1 o0 false)),(.via (.ref 3 o0 false)),(.via (.ref 4 o0 false)),(.out o9)⟩,
⟨⟨p0,p1,p0,0,p34,p29⟩,[0,2],o5,(.via (.endpt 2 o5)),(.via (.ref 2 o0 false)),(.via (.endpt 0 o18)),(.out o13)⟩,
⟨⟨p1,p0,p8,0,p33,p32⟩,[0,1],o4,(.via (.endpt 1 o4)),(.via (.endpt 0 o18)),(.via (.ref 2 o0 false)),(.out o7)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof122 : meets 1 1 2 0 1 2 tab122 = true := by decide +kernel
def tab123 : List Row := [
⟨⟨p0,p1,p30,0,p4,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.endpt 1 o12)),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof123 : meets 1 1 2 0 2 0 tab123 = true := by decide +kernel
def tab124 : List Row := [
⟨⟨p0,p1,p30,0,p4,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨p0,p0,p40,0,p4,p0⟩,[1,2],o0,(.via (.ref 2 o0 false)),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.out o3)⟩,
⟨⟨p1,p1,p41,0,p29,p30⟩,[0,1,2],o0,(.via (.ref 1 o0 false)),(.via (.ref 3 o0 false)),(.via (.ref 4 o0 false)),(.out o9)⟩,
⟨⟨p0,p1,p4,0,p32,p30⟩,[0,2],o5,(.via (.endpt 2 o5)),(.via (.ref 2 o0 false)),(.via (.endpt 0 o18)),(.out o13)⟩,
⟨⟨p1,p0,p0,0,p29,p39⟩,[0,1],o4,(.via (.endpt 1 o4)),(.via (.endpt 0 o18)),(.via (.ref 2 o0 false)),(.out o7)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof124 : meets 1 1 2 0 2 1 tab124 = true := by decide +kernel
def tab125 : List Row := [
⟨⟨p0,p1,p30,0,p4,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨p0,p0,p42,0,p4,p8⟩,[1,2],o0,(.via (.ref 2 o0 false)),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.out o1)⟩,
⟨⟨p1,p1,p43,0,p33,p30⟩,[0,1,2],o0,(.via (.ref 1 o0 false)),(.via (.ref 3 o0 false)),(.via (.ref 4 o0 false)),(.out o9)⟩,
⟨⟨p0,p1,p4,0,p34,p30⟩,[0,2],o5,(.via (.endpt 2 o5)),(.via (.ref 2 o0 false)),(.via (.endpt 0 o18)),(.out o13)⟩,
⟨⟨p1,p0,p8,0,p33,p39⟩,[0,1],o4,(.via (.endpt 1 o4)),(.via (.endpt 0 o18)),(.via (.ref 2 o0 false)),(.out o7)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof125 : meets 1 1 2 0 2 2 tab125 = true := by decide +kernel
def tab126 : List Row := [
⟨⟨p0,p5,p31,p0,0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.endpt 1 o14)),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof126 : meets 1 1 2 1 0 0 tab126 = true := by decide +kernel
def tab127 : List Row := [
⟨⟨p0,p5,p31,p0,0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o18))⟩,
⟨⟨p1,p6,p35,p1,0,p0⟩,[2,1],o0,(.via (.ray o23 true true (.ref 2 o0 false) (.ref 1 o23 true) (.ref 3 o0 false))),(.via (.ref 4 o0 false)),(.via (.ref 0 o0 false)),(.via (.ref 5 o0 false))⟩,
⟨⟨p29,p36,p35,p1,p0,p0⟩,[2,1,3],o4,(.out o14),(.via (.ref 3 o2 false)),(.via (.ref 4 o22 true)),(.via (.ray o0 false false (.ref 2 o0 false) (.ref 1 o23 true) (.ref 3 o0 false)))⟩,
⟨⟨p0,p32,p35,p1,p6,p1⟩,[1,2,3],o4,(.out o14),(.via (.ref 6 o0 false)),(.via (.ref 2 o2 false)),(.via (.ray o0 false true (.ray o4 false false (.ref 2 o0 false) (.ref 1 o23 true) (.ref 3 o0 false)) (.ref 3 o0 false) (.ray o5 false true (.ref 2 o0 false) (.ref 1 o23 true) (.ref 3 o0 false))))⟩,
⟨⟨p0,p0,p35,p0,0,p0⟩,[2,1],o2,(.via (.ref 2 o17 true)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.via (.ref 7 o0 false))⟩,
⟨⟨p1,p31,p36,p1,0,p1⟩,[2,1],o21,(.out o20),(.via (.ref 7 o0 false)),(.via (.endpt 1 o21)),(.via (.ref 1 o0 false))⟩,
⟨⟨p1,p32,p31,p0,p5,p0⟩,[2,3],o4,(.out o14),(.via (.ref 3 o0 false)),(.via (.endpt 3 o4)),(.via (.endpt 2 o19))⟩,
⟨⟨p0,p29,p36,p0,0,p1⟩,[2,1],o23,(.out o20),(.via (.ref 5 o0 false)),(.via (.endpt 1 o23)),(.via (.ref 4 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof127 : meets 1 1 2 1 0 1 tab127 = true := by decide +kernel
def tab128 : List Row := [
⟨⟨p0,p5,p31,p0,0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ray o18 true true (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false))),(.via (.endpt 1 o18))⟩,
⟨⟨p31,p34,p2,p1,p6,p1⟩,[1,2],o6,(.out o14),(.via (.endpt 2 o6)),(.via (.endpt 1 o1)),(.via (.ray o0 false true (.ray o4 false false (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false)) (.ref 1 o0 false) (.ray o5 false true (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false))))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof128 : meets 1 1 2 1 0 2 tab128 = true := by decide +kernel
def tab129 : List Row := [
⟨⟨p0,p5,p29,p0,p0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨p1,p6,p29,p1,p0,0⟩,[1,2],o6,(.via (.ray o23 true true (.ref 3 o0 false) (.ref 1 o23 true) (.ref 4 o0 false))),(.via (.endpt 2 o6)),(.via (.ref 0 o0 false)),(.via (.ref 5 o0 false))⟩,
⟨⟨p31,p5,p32,p0,p1,0⟩,[1,3],o7,(.out o20),(.via (.endpt 3 o7)),(.via (.ref 5 o0 false)),(.via (.ref 0 o0 false))⟩,
⟨⟨p31,p32,p35,p1,p0,p0⟩,[2,1],o0,(.out o14),(.via (.ref 4 o2 false)),(.via (.endpt 1 o0)),(.via (.ray o0 false false (.ref 3 o0 false) (.ref 1 o23 true) (.ref 4 o0 false)))⟩,
⟨⟨p0,p52,p35,p1,p6,p1⟩,[1,2],o0,(.out o14),(.via (.endpt 2 o0)),(.via (.ref 3 o2 false)),(.via (.ray o0 false true (.ray o4 false false (.ref 3 o0 false) (.ref 1 o23 true) (.ref 4 o0 false)) (.ref 4 o0 false) (.ray o5 false true (.ref 3 o0 false) (.ref 1 o23 true) (.ref 4 o0 false))))⟩,
⟨⟨p35,p6,p32,p1,p1,0⟩,[1,2,3],o9,(.out o16),(.via (.ref 6 o0 false)),(.via (.ref 2 o0 false)),(.via (.ref 1 o0 false))⟩,
⟨⟨p36,p31,p1,p0,p0,0⟩,[2,3],o9,(.out o10),(.via (.ref 5 o0 false)),(.via (.endpt 3 o9)),(.via (.endpt 2 o9))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof129 : meets 1 1 2 1 1 0 tab129 = true := by decide +kernel
def tab130 : List Row := [
⟨⟨p0,p5,p29,p0,p0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨p1,p6,p53,p1,p0,p0⟩,[2,1],o0,(.via (.ray o23 true true (.ray o4 false false (.ref 1 o0 false) (.ref 2 o1 false) (.ref 1 o23 true)) (.ref 1 o23 true) (.ray o5 false true (.ref 1 o0 false) (.ref 2 o1 false) (.ref 1 o23 true)))),(.via (.ref 1 o21 true)),(.via (.ref 0 o0 false)),(.via (.ray o0 false false (.ref 1 o0 false) (.ref 2 o1 false) (.ref 1 o23 true)))⟩,
⟨⟨p31,p5,p32,p6,p1,p0⟩,[1,3],o7,(.out o20),(.via (.endpt 3 o7)),(.via (.ray o1 false true (.ref 1 o0 false) (.ref 2 o1 false) (.ref 1 o23 true))),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof130 : meets 1 1 2 1 1 1 tab130 = true := by decide +kernel
def tab131 : List Row := [
⟨⟨p0,p5,p29,p0,p0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ray o18 true true (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false))),(.via (.ref 2 o0 false))⟩,
⟨⟨p31,p34,p7,p1,p6,p1⟩,[1,2],o6,(.out o14),(.via (.endpt 2 o6)),(.via (.endpt 1 o1)),(.via (.ray o0 false true (.ray o4 false false (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false)) (.ref 1 o0 false) (.ray o5 false true (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false))))⟩,
⟨⟨p31,p5,p32,p9,p1,p8⟩,[1,3],o7,(.out o20),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof131 : meets 1 1 2 1 1 2 tab131 = true := by decide +kernel
def tab132 : List Row := [
⟨⟨p0,p5,p30,p0,p4,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨p1,p6,p30,p1,p4,0⟩,[1,2],o6,(.via (.ray o23 true true (.ray o4 false false (.endpt 2 o3) (.endpt 2 o5) (.ref 1 o23 true)) (.ref 1 o23 true) (.ray o5 false true (.endpt 2 o3) (.endpt 2 o5) (.ref 1 o23 true)))),(.via (.endpt 2 o6)),(.via (.ref 0 o0 false)),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof132 : meets 1 1 2 1 2 0 tab132 = true := by decide +kernel
def tab133 : List Row := [
⟨⟨p0,p5,p30,p0,p4,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨p1,p6,p54,p1,p4,p0⟩,[2,1],o0,(.via (.ray o23 true true (.ray o4 false false (.ref 2 o0 false) (.ref 3 o0 false) (.ref 1 o23 true)) (.ref 1 o23 true) (.ray o5 false true (.ref 2 o0 false) (.ref 3 o0 false) (.ref 1 o23 true)))),(.via (.ref 2 o21 true)),(.via (.ref 0 o0 false)),(.out o3)⟩,
⟨⟨p3,p11,p54,p1,p0,p0⟩,[2,1],o0,(.out o14),(.via (.ref 1 o21 true)),(.via (.endpt 1 o0)),(.via (.ray o0 false false (.ref 2 o0 false) (.ref 3 o0 false) (.ref 1 o23 true)))⟩,
⟨⟨p31,p32,p10,p1,p6,p1⟩,[1,2],o6,(.out o14),(.via (.endpt 2 o6)),(.via (.endpt 1 o1)),(.via (.ray o0 false true (.ref 2 o0 false) (.ref 3 o0 false) (.ref 1 o23 true)))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof133 : meets 1 1 2 1 2 1 tab133 = true := by decide +kernel
def tab134 : List Row := [
⟨⟨p0,p5,p30,p0,p4,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ray o18 true true (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false))),(.out o3)⟩,
⟨⟨p31,p34,p12,p1,p6,p1⟩,[1,2],o6,(.out o14),(.via (.endpt 2 o6)),(.via (.endpt 1 o1)),(.via (.ray o0 false true (.ray o4 false false (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false)) (.ref 1 o0 false) (.ray o5 false true (.endpt 2 o3) (.ref 0 o18 true) (.ref 1 o0 false))))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof134 : meets 1 1 2 1 2 2 tab134 = true := by decide +kernel
def tab135 : List Row := [
⟨⟨p0,p17,p31,p15,0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof135 : meets 1 1 2 2 0 0 tab135 = true := by decide +kernel
def tab136 : List Row := [
⟨⟨p0,p17,p31,p15,0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof136 : meets 1 1 2 2 0 1 tab136 = true := by decide +kernel
def tab137 : List Row := [
⟨⟨p0,p17,p31,p15,0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof137 : meets 1 1 2 2 0 2 tab137 = true := by decide +kernel
def tab138 : List Row := [
⟨⟨p0,p17,p29,p15,p0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.via (.ref 1 o0 false))⟩,
⟨⟨p31,p17,p32,p15,p1,0⟩,[1,3],o7,(.out o20),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof138 : meets 1 1 2 2 1 0 tab138 = true := by decide +kernel
def tab139 : List Row := [
⟨⟨p0,p17,p29,p15,p0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.via (.ref 1 o0 false))⟩,
⟨⟨p31,p17,p32,p16,p1,p0⟩,[1,3],o7,(.out o20),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof139 : meets 1 1 2 2 1 1 tab139 = true := by decide +kernel
def tab140 : List Row := [
⟨⟨p0,p17,p29,p15,p0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.via (.ref 1 o0 false))⟩,
⟨⟨p31,p17,p32,p18,p1,p8⟩,[1,3],o7,(.out o20),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof140 : meets 1 1 2 2 1 2 tab140 = true := by decide +kernel
def tab141 : List Row := [
⟨⟨p0,p17,p30,p15,p4,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof141 : meets 1 1 2 2 2 0 tab141 = true := by decide +kernel
def tab142 : List Row := [
⟨⟨p0,p17,p30,p15,p4,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof142 : meets 1 1 2 2 2 1 tab142 = true := by decide +kernel
def tab143 : List Row := [
⟨⟨p0,p17,p30,p15,p4,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof143 : meets 1 1 2 2 2 2 tab143 = true := by decide +kernel
def tab144 : List Row := [
⟨⟨p0,p55,p1,0,p0,0⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.via (.ref 0 o5 true)),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof144 : meets 1 2 0 0 1 0 tab144 = true := by decide +kernel
def tab145 : List Row := [
⟨⟨p0,p55,p1,0,p0,p1⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.via (.ref 1 o0 false)),(.via (.ref 0 o14 true))⟩,
⟨⟨p0,p56,p57,0,p0,p0⟩,[1,2],o0,(.out o14),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.via (.ref 1 o2 true))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof145 : meets 1 2 0 0 1 1 tab145 = true := by decide +kernel
def tab146 : List Row := [
⟨⟨p0,p55,p1,0,p0,p2⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.out o0),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof146 : meets 1 2 0 0 1 2 tab146 = true := by decide +kernel
def tab147 : List Row := [
⟨⟨p0,p55,p3,0,p4,0⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.via (.endpt 1 o12)),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof147 : meets 1 2 0 0 2 0 tab147 = true := by decide +kernel
def tab148 : List Row := [
⟨⟨p0,p55,p3,0,p4,p1⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨p0,p56,p58,0,p4,p0⟩,[1,2],o0,(.out o14),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof148 : meets 1 2 0 0 2 1 tab148 = true := by decide +kernel
def tab149 : List Row := [
⟨⟨p0,p55,p3,0,p4,p2⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.out o0),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof149 : meets 1 2 0 0 2 2 tab149 = true := by decide +kernel
def tab150 : List Row := [
⟨⟨p0,p57,0,p0,0,0⟩,[1],o0,(.via (.endpt 1 o14)),(.via (.endpt 0 o8)),(.via (.endpt 1 o14)),(.via (.ref 0 o14 true))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof150 : meets 1 2 0 1 0 0 tab150 = true := by decide +kernel
def tab151 : List Row := [
⟨⟨p0,p57,0,p0,0,p1⟩,[1],o0,(.via (.endpt 1 o14)),(.via (.endpt 0 o8)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o1))⟩,
⟨⟨p55,p59,p57,p1,0,p0⟩,[2,1],o0,(.out o14),(.via (.ref 2 o0 false)),(.via (.ref 0 o0 false)),(.via (.ref 3 o0 false))⟩,
⟨⟨p56,p0,p57,p0,0,p0⟩,[2,1],o2,(.out o8),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.via (.endpt 2 o11))⟩,
⟨⟨p55,0,p59,p1,0,p1⟩,[1,2],o11,(.out o22),(.via (.endpt 2 o11)),(.via (.endpt 1 o20)),(.via (.ref 1 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof151 : meets 1 2 0 1 0 1 tab151 = true := by decide +kernel
def tab152 : List Row := [
⟨⟨p0,p57,0,p0,0,p2⟩,[1],o0,(.via (.endpt 1 o14)),(.via (.endpt 0 o8)),(.out o0),(.via (.endpt 1 o1))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof152 : meets 1 2 0 1 0 2 tab152 = true := by decide +kernel
def tab153 : List Row := [
⟨⟨p0,p57,p1,p0,p0,0⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.via (.ref 1 o0 false)),(.via (.ref 2 o16 true))⟩,
⟨⟨p55,p59,p1,p1,p0,0⟩,[1,2],o6,(.out o16),(.via (.endpt 2 o6)),(.via (.ref 0 o0 false)),(.via (.ref 3 o0 false))⟩,
⟨⟨0,p57,p0,p0,p1,0⟩,[1,3],o1,(.via (.ref 3 o16 true)),(.via (.ref 0 o16 true)),(.via (.ref 3 o0 false)),(.via (.ref 0 o0 false))⟩,
⟨⟨p57,p59,p0,p1,p1,0⟩,[1,3],o15,(.out o16),(.via (.endpt 3 o15)),(.via (.ref 2 o16 true)),(.via (.ref 1 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof153 : meets 1 2 0 1 1 0 tab153 = true := by decide +kernel
def tab154 : List Row := [
⟨⟨p0,p57,p1,p0,p0,p1⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.via (.ref 1 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨p55,p59,p60,p1,p0,p0⟩,[2,1],o0,(.out o14),(.via (.ref 3 o0 false)),(.via (.ref 0 o0 false)),(.via (.ray o0 false false (.ref 1 o0 false) (.ref 2 o1 false) (.ref 3 o2 false)))⟩,
⟨⟨0,p57,p0,p6,p1,p0⟩,[1,3],o1,(.via (.ref 4 o0 false)),(.via (.endpt 3 o1)),(.via (.ray o1 false true (.ref 1 o0 false) (.ref 2 o1 false) (.ref 3 o2 false))),(.via (.ref 0 o0 false))⟩,
⟨⟨p56,p0,p60,p0,p1,p6⟩,[2,1],o2,(.out o8),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.via (.ray o2 false true (.ray o4 false false (.ref 1 o0 false) (.ref 2 o1 false) (.ref 3 o2 false)) (.ref 3 o2 false) (.ray o5 false true (.ref 1 o0 false) (.ref 2 o1 false) (.ref 3 o2 false))))⟩,
⟨⟨0,p59,p1,p6,p1,p61⟩,[0,1,3],o1,(.via (.ref 2 o0 false)),(.via (.ref 5 o0 false)),(.out o19),(.via (.ref 6 o0 false))⟩,
⟨⟨0,p59,p1,p5,p0,p56⟩,[0,3],o1,(.via (.endpt 3 o1)),(.via (.ref 4 o0 false)),(.out o11),(.via (.endpt 0 o6))⟩,
⟨⟨0,p1,p0,p55,p0,p60⟩,[0,1],o12,(.via (.endpt 1 o12)),(.via (.endpt 0 o12)),(.out o6),(.via (.ref 4 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof154 : meets 1 2 0 1 1 1 tab154 = true := by decide +kernel
def tab155 : List Row := [
⟨⟨p0,p57,p1,p0,p0,p2⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.out o0),(.via (.ref 1 o0 false))⟩,
⟨⟨0,p57,p0,p9,p1,p8⟩,[1,3],o1,(.via (.ref 2 o0 false)),(.via (.endpt 3 o1)),(.out o5),(.via (.ref 0 o0 false))⟩,
⟨⟨0,p59,p1,p9,p1,p62⟩,[0,1,3],o1,(.via (.ref 1 o0 false)),(.via (.ref 3 o0 false)),(.out o19),(.via (.ref 4 o0 false))⟩,
⟨⟨0,p59,p1,p7,p0,p56⟩,[0,3],o1,(.via (.endpt 3 o1)),(.via (.ref 2 o0 false)),(.out o11),(.via (.endpt 0 o6))⟩,
⟨⟨0,p2,p0,p55,p0,p63⟩,[0,1],o12,(.via (.endpt 1 o12)),(.via (.endpt 0 o12)),(.out o0),(.via (.ref 2 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof155 : meets 1 2 0 1 1 2 tab155 = true := by decide +kernel
def tab156 : List Row := [
⟨⟨p0,p57,p3,p0,p4,0⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨p55,p59,p3,p1,p4,0⟩,[1,2],o6,(.out o14),(.via (.endpt 2 o6)),(.via (.ref 0 o0 false)),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof156 : meets 1 2 0 1 2 0 tab156 = true := by decide +kernel
def tab157 : List Row := [
⟨⟨p0,p57,p3,p0,p4,p1⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨p55,p59,p64,p1,p4,p0⟩,[2,1],o0,(.out o14),(.via (.ref 2 o0 false)),(.via (.ref 0 o0 false)),(.out o3)⟩,
⟨⟨p56,p0,p64,p0,p3,p11⟩,[2,1],o2,(.out o8),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.out o1)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof157 : meets 1 2 0 1 2 1 tab157 = true := by decide +kernel
def tab158 : List Row := [
⟨⟨p0,p57,p3,p0,p4,p2⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.out o0),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof158 : meets 1 2 0 1 2 2 tab158 = true := by decide +kernel
def tab159 : List Row := [
⟨⟨p0,p65,0,p15,0,0⟩,[1],o0,(.via (.endpt 1 o14)),(.via (.endpt 0 o8)),(.out o5),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof159 : meets 1 2 0 2 0 0 tab159 = true := by decide +kernel
def tab160 : List Row := [
⟨⟨p0,p65,0,p15,0,p1⟩,[1],o0,(.via (.endpt 1 o14)),(.via (.endpt 0 o8)),(.out o5),(.via (.endpt 1 o1))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof160 : meets 1 2 0 2 0 1 tab160 = true := by decide +kernel
def tab161 : List Row := [
⟨⟨p0,p65,0,p15,0,p2⟩,[1],o0,(.via (.endpt 1 o14)),(.via (.endpt 0 o8)),(.out o0),(.via (.endpt 1 o1))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof161 : meets 1 2 0 2 0 2 tab161 = true := by decide +kernel
def tab162 : List Row := [
⟨⟨p0,p65,p1,p15,p0,0⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.out o5),(.via (.ref 1 o0 false))⟩,
⟨⟨0,p65,p0,p15,p1,0⟩,[1,3],o1,(.via (.ref 2 o0 false)),(.via (.endpt 3 o1)),(.out o5),(.via (.ref 0 o0 false))⟩,
⟨⟨0,p66,p1,p15,p1,p66⟩,[3,1],o15,(.via (.ref 1 o0 false)),(.via (.ref 3 o0 false)),(.out o19),(.via (.endpt 1 o15))⟩,
⟨⟨0,p66,p1,p14,p0,p56⟩,[0,3],o1,(.via (.endpt 3 o1)),(.via (.ref 2 o0 false)),(.out o11),(.via (.endpt 0 o6))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof162 : meets 1 2 0 2 1 0 tab162 = true := by decide +kernel
def tab163 : List Row := [
⟨⟨p0,p65,p1,p15,p0,p1⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.out o5),(.via (.ref 1 o0 false))⟩,
⟨⟨0,p65,p0,p16,p1,p0⟩,[1,3],o1,(.via (.ref 2 o0 false)),(.via (.endpt 3 o1)),(.out o5),(.via (.ref 0 o0 false))⟩,
⟨⟨0,p66,p1,p16,p1,p67⟩,[0,1,3],o1,(.via (.ref 1 o0 false)),(.via (.ref 3 o0 false)),(.out o19),(.via (.ref 4 o0 false))⟩,
⟨⟨0,p66,p1,p17,p0,p56⟩,[0,3],o1,(.via (.endpt 3 o1)),(.via (.ref 2 o0 false)),(.out o11),(.via (.endpt 0 o6))⟩,
⟨⟨0,p1,p0,p55,p0,p68⟩,[0,1],o12,(.via (.endpt 1 o12)),(.via (.endpt 0 o12)),(.out o6),(.via (.ref 2 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof163 : meets 1 2 0 2 1 1 tab163 = true := by decide +kernel
def tab164 : List Row := [
⟨⟨p0,p65,p1,p15,p0,p2⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.out o0),(.via (.ref 1 o0 false))⟩,
⟨⟨0,p65,p0,p18,p1,p8⟩,[1,3],o1,(.via (.ref 2 o0 false)),(.via (.endpt 3 o1)),(.out o5),(.via (.ref 0 o0 false))⟩,
⟨⟨0,p66,p1,p18,p1,p69⟩,[0,1,3],o1,(.via (.ref 1 o0 false)),(.via (.ref 3 o0 false)),(.out o19),(.via (.ref 4 o0 false))⟩,
⟨⟨0,p66,p1,p19,p0,p56⟩,[0,3],o1,(.via (.endpt 3 o1)),(.via (.ref 2 o0 false)),(.out o11),(.via (.endpt 0 o6))⟩,
⟨⟨0,p2,p0,p55,p0,p70⟩,[0,1],o12,(.via (.endpt 1 o12)),(.via (.endpt 0 o12)),(.out o0),(.via (.ref 2 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof164 : meets 1 2 0 2 1 2 tab164 = true := by decide +kernel
def tab165 : List Row := [
⟨⟨p0,p65,p3,p15,p4,0⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.out o5),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof165 : meets 1 2 0 2 2 0 tab165 = true := by decide +kernel
def tab166 : List Row := [
⟨⟨p0,p65,p3,p15,p4,p1⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.out o5),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof166 : meets 1 2 0 2 2 1 tab166 = true := by decide +kernel
def tab167 : List Row := [
⟨⟨p0,p65,p3,p15,p4,p2⟩,[1],o0,(.via (.endpt 1 o15)),(.via (.endpt 0 o8)),(.out o0),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof167 : meets 1 2 0 2 2 2 tab167 = true := by decide +kernel
def tab168 : List Row := [
⟨⟨p0,p55,p5,0,p0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.endpt 1 o12)),(.via (.endpt 1 o20))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof168 : meets 1 2 1 0 1 0 tab168 = true := by decide +kernel
def tab169 : List Row := [
⟨⟨p0,p55,p5,0,p0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o20))⟩,
⟨⟨p0,p56,p60,0,p0,p0⟩,[1,2],o0,(.out o14),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨p57,p5,p61,0,p1,p1⟩,[1,2,3],o9,(.out o20),(.via (.ref 3 o0 false)),(.via (.ref 4 o0 false)),(.via (.ref 1 o0 false))⟩,
⟨⟨p59,p5,p0,0,p0,p1⟩,[2,3],o9,(.via (.ray o9 false true (.ref 5 o0 false) (.ref 3 o9 false) (.ref 6 o0 false))),(.via (.ref 2 o0 false)),(.via (.endpt 3 o9)),(.via (.endpt 2 o8))⟩,
⟨⟨p57,p6,p56,0,p1,p0⟩,[1,3],o9,(.out o16),(.via (.endpt 3 o9)),(.via (.ref 2 o0 false)),(.via (.endpt 1 o14))⟩,
⟨⟨p55,p59,p60,p1,p0,p0⟩,[2,1],o0,(.out o14),(.via (.ref 6 o2 false)),(.via (.endpt 1 o0)),(.via (.ray o0 false false (.ref 5 o0 false) (.ref 3 o9 false) (.ref 6 o0 false)))⟩,
⟨⟨p0,p56,p60,p1,p6,p1⟩,[1,2],o0,(.out o14),(.via (.endpt 2 o0)),(.via (.ref 5 o2 false)),(.via (.ray o0 false true (.ray o4 false false (.ref 5 o0 false) (.ref 3 o9 false) (.ref 6 o0 false)) (.ref 6 o0 false) (.ray o5 false true (.ref 5 o0 false) (.ref 3 o9 false) (.ref 6 o0 false))))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof169 : meets 1 2 1 0 1 1 tab169 = true := by decide +kernel
def tab170 : List Row := [
⟨⟨p0,p55,p5,0,p0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.via (.endpt 1 o20))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof170 : meets 1 2 1 0 1 2 tab170 = true := by decide +kernel
def tab171 : List Row := [
⟨⟨p0,p55,p10,0,p4,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.endpt 1 o12)),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof171 : meets 1 2 1 0 2 0 tab171 = true := by decide +kernel
def tab172 : List Row := [
⟨⟨p0,p55,p10,0,p4,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨p0,p56,p64,0,p4,p0⟩,[1,2],o0,(.out o14),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof172 : meets 1 2 1 0 2 1 tab172 = true := by decide +kernel
def tab173 : List Row := [
⟨⟨p0,p55,p10,0,p4,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof173 : meets 1 2 1 0 2 2 tab173 = true := by decide +kernel
def tab174 : List Row := [
⟨⟨p0,p57,p1,p0,0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.endpt 1 o14)),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof174 : meets 1 2 1 1 0 0 tab174 = true := by decide +kernel
def tab175 : List Row := [
⟨⟨p0,p57,p1,p0,0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.ref 0 o14 true))⟩,
⟨⟨p55,p59,p60,p1,0,p0⟩,[2,1],o0,(.out o14),(.via (.ref 2 o0 false)),(.via (.ref 0 o0 false)),(.via (.ref 2 o0 true))⟩,
⟨⟨p56,p0,p60,p0,0,p0⟩,[2,1],o2,(.out o8),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.via (.ref 1 o0 true))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof175 : meets 1 2 1 1 0 1 tab175 = true := by decide +kernel
def tab176 : List Row := [
⟨⟨p0,p57,p1,p0,0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof176 : meets 1 2 1 1 0 2 tab176 = true := by decide +kernel
def tab177 : List Row := [
⟨⟨p0,p57,p5,p0,p0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨p55,p59,p5,p1,p0,0⟩,[1,2],o6,(.out o14),(.via (.endpt 2 o6)),(.via (.ref 0 o0 false)),(.via (.ref 3 o0 false))⟩,
⟨⟨p1,p57,p6,p0,p1,0⟩,[1,3],o7,(.via (.ray o17 true true (.ref 4 o0 false) (.ref 2 o17 true) (.ref 5 o0 false))),(.via (.endpt 3 o7)),(.via (.ref 3 o0 false)),(.via (.ref 0 o0 false))⟩,
⟨⟨p60,p59,p6,p1,p1,0⟩,[1,2,3],o9,(.out o16),(.via (.ref 6 o0 false)),(.via (.ref 2 o0 false)),(.via (.ref 1 o0 false))⟩,
⟨⟨p55,p59,p60,p1,p0,p0⟩,[2,1],o0,(.out o14),(.via (.ref 5 o2 false)),(.via (.endpt 1 o0)),(.via (.ray o0 false false (.ref 4 o0 false) (.ref 2 o17 true) (.ref 5 o0 false)))⟩,
⟨⟨p0,p56,p60,p1,p6,p1⟩,[1,2],o0,(.out o14),(.via (.endpt 2 o0)),(.via (.ref 4 o2 false)),(.via (.ray o0 false true (.ray o4 false false (.ref 4 o0 false) (.ref 2 o17 true) (.ref 5 o0 false)) (.ref 5 o0 false) (.ray o5 false true (.ref 4 o0 false) (.ref 2 o17 true) (.ref 5 o0 false))))⟩,
⟨⟨p61,p1,p55,p0,p0,0⟩,[2,3],o9,(.out o8),(.via (.ref 3 o0 false)),(.via (.endpt 3 o9)),(.via (.endpt 2 o9))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof177 : meets 1 2 1 1 1 0 tab177 = true := by decide +kernel
def tab178 : List Row := [
⟨⟨p0,p57,p5,p0,p0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.ref 2 o16 true))⟩,
⟨⟨p55,p59,p71,p1,p0,p0⟩,[2,1],o0,(.out o14),(.via (.ref 3 o0 false)),(.via (.ref 0 o0 false)),(.via (.ray o0 false false (.ref 1 o0 false) (.ref 2 o17 true) (.ref 3 o2 false)))⟩,
⟨⟨p1,p57,p6,p6,p1,p0⟩,[1,3],o7,(.via (.ray o17 true true (.ref 1 o0 false) (.ref 2 o17 true) (.ref 3 o2 false))),(.via (.ref 0 o16 true)),(.via (.ray o1 false true (.ref 1 o0 false) (.ref 2 o17 true) (.ref 3 o2 false))),(.via (.ref 0 o0 false))⟩,
⟨⟨p56,p0,p71,p0,p1,p6⟩,[2,1],o2,(.out o8),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.via (.ray o2 false true (.ray o4 false false (.ref 1 o0 false) (.ref 2 o17 true) (.ref 3 o2 false)) (.ref 3 o2 false) (.ray o5 false true (.ref 1 o0 false) (.ref 2 o17 true) (.ref 3 o2 false))))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof178 : meets 1 2 1 1 1 1 tab178 = true := by decide +kernel
def tab179 : List Row := [
⟨⟨p0,p57,p5,p0,p0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.via (.ref 1 o0 false))⟩,
⟨⟨p1,p57,p6,p9,p1,p8⟩,[1,3],o7,(.via (.ray o17 true true (.ref 2 o0 false) (.ref 1 o17 true) (.ref 3 o0 false))),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩,
⟨⟨p55,p59,p72,p1,p0,p0⟩,[2,1],o0,(.out o14),(.via (.ref 3 o2 false)),(.via (.endpt 1 o0)),(.via (.ray o0 false false (.ref 2 o0 false) (.ref 1 o17 true) (.ref 3 o0 false)))⟩,
⟨⟨p0,p56,p72,p1,p6,p1⟩,[1,2],o0,(.out o14),(.via (.endpt 2 o0)),(.via (.ref 2 o2 false)),(.via (.ray o0 false true (.ray o4 false false (.ref 2 o0 false) (.ref 1 o17 true) (.ref 3 o0 false)) (.ref 3 o0 false) (.ray o5 false true (.ref 2 o0 false) (.ref 1 o17 true) (.ref 3 o0 false))))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof179 : meets 1 2 1 1 1 2 tab179 = true := by decide +kernel
def tab180 : List Row := [
⟨⟨p0,p57,p10,p0,p4,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨p55,p59,p10,p1,p4,0⟩,[1,2],o6,(.out o14),(.via (.endpt 2 o6)),(.via (.ref 0 o0 false)),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof180 : meets 1 2 1 1 2 0 tab180 = true := by decide +kernel
def tab181 : List Row := [
⟨⟨p0,p57,p10,p0,p4,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨p55,p59,p73,p1,p4,p0⟩,[2,1],o0,(.out o14),(.via (.ref 2 o0 false)),(.via (.ref 0 o0 false)),(.out o3)⟩,
⟨⟨p56,p0,p73,p0,p3,p11⟩,[2,1],o2,(.out o8),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.out o1)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof181 : meets 1 2 1 1 2 1 tab181 = true := by decide +kernel
def tab182 : List Row := [
⟨⟨p0,p57,p10,p0,p4,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof182 : meets 1 2 1 1 2 2 tab182 = true := by decide +kernel
def tab183 : List Row := [
⟨⟨p0,p65,p1,p15,0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof183 : meets 1 2 1 2 0 0 tab183 = true := by decide +kernel
def tab184 : List Row := [
⟨⟨p0,p65,p1,p15,0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof184 : meets 1 2 1 2 0 1 tab184 = true := by decide +kernel
def tab185 : List Row := [
⟨⟨p0,p65,p1,p15,0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof185 : meets 1 2 1 2 0 2 tab185 = true := by decide +kernel
def tab186 : List Row := [
⟨⟨p0,p65,p5,p15,p0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.via (.ref 1 o0 false))⟩,
⟨⟨p1,p65,p6,p15,p1,0⟩,[1,3],o7,(.via (.ray o17 true true (.ray o4 false false (.endpt 2 o3) (.endpt 2 o5) (.ref 1 o17 true)) (.ref 1 o17 true) (.ray o5 false true (.endpt 2 o3) (.endpt 2 o5) (.ref 1 o17 true)))),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof186 : meets 1 2 1 2 1 0 tab186 = true := by decide +kernel
def tab187 : List Row := [
⟨⟨p0,p65,p5,p15,p0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.via (.ref 1 o0 false))⟩,
⟨⟨p1,p65,p6,p16,p1,p0⟩,[1,3],o7,(.via (.ray o17 true true (.ray o4 false false (.endpt 2 o3) (.endpt 2 o5) (.ref 1 o17 true)) (.ref 1 o17 true) (.ray o5 false true (.endpt 2 o3) (.endpt 2 o5) (.ref 1 o17 true)))),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof187 : meets 1 2 1 2 1 1 tab187 = true := by decide +kernel
def tab188 : List Row := [
⟨⟨p0,p65,p5,p15,p0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.via (.ref 1 o0 false))⟩,
⟨⟨p1,p65,p6,p18,p1,p8⟩,[1,3],o7,(.via (.ray o17 true true (.ray o4 false false (.endpt 2 o3) (.endpt 2 o5) (.ref 1 o17 true)) (.ref 1 o17 true) (.ray o5 false true (.endpt 2 o3) (.endpt 2 o5) (.ref 1 o17 true)))),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof188 : meets 1 2 1 2 1 2 tab188 = true := by decide +kernel
def tab189 : List Row := [
⟨⟨p0,p65,p10,p15,p4,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof189 : meets 1 2 1 2 2 0 tab189 = true := by decide +kernel
def tab190 : List Row := [
⟨⟨p0,p65,p10,p15,p4,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof190 : meets 1 2 1 2 2 1 tab190 = true := by decide +kernel
def tab191 : List Row := [
⟨⟨p0,p65,p10,p15,p4,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof191 : meets 1 2 1 2 2 2 tab191 = true := by decide +kernel
def tab192 : List Row := [
⟨⟨p0,p55,p29,0,p0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.endpt 1 o12)),(.via (.endpt 1 o20))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof192 : meets 1 2 2 0 1 0 tab192 = true := by decide +kernel
def tab193 : List Row := [
⟨⟨p0,p55,p29,0,p0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o20))⟩,
⟨⟨p0,p56,p74,0,p0,p0⟩,[1,2],o0,(.out o14),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨p75,p29,p76,0,p1,p1⟩,[1,2,3],o9,(.out o20),(.via (.ref 3 o0 false)),(.via (.ref 4 o0 false)),(.via (.ref 1 o0 false))⟩,
⟨⟨p77,p29,p0,0,p0,p1⟩,[2,3],o9,(.out o10),(.via (.ref 2 o0 false)),(.via (.endpt 3 o9)),(.via (.endpt 2 o8))⟩,
⟨⟨p75,p32,p56,0,p1,p0⟩,[1,3],o9,(.out o16),(.via (.endpt 3 o9)),(.via (.ref 2 o0 false)),(.via (.endpt 1 o14))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof193 : meets 1 2 2 0 1 1 tab193 = true := by decide +kernel
def tab194 : List Row := [
⟨⟨p0,p55,p29,0,p0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.via (.endpt 1 o20))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof194 : meets 1 2 2 0 1 2 tab194 = true := by decide +kernel
def tab195 : List Row := [
⟨⟨p0,p55,p30,0,p4,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.endpt 1 o12)),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof195 : meets 1 2 2 0 2 0 tab195 = true := by decide +kernel
def tab196 : List Row := [
⟨⟨p0,p55,p30,0,p4,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨p0,p56,p78,0,p4,p0⟩,[1,2],o0,(.out o14),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof196 : meets 1 2 2 0 2 1 tab196 = true := by decide +kernel
def tab197 : List Row := [
⟨⟨p0,p55,p30,0,p4,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof197 : meets 1 2 2 0 2 2 tab197 = true := by decide +kernel
def tab198 : List Row := [
⟨⟨p0,p57,p31,p0,0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.endpt 1 o14)),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof198 : meets 1 2 2 1 0 0 tab198 = true := by decide +kernel
def tab199 : List Row := [
⟨⟨p0,p57,p31,p0,0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o18))⟩,
⟨⟨p55,p59,p74,p1,0,p0⟩,[2,1],o0,(.out o14),(.via (.ref 2 o0 false)),(.via (.ref 0 o0 false)),(.via (.ref 3 o0 false))⟩,
⟨⟨p56,p0,p74,p0,0,p0⟩,[2,1],o2,(.out o8),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.via (.ref 4 o0 false))⟩,
⟨⟨p55,p31,p76,p1,0,p1⟩,[2,1],o21,(.out o20),(.via (.ref 4 o0 false)),(.via (.endpt 1 o21)),(.via (.ref 1 o0 false))⟩,
⟨⟨p56,p75,p76,p0,0,p1⟩,[2,1],o23,(.out o10),(.via (.ref 3 o0 false)),(.via (.endpt 1 o23)),(.via (.ref 2 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof199 : meets 1 2 2 1 0 1 tab199 = true := by decide +kernel
def tab200 : List Row := [
⟨⟨p0,p57,p31,p0,0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof200 : meets 1 2 2 1 0 2 tab200 = true := by decide +kernel
def tab201 : List Row := [
⟨⟨p0,p57,p29,p0,p0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨p55,p59,p29,p1,p0,0⟩,[1,2],o6,(.out o14),(.via (.endpt 2 o6)),(.via (.ref 0 o0 false)),(.via (.ref 3 o0 false))⟩,
⟨⟨p31,p57,p32,p0,p1,0⟩,[1,3],o7,(.out o20),(.via (.endpt 3 o7)),(.via (.ref 3 o0 false)),(.via (.ref 0 o0 false))⟩,
⟨⟨p74,p59,p32,p1,p1,0⟩,[1,2,3],o9,(.out o16),(.via (.ref 4 o0 false)),(.via (.ref 2 o0 false)),(.via (.ref 1 o0 false))⟩,
⟨⟨p76,p31,p55,p0,p0,0⟩,[2,3],o9,(.out o8),(.via (.ref 3 o0 false)),(.via (.endpt 3 o9)),(.via (.endpt 2 o9))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof201 : meets 1 2 2 1 1 0 tab201 = true := by decide +kernel
def tab202 : List Row := [
⟨⟨p0,p57,p29,p0,p0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨p55,p59,p79,p1,p0,p0⟩,[2,1],o0,(.out o14),(.via (.ref 3 o0 false)),(.via (.ref 0 o0 false)),(.via (.ray o0 false false (.ref 1 o0 false) (.ref 2 o1 false) (.ref 3 o2 false)))⟩,
⟨⟨p31,p57,p32,p6,p1,p0⟩,[1,3],o7,(.out o20),(.via (.endpt 3 o7)),(.via (.ray o1 false true (.ref 1 o0 false) (.ref 2 o1 false) (.ref 3 o2 false))),(.via (.ref 0 o0 false))⟩,
⟨⟨p56,p0,p79,p0,p1,p6⟩,[2,1],o2,(.out o8),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.via (.ray o2 false true (.ray o4 false false (.ref 1 o0 false) (.ref 2 o1 false) (.ref 3 o2 false)) (.ref 3 o2 false) (.ray o5 false true (.ref 1 o0 false) (.ref 2 o1 false) (.ref 3 o2 false))))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof202 : meets 1 2 2 1 1 1 tab202 = true := by decide +kernel
def tab203 : List Row := [
⟨⟨p0,p57,p29,p0,p0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.via (.ref 1 o0 false))⟩,
⟨⟨p31,p57,p32,p9,p1,p8⟩,[1,3],o7,(.out o20),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof203 : meets 1 2 2 1 1 2 tab203 = true := by decide +kernel
def tab204 : List Row := [
⟨⟨p0,p57,p30,p0,p4,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨p55,p59,p30,p1,p4,0⟩,[1,2],o6,(.out o14),(.via (.endpt 2 o6)),(.via (.ref 0 o0 false)),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof204 : meets 1 2 2 1 2 0 tab204 = true := by decide +kernel
def tab205 : List Row := [
⟨⟨p0,p57,p30,p0,p4,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.out o3)⟩,
⟨⟨p55,p59,p80,p1,p4,p0⟩,[2,1],o0,(.out o14),(.via (.ref 2 o0 false)),(.via (.ref 0 o0 false)),(.out o3)⟩,
⟨⟨p56,p0,p80,p0,p3,p11⟩,[2,1],o2,(.out o8),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.out o1)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof205 : meets 1 2 2 1 2 1 tab205 = true := by decide +kernel
def tab206 : List Row := [
⟨⟨p0,p57,p30,p0,p4,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof206 : meets 1 2 2 1 2 2 tab206 = true := by decide +kernel
def tab207 : List Row := [
⟨⟨p0,p65,p31,p15,0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof207 : meets 1 2 2 2 0 0 tab207 = true := by decide +kernel
def tab208 : List Row := [
⟨⟨p0,p65,p31,p15,0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof208 : meets 1 2 2 2 0 1 tab208 = true := by decide +kernel
def tab209 : List Row := [
⟨⟨p0,p65,p31,p15,0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof209 : meets 1 2 2 2 0 2 tab209 = true := by decide +kernel
def tab210 : List Row := [
⟨⟨p0,p65,p29,p15,p0,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.via (.ref 1 o0 false))⟩,
⟨⟨p31,p65,p32,p15,p1,0⟩,[1,3],o7,(.out o20),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof210 : meets 1 2 2 2 1 0 tab210 = true := by decide +kernel
def tab211 : List Row := [
⟨⟨p0,p65,p29,p15,p0,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.via (.ref 1 o0 false))⟩,
⟨⟨p31,p65,p32,p16,p1,p0⟩,[1,3],o7,(.out o20),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof211 : meets 1 2 2 2 1 1 tab211 = true := by decide +kernel
def tab212 : List Row := [
⟨⟨p0,p65,p29,p15,p0,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.via (.ref 1 o0 false))⟩,
⟨⟨p31,p65,p32,p18,p1,p8⟩,[1,3],o7,(.out o20),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof212 : meets 1 2 2 2 1 2 tab212 = true := by decide +kernel
def tab213 : List Row := [
⟨⟨p0,p65,p30,p15,p4,0⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof213 : meets 1 2 2 2 2 0 tab213 = true := by decide +kernel
def tab214 : List Row := [
⟨⟨p0,p65,p30,p15,p4,p1⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o5),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof214 : meets 1 2 2 2 2 1 tab214 = true := by decide +kernel
def tab215 : List Row := [
⟨⟨p0,p65,p30,p15,p4,p2⟩,[1],o0,(.via (.endpt 1 o17)),(.via (.endpt 0 o9)),(.out o0),(.out o3)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof215 : meets 1 2 2 2 2 2 tab215 = true := by decide +kernel
def tab216 : List Row := [
⟨⟨p81,0,p82,0,p0,0⟩,[1],o0,(.out o8),(.via (.endpt 0 o6)),(.via (.ref 0 o5 true)),(.via (.endpt 0 o0))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof216 : meets 2 0 0 0 1 0 tab216 = true := by decide +kernel
def tab217 : List Row := [
⟨⟨p81,0,p82,0,p0,p1⟩,[1],o0,(.out o8),(.via (.endpt 0 o6)),(.via (.endpt 1 o1)),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof217 : meets 2 0 0 0 1 1 tab217 = true := by decide +kernel
def tab218 : List Row := [
⟨⟨p81,0,p82,0,p0,p2⟩,[1],o0,(.out o8),(.via (.endpt 0 o6)),(.via (.endpt 1 o1)),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof218 : meets 2 0 0 0 1 2 tab218 = true := by decide +kernel
def tab219 : List Row := [
⟨⟨p81,p82,0,p0,0,0⟩,[1],o0,(.out o10),(.via (.endpt 0 o6)),(.via (.endpt 0 o0)),(.via (.ref 0 o2 true))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof219 : meets 2 0 0 1 0 0 tab219 = true := by decide +kernel
def tab220 : List Row := [
⟨⟨p81,p82,0,p0,0,p1⟩,[1],o0,(.out o10),(.via (.endpt 0 o6)),(.via (.ref 0 o5 true)),(.via (.endpt 1 o1))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof220 : meets 2 0 0 1 0 1 tab220 = true := by decide +kernel
def tab221 : List Row := [
⟨⟨p81,p82,0,p0,0,p2⟩,[1],o0,(.out o10),(.via (.endpt 0 o6)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o1))⟩,
⟨⟨0,p81,p83,p1,0,p8⟩,[2,1],o0,(.out o14),(.via (.ref 2 o0 false)),(.via (.ref 0 o0 false)),(.out o1)⟩,
⟨⟨0,p81,p83,p0,0,p8⟩,[2,1],o2,(.out o14),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.out o1)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof221 : meets 2 0 0 1 0 2 tab221 = true := by decide +kernel
def tab222 : List Row := [
⟨⟨p81,p82,p82,p0,p0,0⟩,[1],o0,(.out o8),(.via (.endpt 0 o6)),(.via (.ref 1 o1 true)),(.via (.ref 1 o1 false))⟩,
⟨⟨0,p81,p82,p1,p0,0⟩,[1,2],o0,(.out o14),(.via (.endpt 2 o0)),(.via (.ref 0 o1 false)),(.via (.ref 0 o1 true))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof222 : meets 2 0 0 1 1 0 tab222 = true := by decide +kernel
def tab223 : List Row := [
⟨⟨p81,p82,p82,p0,p0,p1⟩,[1],o0,(.out o8),(.via (.endpt 0 o6)),(.via (.ray o4 false false (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false))),(.via (.ref 1 o1 false))⟩,
⟨⟨0,p81,p82,p1,p6,p1⟩,[1,2],o0,(.out o14),(.via (.endpt 2 o0)),(.via (.ref 0 o1 false)),(.via (.ray o0 false true (.ray o4 false false (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false)) (.ref 1 o0 false) (.ray o5 false true (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false))))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof223 : meets 2 0 0 1 1 1 tab223 = true := by decide +kernel
def tab224 : List Row := [
⟨⟨p81,p82,p82,p0,p0,p2⟩,[1],o0,(.out o8),(.via (.endpt 0 o6)),(.via (.ref 1 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨0,p81,p84,p1,p0,p8⟩,[2,1],o0,(.out o14),(.via (.ref 3 o0 false)),(.via (.ref 0 o0 false)),(.out o1)⟩,
⟨⟨0,p82,p81,p9,p1,p8⟩,[1,3],o1,(.out o20),(.via (.endpt 3 o1)),(.out o5),(.via (.ref 0 o0 false))⟩,
⟨⟨0,p81,p84,p0,p1,p9⟩,[2,1],o2,(.out o14),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.out o1)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof224 : meets 2 0 0 1 1 2 tab224 = true := by decide +kernel
def tab225 : List Row := [
⟨⟨p81,0,p85,0,p0,0⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ref 0 o0 false)),(.via (.endpt 1 o17))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof225 : meets 2 0 1 0 1 0 tab225 = true := by decide +kernel
def tab226 : List Row := [
⟨⟨p81,0,p85,0,p0,p1⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.endpt 1 o1)),(.via (.endpt 1 o20))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof226 : meets 2 0 1 0 1 1 tab226 = true := by decide +kernel
def tab227 : List Row := [
⟨⟨p81,0,p85,0,p0,p2⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.endpt 1 o1)),(.via (.endpt 1 o20))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof227 : meets 2 0 1 0 1 2 tab227 = true := by decide +kernel
def tab228 : List Row := [
⟨⟨p81,p82,p1,p0,0,0⟩,[1],o0,(.out o10),(.via (.endpt 0 o9)),(.via (.endpt 1 o12)),(.via (.ref 0 o2 true))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof228 : meets 2 0 1 1 0 0 tab228 = true := by decide +kernel
def tab229 : List Row := [
⟨⟨p81,p82,p1,p0,0,p1⟩,[1],o0,(.out o10),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o18))⟩,
⟨⟨0,p81,p85,p1,0,p0⟩,[2,1],o0,(.out o14),(.via (.ref 2 o0 false)),(.via (.ref 0 o0 false)),(.via (.ref 3 o0 false))⟩,
⟨⟨0,p81,p85,p0,0,p0⟩,[2,1],o2,(.out o14),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.via (.ref 3 o21 true))⟩,
⟨⟨0,p1,p86,p1,0,p1⟩,[2,1],o21,(.via (.ref 2 o21 true)),(.via (.ref 3 o21 true)),(.via (.endpt 1 o21)),(.via (.ref 1 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof229 : meets 2 0 1 1 0 1 tab229 = true := by decide +kernel
def tab230 : List Row := [
⟨⟨p81,p82,p1,p0,0,p2⟩,[1],o0,(.out o10),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o18))⟩,
⟨⟨0,p81,p87,p1,0,p8⟩,[2,1],o0,(.out o14),(.via (.ref 2 o0 false)),(.via (.ref 0 o0 false)),(.out o1)⟩,
⟨⟨0,p81,p87,p0,0,p8⟩,[2,1],o2,(.out o14),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.out o1)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof230 : meets 2 0 1 1 0 2 tab230 = true := by decide +kernel
def tab231 : List Row := [
⟨⟨p81,p82,p85,p0,p0,0⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨0,p81,p85,p1,p0,0⟩,[1,2],o0,(.out o14),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.via (.ref 3 o0 false))⟩,
⟨⟨p1,p82,p86,p0,p1,0⟩,[1,2],o23,(.out o20),(.via (.endpt 2 o23)),(.via (.ref 3 o0 false)),(.via (.ref 0 o0 false))⟩,
⟨⟨p85,p81,p86,p1,p1,0⟩,[1,2],o21,(.out o16),(.via (.endpt 2 o21)),(.via (.ref 2 o0 false)),(.via (.ref 1 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof231 : meets 2 0 1 1 1 0 tab231 = true := by decide +kernel
def tab232 : List Row := [
⟨⟨p81,p82,p85,p0,p0,p1⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ray o4 false false (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false))),(.via (.ref 1 o1 false))⟩,
⟨⟨p1,p86,p82,p1,p6,p1⟩,[1,2],o6,(.out o14),(.via (.endpt 2 o6)),(.via (.ref 0 o1 false)),(.via (.ray o0 false true (.ray o4 false false (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false)) (.ref 1 o0 false) (.ray o5 false true (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false))))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof232 : meets 2 0 1 1 1 1 tab232 = true := by decide +kernel
def tab233 : List Row := [
⟨⟨p81,p82,p85,p0,p0,p2⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨0,p81,p88,p1,p0,p8⟩,[2,1],o0,(.out o14),(.via (.ref 3 o0 false)),(.via (.ref 0 o0 false)),(.out o1)⟩,
⟨⟨p1,p82,p86,p9,p1,p8⟩,[1,3],o7,(.out o20),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩,
⟨⟨0,p81,p88,p0,p1,p9⟩,[2,1],o2,(.out o14),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.out o1)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof233 : meets 2 0 1 1 1 2 tab233 = true := by decide +kernel
def tab234 : List Row := [
⟨⟨p81,0,p89,0,p0,0⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ref 0 o0 false)),(.via (.endpt 1 o17))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof234 : meets 2 0 2 0 1 0 tab234 = true := by decide +kernel
def tab235 : List Row := [
⟨⟨p81,0,p89,0,p0,p1⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.endpt 1 o1)),(.via (.endpt 1 o20))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof235 : meets 2 0 2 0 1 1 tab235 = true := by decide +kernel
def tab236 : List Row := [
⟨⟨p81,0,p89,0,p0,p2⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.endpt 1 o1)),(.via (.endpt 1 o20))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof236 : meets 2 0 2 0 1 2 tab236 = true := by decide +kernel
def tab237 : List Row := [
⟨⟨p81,p82,p31,p0,0,0⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.endpt 1 o12)),(.via (.ref 0 o2 true))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof237 : meets 2 0 2 1 0 0 tab237 = true := by decide +kernel
def tab238 : List Row := [
⟨⟨p81,p82,p31,p0,0,p1⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o18))⟩,
⟨⟨0,p81,p89,p1,0,p0⟩,[2,1],o0,(.out o14),(.via (.ref 2 o0 false)),(.via (.ref 0 o0 false)),(.via (.ref 3 o0 false))⟩,
⟨⟨0,p81,p89,p0,0,p0⟩,[2,1],o2,(.out o14),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.via (.ref 4 o0 false))⟩,
⟨⟨0,p31,p90,p1,0,p1⟩,[2,1],o21,(.out o20),(.via (.ref 4 o0 false)),(.via (.endpt 1 o21)),(.via (.ref 1 o0 false))⟩,
⟨⟨0,p31,p90,p0,0,p1⟩,[2,1],o23,(.out o20),(.via (.ref 3 o0 false)),(.via (.endpt 1 o23)),(.via (.ref 2 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof238 : meets 2 0 2 1 0 1 tab238 = true := by decide +kernel
def tab239 : List Row := [
⟨⟨p81,p82,p31,p0,0,p2⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o18))⟩,
⟨⟨0,p81,p91,p1,0,p8⟩,[2,1],o0,(.out o14),(.via (.ref 2 o0 false)),(.via (.ref 0 o0 false)),(.out o1)⟩,
⟨⟨0,p81,p91,p0,0,p8⟩,[2,1],o2,(.out o14),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.out o1)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof239 : meets 2 0 2 1 0 2 tab239 = true := by decide +kernel
def tab240 : List Row := [
⟨⟨p81,p82,p89,p0,p0,0⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨0,p81,p89,p1,p0,0⟩,[1,2],o0,(.out o14),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.via (.ref 3 o0 false))⟩,
⟨⟨p31,p82,p90,p0,p1,0⟩,[1,2],o23,(.out o20),(.via (.endpt 2 o23)),(.via (.ref 3 o0 false)),(.via (.ref 0 o0 false))⟩,
⟨⟨p89,p81,p90,p1,p1,0⟩,[1,2],o21,(.out o16),(.via (.endpt 2 o21)),(.via (.ref 2 o0 false)),(.via (.ref 1 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof240 : meets 2 0 2 1 1 0 tab240 = true := by decide +kernel
def tab241 : List Row := [
⟨⟨p81,p82,p89,p0,p0,p1⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ray o4 false false (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false))),(.via (.ref 1 o1 false))⟩,
⟨⟨p31,p90,p82,p1,p6,p1⟩,[1,2],o6,(.out o14),(.via (.endpt 2 o6)),(.via (.ref 0 o1 false)),(.via (.ray o0 false true (.ray o4 false false (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false)) (.ref 1 o0 false) (.ray o5 false true (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false))))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof241 : meets 2 0 2 1 1 1 tab241 = true := by decide +kernel
def tab242 : List Row := [
⟨⟨p81,p82,p89,p0,p0,p2⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨0,p81,p92,p1,p0,p8⟩,[2,1],o0,(.out o14),(.via (.ref 3 o0 false)),(.via (.ref 0 o0 false)),(.out o1)⟩,
⟨⟨p31,p82,p90,p9,p1,p8⟩,[1,3],o7,(.out o20),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩,
⟨⟨0,p81,p92,p0,p1,p9⟩,[2,1],o2,(.out o14),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.out o1)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof242 : meets 2 0 2 1 1 2 tab242 = true := by decide +kernel
def tab243 : List Row := [
⟨⟨p81,p1,p82,0,p0,0⟩,[1],o0,(.out o8),(.via (.endpt 0 o8)),(.via (.ref 0 o5 true)),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof243 : meets 2 1 0 0 1 0 tab243 = true := by decide +kernel
def tab244 : List Row := [
⟨⟨p81,p1,p82,0,p0,p1⟩,[1],o0,(.out o8),(.via (.endpt 0 o8)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o18))⟩,
⟨⟨p81,p0,p85,0,p0,p0⟩,[1,2],o0,(.out o8),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.via (.ref 1 o2 true))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof244 : meets 2 1 0 0 1 1 tab244 = true := by decide +kernel
def tab245 : List Row := [
⟨⟨p81,p1,p82,0,p0,p2⟩,[1],o0,(.out o8),(.via (.endpt 0 o8)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o18))⟩,
⟨⟨p81,p0,p93,0,p0,p8⟩,[1,2],o0,(.out o8),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.out o1)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof245 : meets 2 1 0 0 1 2 tab245 = true := by decide +kernel
def tab246 : List Row := [
⟨⟨p81,p85,0,p0,0,0⟩,[1],o0,(.out o10),(.via (.endpt 0 o8)),(.via (.endpt 1 o14)),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof246 : meets 2 1 0 1 0 0 tab246 = true := by decide +kernel
def tab247 : List Row := [
⟨⟨p81,p85,0,p0,0,p1⟩,[1],o0,(.out o10),(.via (.endpt 0 o8)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o1))⟩,
⟨⟨p1,p86,p85,p1,0,p0⟩,[2,1],o0,(.out o14),(.via (.ref 2 o0 false)),(.via (.ref 0 o0 false)),(.via (.ref 3 o23 true))⟩,
⟨⟨p0,p81,p85,p0,0,p0⟩,[2,1],o2,(.out o14),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.via (.endpt 2 o11))⟩,
⟨⟨p1,0,p86,p1,0,p1⟩,[1,2],o11,(.via (.ref 1 o23 true)),(.via (.endpt 2 o11)),(.via (.endpt 1 o20)),(.via (.ref 1 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof247 : meets 2 1 0 1 0 1 tab247 = true := by decide +kernel
def tab248 : List Row := [
⟨⟨p81,p85,0,p0,0,p2⟩,[1],o0,(.out o10),(.via (.endpt 0 o8)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o1))⟩,
⟨⟨p1,p86,p94,p1,0,p8⟩,[2,1],o0,(.out o14),(.via (.ref 2 o0 false)),(.via (.ref 0 o0 false)),(.out o1)⟩,
⟨⟨p0,p81,p94,p0,0,p8⟩,[2,1],o2,(.out o14),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.out o1)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof248 : meets 2 1 0 1 0 2 tab248 = true := by decide +kernel
def tab249 : List Row := [
⟨⟨p81,p85,p82,p0,p0,0⟩,[1],o0,(.out o8),(.via (.endpt 0 o8)),(.via (.ref 1 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨p1,p86,p82,p1,p0,0⟩,[1,2],o6,(.out o14),(.via (.endpt 2 o6)),(.via (.ref 0 o0 false)),(.via (.ref 3 o0 false))⟩,
⟨⟨0,p85,p81,p0,p1,0⟩,[1,3],o1,(.out o20),(.via (.endpt 3 o1)),(.via (.ref 3 o0 false)),(.via (.ref 0 o0 false))⟩,
⟨⟨p85,p86,p81,p1,p1,0⟩,[1,3],o15,(.out o16),(.via (.endpt 3 o15)),(.via (.ref 2 o0 false)),(.via (.ref 1 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof249 : meets 2 1 0 1 1 0 tab249 = true := by decide +kernel
def tab250 : List Row := [
⟨⟨p81,p85,p82,p0,p0,p1⟩,[1],o0,(.out o8),(.via (.endpt 0 o8)),(.via (.ray o4 false false (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false))),(.via (.ref 1 o1 false))⟩,
⟨⟨0,p81,p85,p1,p6,p1⟩,[1,2],o0,(.out o14),(.via (.endpt 2 o0)),(.via (.ref 0 o1 false)),(.via (.ray o0 false true (.ray o4 false false (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false)) (.ref 1 o0 false) (.ray o5 false true (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false))))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof250 : meets 2 1 0 1 1 1 tab250 = true := by decide +kernel
def tab251 : List Row := [
⟨⟨p81,p85,p82,p0,p0,p2⟩,[1],o0,(.out o8),(.via (.endpt 0 o8)),(.via (.ref 1 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨p1,p86,p95,p1,p0,p8⟩,[2,1],o0,(.out o14),(.via (.ref 3 o0 false)),(.via (.ref 0 o0 false)),(.out o1)⟩,
⟨⟨0,p85,p81,p9,p1,p8⟩,[1,3],o1,(.out o20),(.via (.endpt 3 o1)),(.out o5),(.via (.ref 0 o0 false))⟩,
⟨⟨p0,p81,p95,p0,p1,p9⟩,[2,1],o2,(.out o14),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.out o1)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof251 : meets 2 1 0 1 1 2 tab251 = true := by decide +kernel
def tab252 : List Row := [
⟨⟨p81,p1,p85,0,p0,0⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.endpt 1 o12)),(.via (.endpt 1 o20))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof252 : meets 2 1 1 0 1 0 tab252 = true := by decide +kernel
def tab253 : List Row := [
⟨⟨p81,p1,p85,0,p0,p1⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o20))⟩,
⟨⟨p81,p0,p96,0,p0,p0⟩,[1,2],o0,(.out o8),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨p5,p85,p97,0,p1,p1⟩,[1,2,3],o9,(.out o20),(.via (.ref 3 o0 false)),(.via (.ref 4 o0 false)),(.via (.ref 1 o0 false))⟩,
⟨⟨p6,p85,p81,0,p0,p1⟩,[2,3],o9,(.out o10),(.via (.ref 2 o0 false)),(.via (.endpt 3 o9)),(.via (.endpt 2 o8))⟩,
⟨⟨p5,p86,p0,0,p1,p0⟩,[1,3],o9,(.via (.ray o15 false true (.ref 5 o0 false) (.ref 4 o15 false) (.ref 6 o0 false))),(.via (.endpt 3 o9)),(.via (.ref 2 o0 false)),(.via (.endpt 1 o14))⟩,
⟨⟨p82,p86,p96,p1,p0,p0⟩,[2,1],o0,(.out o14),(.via (.ref 6 o2 false)),(.via (.endpt 1 o0)),(.via (.ray o0 false false (.ref 5 o0 false) (.ref 4 o15 false) (.ref 6 o0 false)))⟩,
⟨⟨p0,p81,p96,p1,p6,p1⟩,[1,2],o0,(.out o14),(.via (.endpt 2 o0)),(.via (.ref 5 o2 false)),(.via (.ray o0 false true (.ray o4 false false (.ref 5 o0 false) (.ref 4 o15 false) (.ref 6 o0 false)) (.ref 6 o0 false) (.ray o5 false true (.ref 5 o0 false) (.ref 4 o15 false) (.ref 6 o0 false))))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof253 : meets 2 1 1 0 1 1 tab253 = true := by decide +kernel
def tab254 : List Row := [
⟨⟨p81,p1,p85,0,p0,p2⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o20))⟩,
⟨⟨p81,p0,p98,0,p0,p8⟩,[1,2],o0,(.out o8),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.out o1)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof254 : meets 2 1 1 0 1 2 tab254 = true := by decide +kernel
def tab255 : List Row := [
⟨⟨p81,p85,p1,p0,0,0⟩,[1],o0,(.out o10),(.via (.endpt 0 o9)),(.via (.endpt 1 o14)),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof255 : meets 2 1 1 1 0 0 tab255 = true := by decide +kernel
def tab256 : List Row := [
⟨⟨p81,p85,p1,p0,0,p1⟩,[1],o0,(.out o10),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o18))⟩,
⟨⟨p1,p86,p96,p1,0,p0⟩,[2,1],o0,(.out o14),(.via (.ref 2 o0 false)),(.via (.ref 0 o0 false)),(.via (.ref 3 o0 false))⟩,
⟨⟨p0,p81,p96,p0,0,p0⟩,[2,1],o2,(.out o14),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.via (.ref 4 o0 false))⟩,
⟨⟨p1,p1,p97,p1,0,p1⟩,[2,1],o21,(.via (.ref 5 o0 false)),(.via (.ref 4 o0 false)),(.via (.endpt 1 o21)),(.via (.ref 1 o0 false))⟩,
⟨⟨p0,p5,p97,p0,0,p1⟩,[2,1],o23,(.via (.ray o23 false true (.ref 5 o22 false) (.ref 4 o23 false) (.ref 6 o0 false))),(.via (.ref 3 o0 false)),(.via (.endpt 1 o23)),(.via (.ref 2 o0 false))⟩,
⟨⟨p0,p0,p96,p1,p97,p86⟩,[0,2,1],o21,(.via (.ref 3 o0 false)),(.via (.ray o22 false false (.ref 5 o22 false) (.ref 4 o23 false) (.ref 6 o0 false))),(.via (.ref 6 o11 false)),(.out o1)⟩,
⟨⟨p0,p86,p96,p1,p6,p1⟩,[1,2,3],o4,(.out o14),(.via (.ref 7 o0 false)),(.via (.ref 5 o19 false)),(.via (.ray o0 false true (.ray o4 false false (.ref 5 o22 false) (.ref 4 o23 false) (.ref 6 o0 false)) (.ref 6 o0 false) (.ray o5 false true (.ref 5 o22 false) (.ref 4 o23 false) (.ref 6 o0 false))))⟩,
⟨⟨p1,p86,p82,p0,p5,p0⟩,[2,3],o4,(.out o14),(.via (.ref 6 o0 false)),(.via (.endpt 3 o4)),(.via (.endpt 2 o19))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof256 : meets 2 1 1 1 0 1 tab256 = true := by decide +kernel
def tab257 : List Row := [
⟨⟨p81,p85,p1,p0,0,p2⟩,[1],o0,(.out o10),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o18))⟩,
⟨⟨p1,p86,p99,p1,0,p8⟩,[2,1],o0,(.out o14),(.via (.ref 2 o0 false)),(.via (.ref 0 o0 false)),(.out o1)⟩,
⟨⟨p0,p81,p99,p0,0,p8⟩,[2,1],o2,(.out o14),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.out o1)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof257 : meets 2 1 1 1 0 2 tab257 = true := by decide +kernel
def tab258 : List Row := [
⟨⟨p81,p85,p85,p0,p0,0⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.ref 1 o1 false))⟩,
⟨⟨p1,p86,p85,p1,p0,0⟩,[1,2],o6,(.out o14),(.via (.endpt 2 o6)),(.via (.ref 0 o1 false)),(.via (.ref 2 o1 false))⟩,
⟨⟨p96,p86,p86,p1,p1,0⟩,[1,2,3],o9,(.out o16),(.via (.ref 3 o7 true)),(.via (.ref 1 o1 false)),(.via (.ref 1 o0 false))⟩,
⟨⟨p97,p1,p1,p0,p0,0⟩,[2,3],o9,(.via (.ref 2 o7 true)),(.via (.ref 2 o1 false)),(.via (.endpt 3 o9)),(.via (.endpt 2 o9))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof258 : meets 2 1 1 1 1 0 tab258 = true := by decide +kernel
def tab259 : List Row := [
⟨⟨p81,p85,p85,p0,p0,p1⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ray o4 false false (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false))),(.via (.ref 1 o1 false))⟩,
⟨⟨p1,p86,p85,p1,p6,p1⟩,[1,2],o6,(.out o14),(.via (.endpt 2 o6)),(.via (.ref 0 o1 false)),(.via (.ray o0 false true (.ray o4 false false (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false)) (.ref 1 o0 false) (.ray o5 false true (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false))))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof259 : meets 2 1 1 1 1 1 tab259 = true := by decide +kernel
def tab260 : List Row := [
⟨⟨p81,p85,p85,p0,p0,p2⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨p1,p86,p100,p1,p0,p8⟩,[2,1],o0,(.out o14),(.via (.ref 3 o0 false)),(.via (.ref 0 o0 false)),(.out o1)⟩,
⟨⟨p1,p85,p86,p9,p1,p8⟩,[1,3],o7,(.out o20),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩,
⟨⟨p0,p81,p100,p0,p1,p9⟩,[2,1],o2,(.out o14),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.out o1)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof260 : meets 2 1 1 1 1 2 tab260 = true := by decide +kernel
def tab261 : List Row := [
⟨⟨p81,p1,p89,0,p0,0⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.endpt 1 o12)),(.via (.endpt 1 o20))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof261 : meets 2 1 2 0 1 0 tab261 = true := by decide +kernel
def tab262 : List Row := [
⟨⟨p81,p1,p89,0,p0,p1⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o20))⟩,
⟨⟨p81,p0,p101,0,p0,p0⟩,[1,2],o0,(.out o8),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨p29,p89,p102,0,p1,p1⟩,[1,2,3],o9,(.out o20),(.via (.ref 3 o0 false)),(.via (.ref 4 o0 false)),(.via (.ref 1 o0 false))⟩,
⟨⟨p32,p89,p81,0,p0,p1⟩,[2,3],o9,(.out o10),(.via (.ref 2 o0 false)),(.via (.endpt 3 o9)),(.via (.endpt 2 o8))⟩,
⟨⟨p29,p90,p0,0,p1,p0⟩,[1,3],o9,(.out o16),(.via (.endpt 3 o9)),(.via (.ref 2 o0 false)),(.via (.endpt 1 o14))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof262 : meets 2 1 2 0 1 1 tab262 = true := by decide +kernel
def tab263 : List Row := [
⟨⟨p81,p1,p89,0,p0,p2⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o20))⟩,
⟨⟨p81,p0,p103,0,p0,p8⟩,[1,2],o0,(.out o8),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.out o1)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof263 : meets 2 1 2 0 1 2 tab263 = true := by decide +kernel
def tab264 : List Row := [
⟨⟨p81,p85,p31,p0,0,0⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.endpt 1 o14)),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof264 : meets 2 1 2 1 0 0 tab264 = true := by decide +kernel
def tab265 : List Row := [
⟨⟨p81,p85,p31,p0,0,p1⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o18))⟩,
⟨⟨p1,p86,p101,p1,0,p0⟩,[2,1],o0,(.out o14),(.via (.ref 2 o0 false)),(.via (.ref 0 o0 false)),(.via (.ref 3 o0 false))⟩,
⟨⟨p0,p81,p101,p0,0,p0⟩,[2,1],o2,(.out o14),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.via (.ref 4 o0 false))⟩,
⟨⟨p1,p31,p102,p1,0,p1⟩,[2,1],o21,(.out o20),(.via (.ref 4 o0 false)),(.via (.endpt 1 o21)),(.via (.ref 1 o0 false))⟩,
⟨⟨p0,p29,p102,p0,0,p1⟩,[2,1],o23,(.out o20),(.via (.ref 3 o0 false)),(.via (.endpt 1 o23)),(.via (.ref 2 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof265 : meets 2 1 2 1 0 1 tab265 = true := by decide +kernel
def tab266 : List Row := [
⟨⟨p81,p85,p31,p0,0,p2⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o18))⟩,
⟨⟨p1,p86,p104,p1,0,p8⟩,[2,1],o0,(.out o14),(.via (.ref 2 o0 false)),(.via (.ref 0 o0 false)),(.out o1)⟩,
⟨⟨p0,p81,p104,p0,0,p8⟩,[2,1],o2,(.out o14),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.out o1)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof266 : meets 2 1 2 1 0 2 tab266 = true := by decide +kernel
def tab267 : List Row := [
⟨⟨p81,p85,p89,p0,p0,0⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨p1,p86,p89,p1,p0,0⟩,[1,2],o6,(.out o14),(.via (.endpt 2 o6)),(.via (.ref 0 o0 false)),(.via (.ref 3 o0 false))⟩,
⟨⟨p31,p85,p90,p0,p1,0⟩,[1,3],o7,(.out o20),(.via (.endpt 3 o7)),(.via (.ref 3 o0 false)),(.via (.ref 0 o0 false))⟩,
⟨⟨p101,p86,p90,p1,p1,0⟩,[1,2,3],o9,(.out o16),(.via (.ref 4 o0 false)),(.via (.ref 2 o0 false)),(.via (.ref 1 o0 false))⟩,
⟨⟨p102,p31,p1,p0,p0,0⟩,[2,3],o9,(.out o10),(.via (.ref 3 o0 false)),(.via (.endpt 3 o9)),(.via (.endpt 2 o9))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof267 : meets 2 1 2 1 1 0 tab267 = true := by decide +kernel
def tab268 : List Row := [
⟨⟨p81,p85,p89,p0,p0,p1⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ray o4 false false (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false))),(.via (.ref 1 o1 false))⟩,
⟨⟨p31,p90,p85,p1,p6,p1⟩,[1,2],o6,(.out o14),(.via (.endpt 2 o6)),(.via (.ref 0 o1 false)),(.via (.ray o0 false true (.ray o4 false false (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false)) (.ref 1 o0 false) (.ray o5 false true (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false))))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof268 : meets 2 1 2 1 1 1 tab268 = true := by decide +kernel
def tab269 : List Row := [
⟨⟨p81,p85,p89,p0,p0,p2⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨p1,p86,p105,p1,p0,p8⟩,[2,1],o0,(.out o14),(.via (.ref 3 o0 false)),(.via (.ref 0 o0 false)),(.out o1)⟩,
⟨⟨p31,p85,p90,p9,p1,p8⟩,[1,3],o7,(.out o20),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩,
⟨⟨p0,p81,p105,p0,p1,p9⟩,[2,1],o2,(.out o14),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.out o1)⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof269 : meets 2 1 2 1 1 2 tab269 = true := by decide +kernel
def tab270 : List Row := [
⟨⟨p81,p55,p82,0,p0,0⟩,[1],o0,(.out o8),(.via (.endpt 0 o8)),(.via (.ref 0 o5 true)),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof270 : meets 2 2 0 0 1 0 tab270 = true := by decide +kernel
def tab271 : List Row := [
⟨⟨p81,p55,p82,0,p0,p1⟩,[1],o0,(.out o8),(.via (.endpt 0 o8)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o18))⟩,
⟨⟨p81,p56,p106,0,p0,p0⟩,[1,2],o0,(.out o8),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.via (.ref 1 o2 true))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof271 : meets 2 2 0 0 1 1 tab271 = true := by decide +kernel
def tab272 : List Row := [
⟨⟨p81,p55,p82,0,p0,p2⟩,[1],o0,(.out o8),(.via (.endpt 0 o8)),(.out o0),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof272 : meets 2 2 0 0 1 2 tab272 = true := by decide +kernel
def tab273 : List Row := [
⟨⟨p81,p106,0,p0,0,0⟩,[1],o0,(.out o10),(.via (.endpt 0 o8)),(.via (.endpt 1 o14)),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof273 : meets 2 2 0 1 0 0 tab273 = true := by decide +kernel
def tab274 : List Row := [
⟨⟨p81,p106,0,p0,0,p1⟩,[1],o0,(.out o10),(.via (.endpt 0 o8)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o1))⟩,
⟨⟨p55,p107,p106,p1,0,p0⟩,[2,1],o0,(.out o14),(.via (.ref 2 o0 false)),(.via (.ref 0 o0 false)),(.via (.ref 3 o0 false))⟩,
⟨⟨p56,p81,p106,p0,0,p0⟩,[2,1],o2,(.out o8),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.via (.endpt 2 o11))⟩,
⟨⟨p55,0,p107,p1,0,p1⟩,[1,2],o11,(.out o22),(.via (.endpt 2 o11)),(.via (.endpt 1 o20)),(.via (.ref 1 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof274 : meets 2 2 0 1 0 1 tab274 = true := by decide +kernel
def tab275 : List Row := [
⟨⟨p81,p106,0,p0,0,p2⟩,[1],o0,(.out o10),(.via (.endpt 0 o8)),(.out o0),(.via (.endpt 1 o1))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof275 : meets 2 2 0 1 0 2 tab275 = true := by decide +kernel
def tab276 : List Row := [
⟨⟨p81,p106,p82,p0,p0,0⟩,[1],o0,(.out o8),(.via (.endpt 0 o8)),(.via (.ref 1 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨p55,p107,p82,p1,p0,0⟩,[1,2],o6,(.out o14),(.via (.endpt 2 o6)),(.via (.ref 0 o0 false)),(.via (.ref 3 o0 false))⟩,
⟨⟨0,p106,p81,p0,p1,0⟩,[1,3],o1,(.out o20),(.via (.endpt 3 o1)),(.via (.ref 3 o0 false)),(.via (.ref 0 o0 false))⟩,
⟨⟨p106,p107,p81,p1,p1,0⟩,[1,3],o15,(.out o16),(.via (.endpt 3 o15)),(.via (.ref 2 o0 false)),(.via (.ref 1 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof276 : meets 2 2 0 1 1 0 tab276 = true := by decide +kernel
def tab277 : List Row := [
⟨⟨p81,p106,p82,p0,p0,p1⟩,[1],o0,(.out o8),(.via (.endpt 0 o8)),(.via (.ray o4 false false (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false))),(.via (.ref 1 o1 false))⟩,
⟨⟨0,p81,p106,p1,p6,p1⟩,[1,2],o0,(.out o14),(.via (.endpt 2 o0)),(.via (.ref 0 o1 false)),(.via (.ray o0 false true (.ray o4 false false (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false)) (.ref 1 o0 false) (.ray o5 false true (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false))))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof277 : meets 2 2 0 1 1 1 tab277 = true := by decide +kernel
def tab278 : List Row := [
⟨⟨p81,p106,p82,p0,p0,p2⟩,[1],o0,(.out o8),(.via (.endpt 0 o8)),(.out o0),(.via (.ref 1 o0 false))⟩,
⟨⟨0,p106,p81,p9,p1,p8⟩,[1,3],o1,(.out o20),(.via (.endpt 3 o1)),(.out o5),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof278 : meets 2 2 0 1 1 2 tab278 = true := by decide +kernel
def tab279 : List Row := [
⟨⟨p81,p55,p85,0,p0,0⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.endpt 1 o12)),(.via (.endpt 1 o20))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof279 : meets 2 2 1 0 1 0 tab279 = true := by decide +kernel
def tab280 : List Row := [
⟨⟨p81,p55,p85,0,p0,p1⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o20))⟩,
⟨⟨p81,p56,p108,0,p0,p0⟩,[1,2],o0,(.out o8),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨p57,p85,p109,0,p1,p1⟩,[1,2,3],o9,(.out o20),(.via (.ref 3 o0 false)),(.via (.ref 4 o0 false)),(.via (.ref 1 o0 false))⟩,
⟨⟨p59,p85,p81,0,p0,p1⟩,[2,3],o9,(.out o10),(.via (.ref 2 o0 false)),(.via (.endpt 3 o9)),(.via (.endpt 2 o8))⟩,
⟨⟨p57,p86,p56,0,p1,p0⟩,[1,3],o9,(.out o16),(.via (.endpt 3 o9)),(.via (.ref 2 o0 false)),(.via (.endpt 1 o14))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof280 : meets 2 2 1 0 1 1 tab280 = true := by decide +kernel
def tab281 : List Row := [
⟨⟨p81,p55,p85,0,p0,p2⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.out o0),(.via (.endpt 1 o20))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof281 : meets 2 2 1 0 1 2 tab281 = true := by decide +kernel
def tab282 : List Row := [
⟨⟨p81,p106,p1,p0,0,0⟩,[1],o0,(.out o10),(.via (.endpt 0 o9)),(.via (.endpt 1 o14)),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof282 : meets 2 2 1 1 0 0 tab282 = true := by decide +kernel
def tab283 : List Row := [
⟨⟨p81,p106,p1,p0,0,p1⟩,[1],o0,(.out o10),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o18))⟩,
⟨⟨p55,p107,p108,p1,0,p0⟩,[2,1],o0,(.out o14),(.via (.ref 2 o0 false)),(.via (.ref 0 o0 false)),(.via (.ref 3 o0 false))⟩,
⟨⟨p56,p81,p108,p0,0,p0⟩,[2,1],o2,(.out o8),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.via (.ref 4 o0 false))⟩,
⟨⟨p55,p1,p109,p1,0,p1⟩,[2,1],o21,(.out o22),(.via (.ref 4 o0 false)),(.via (.endpt 1 o21)),(.via (.ref 1 o0 false))⟩,
⟨⟨p56,p57,p109,p0,0,p1⟩,[2,1],o23,(.out o10),(.via (.ref 3 o0 false)),(.via (.endpt 1 o23)),(.via (.ref 2 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof283 : meets 2 2 1 1 0 1 tab283 = true := by decide +kernel
def tab284 : List Row := [
⟨⟨p81,p106,p1,p0,0,p2⟩,[1],o0,(.out o10),(.via (.endpt 0 o9)),(.out o0),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof284 : meets 2 2 1 1 0 2 tab284 = true := by decide +kernel
def tab285 : List Row := [
⟨⟨p81,p106,p85,p0,p0,0⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨p55,p107,p85,p1,p0,0⟩,[1,2],o6,(.out o14),(.via (.endpt 2 o6)),(.via (.ref 0 o0 false)),(.via (.ref 3 o0 false))⟩,
⟨⟨p1,p106,p86,p0,p1,0⟩,[1,3],o7,(.out o20),(.via (.endpt 3 o7)),(.via (.ref 3 o0 false)),(.via (.ref 0 o0 false))⟩,
⟨⟨p108,p107,p86,p1,p1,0⟩,[1,2,3],o9,(.out o16),(.via (.ref 4 o0 false)),(.via (.ref 2 o0 false)),(.via (.ref 1 o0 false))⟩,
⟨⟨p109,p1,p55,p0,p0,0⟩,[2,3],o9,(.out o8),(.via (.ref 3 o0 false)),(.via (.endpt 3 o9)),(.via (.endpt 2 o9))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof285 : meets 2 2 1 1 1 0 tab285 = true := by decide +kernel
def tab286 : List Row := [
⟨⟨p81,p106,p85,p0,p0,p1⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ray o4 false false (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false))),(.via (.ref 1 o1 false))⟩,
⟨⟨p1,p86,p106,p1,p6,p1⟩,[1,2],o6,(.out o14),(.via (.endpt 2 o6)),(.via (.ref 0 o1 false)),(.via (.ray o0 false true (.ray o4 false false (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false)) (.ref 1 o0 false) (.ray o5 false true (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false))))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof286 : meets 2 2 1 1 1 1 tab286 = true := by decide +kernel
def tab287 : List Row := [
⟨⟨p81,p106,p85,p0,p0,p2⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.out o0),(.via (.ref 1 o0 false))⟩,
⟨⟨p1,p106,p86,p9,p1,p8⟩,[1,3],o7,(.out o20),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof287 : meets 2 2 1 1 1 2 tab287 = true := by decide +kernel
def tab288 : List Row := [
⟨⟨p81,p55,p89,0,p0,0⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.endpt 1 o12)),(.via (.endpt 1 o20))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof288 : meets 2 2 2 0 1 0 tab288 = true := by decide +kernel
def tab289 : List Row := [
⟨⟨p81,p55,p89,0,p0,p1⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o20))⟩,
⟨⟨p81,p56,p110,0,p0,p0⟩,[1,2],o0,(.out o8),(.via (.endpt 2 o0)),(.via (.ref 0 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨p75,p89,p111,0,p1,p1⟩,[1,2,3],o9,(.out o20),(.via (.ref 3 o0 false)),(.via (.ref 4 o0 false)),(.via (.ref 1 o0 false))⟩,
⟨⟨p77,p89,p81,0,p0,p1⟩,[2,3],o9,(.out o10),(.via (.ref 2 o0 false)),(.via (.endpt 3 o9)),(.via (.endpt 2 o8))⟩,
⟨⟨p75,p90,p56,0,p1,p0⟩,[1,3],o9,(.out o16),(.via (.endpt 3 o9)),(.via (.ref 2 o0 false)),(.via (.endpt 1 o14))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof289 : meets 2 2 2 0 1 1 tab289 = true := by decide +kernel
def tab290 : List Row := [
⟨⟨p81,p55,p89,0,p0,p2⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.out o0),(.via (.endpt 1 o20))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof290 : meets 2 2 2 0 1 2 tab290 = true := by decide +kernel
def tab291 : List Row := [
⟨⟨p81,p106,p31,p0,0,0⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.endpt 1 o14)),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof291 : meets 2 2 2 1 0 0 tab291 = true := by decide +kernel
def tab292 : List Row := [
⟨⟨p81,p106,p31,p0,0,p1⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.endpt 1 o18))⟩,
⟨⟨p55,p107,p110,p1,0,p0⟩,[2,1],o0,(.out o14),(.via (.ref 2 o0 false)),(.via (.ref 0 o0 false)),(.via (.ref 3 o0 false))⟩,
⟨⟨p56,p81,p110,p0,0,p0⟩,[2,1],o2,(.out o8),(.via (.ref 1 o0 false)),(.via (.endpt 1 o2)),(.via (.ref 4 o0 false))⟩,
⟨⟨p55,p31,p111,p1,0,p1⟩,[2,1],o21,(.out o20),(.via (.ref 4 o0 false)),(.via (.endpt 1 o21)),(.via (.ref 1 o0 false))⟩,
⟨⟨p56,p75,p111,p0,0,p1⟩,[2,1],o23,(.out o10),(.via (.ref 3 o0 false)),(.via (.endpt 1 o23)),(.via (.ref 2 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof292 : meets 2 2 2 1 0 1 tab292 = true := by decide +kernel
def tab293 : List Row := [
⟨⟨p81,p106,p31,p0,0,p2⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.out o0),(.via (.endpt 1 o18))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof293 : meets 2 2 2 1 0 2 tab293 = true := by decide +kernel
def tab294 : List Row := [
⟨⟨p81,p106,p89,p0,p0,0⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ref 1 o0 false)),(.via (.ref 2 o0 false))⟩,
⟨⟨p55,p107,p89,p1,p0,0⟩,[1,2],o6,(.out o14),(.via (.endpt 2 o6)),(.via (.ref 0 o0 false)),(.via (.ref 3 o0 false))⟩,
⟨⟨p31,p106,p90,p0,p1,0⟩,[1,3],o7,(.out o20),(.via (.endpt 3 o7)),(.via (.ref 3 o0 false)),(.via (.ref 0 o0 false))⟩,
⟨⟨p110,p107,p90,p1,p1,0⟩,[1,2,3],o9,(.out o16),(.via (.ref 4 o0 false)),(.via (.ref 2 o0 false)),(.via (.ref 1 o0 false))⟩,
⟨⟨p111,p31,p55,p0,p0,0⟩,[2,3],o9,(.out o8),(.via (.ref 3 o0 false)),(.via (.endpt 3 o9)),(.via (.endpt 2 o9))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof294 : meets 2 2 2 1 1 0 tab294 = true := by decide +kernel
def tab295 : List Row := [
⟨⟨p81,p106,p89,p0,p0,p1⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.via (.ray o4 false false (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false))),(.via (.ref 1 o1 false))⟩,
⟨⟨p31,p90,p106,p1,p6,p1⟩,[1,2],o6,(.out o14),(.via (.endpt 2 o6)),(.via (.ref 0 o1 false)),(.via (.ray o0 false true (.ray o4 false false (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false)) (.ref 1 o0 false) (.ray o5 false true (.ref 0 o4 false) (.endpt 2 o5) (.ref 1 o0 false))))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof295 : meets 2 2 2 1 1 1 tab295 = true := by decide +kernel
def tab296 : List Row := [
⟨⟨p81,p106,p89,p0,p0,p2⟩,[1],o0,(.out o8),(.via (.endpt 0 o9)),(.out o0),(.via (.ref 1 o0 false))⟩,
⟨⟨p31,p106,p90,p9,p1,p8⟩,[1,3],o7,(.out o20),(.via (.endpt 3 o7)),(.out o5),(.via (.ref 0 o0 false))⟩]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem proof296 : meets 2 2 2 1 1 2 tab296 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem group101 (b c f : J) : Covers 1 b c 0 1 f := by
  fin_cases b <;> fin_cases c <;> fin_cases f
  · exact certified tab0 proof0
  · exact certified tab1 proof1
  · exact certified tab2 proof2
  · exact certified tab24 proof24
  · exact certified tab25 proof25
  · exact certified tab26 proof26
  · exact certified tab48 proof48
  · exact certified tab49 proof49
  · exact certified tab50 proof50
  · exact certified tab72 proof72
  · exact certified tab73 proof73
  · exact certified tab74 proof74
  · exact certified tab96 proof96
  · exact certified tab97 proof97
  · exact certified tab98 proof98
  · exact certified tab120 proof120
  · exact certified tab121 proof121
  · exact certified tab122 proof122
  · exact certified tab144 proof144
  · exact certified tab145 proof145
  · exact certified tab146 proof146
  · exact certified tab168 proof168
  · exact certified tab169 proof169
  · exact certified tab170 proof170
  · exact certified tab192 proof192
  · exact certified tab193 proof193
  · exact certified tab194 proof194
set_option maxHeartbeats 1000000 in
theorem group102 (b c f : J) : Covers 1 b c 0 2 f := by
  fin_cases b <;> fin_cases c <;> fin_cases f
  · exact certified tab3 proof3
  · exact certified tab4 proof4
  · exact certified tab5 proof5
  · exact certified tab27 proof27
  · exact certified tab28 proof28
  · exact certified tab29 proof29
  · exact certified tab51 proof51
  · exact certified tab52 proof52
  · exact certified tab53 proof53
  · exact certified tab75 proof75
  · exact certified tab76 proof76
  · exact certified tab77 proof77
  · exact certified tab99 proof99
  · exact certified tab100 proof100
  · exact certified tab101 proof101
  · exact certified tab123 proof123
  · exact certified tab124 proof124
  · exact certified tab125 proof125
  · exact certified tab147 proof147
  · exact certified tab148 proof148
  · exact certified tab149 proof149
  · exact certified tab171 proof171
  · exact certified tab172 proof172
  · exact certified tab173 proof173
  · exact certified tab195 proof195
  · exact certified tab196 proof196
  · exact certified tab197 proof197
set_option maxHeartbeats 1000000 in
theorem group110 (b c f : J) : Covers 1 b c 1 0 f := by
  fin_cases b <;> fin_cases c <;> fin_cases f
  · exact certified tab6 proof6
  · exact certified tab7 proof7
  · exact certified tab8 proof8
  · exact certified tab30 proof30
  · exact certified tab31 proof31
  · exact certified tab32 proof32
  · exact certified tab54 proof54
  · exact certified tab55 proof55
  · exact certified tab56 proof56
  · exact certified tab78 proof78
  · exact certified tab79 proof79
  · exact certified tab80 proof80
  · exact certified tab102 proof102
  · exact certified tab103 proof103
  · exact certified tab104 proof104
  · exact certified tab126 proof126
  · exact certified tab127 proof127
  · exact certified tab128 proof128
  · exact certified tab150 proof150
  · exact certified tab151 proof151
  · exact certified tab152 proof152
  · exact certified tab174 proof174
  · exact certified tab175 proof175
  · exact certified tab176 proof176
  · exact certified tab198 proof198
  · exact certified tab199 proof199
  · exact certified tab200 proof200
set_option maxHeartbeats 1000000 in
theorem group111 (b c f : J) : Covers 1 b c 1 1 f := by
  fin_cases b <;> fin_cases c <;> fin_cases f
  · exact certified tab9 proof9
  · exact certified tab10 proof10
  · exact certified tab11 proof11
  · exact certified tab33 proof33
  · exact certified tab34 proof34
  · exact certified tab35 proof35
  · exact certified tab57 proof57
  · exact certified tab58 proof58
  · exact certified tab59 proof59
  · exact certified tab81 proof81
  · exact certified tab82 proof82
  · exact certified tab83 proof83
  · exact certified tab105 proof105
  · exact certified tab106 proof106
  · exact certified tab107 proof107
  · exact certified tab129 proof129
  · exact certified tab130 proof130
  · exact certified tab131 proof131
  · exact certified tab153 proof153
  · exact certified tab154 proof154
  · exact certified tab155 proof155
  · exact certified tab177 proof177
  · exact certified tab178 proof178
  · exact certified tab179 proof179
  · exact certified tab201 proof201
  · exact certified tab202 proof202
  · exact certified tab203 proof203
set_option maxHeartbeats 1000000 in
theorem group112 (b c f : J) : Covers 1 b c 1 2 f := by
  fin_cases b <;> fin_cases c <;> fin_cases f
  · exact certified tab12 proof12
  · exact certified tab13 proof13
  · exact certified tab14 proof14
  · exact certified tab36 proof36
  · exact certified tab37 proof37
  · exact certified tab38 proof38
  · exact certified tab60 proof60
  · exact certified tab61 proof61
  · exact certified tab62 proof62
  · exact certified tab84 proof84
  · exact certified tab85 proof85
  · exact certified tab86 proof86
  · exact certified tab108 proof108
  · exact certified tab109 proof109
  · exact certified tab110 proof110
  · exact certified tab132 proof132
  · exact certified tab133 proof133
  · exact certified tab134 proof134
  · exact certified tab156 proof156
  · exact certified tab157 proof157
  · exact certified tab158 proof158
  · exact certified tab180 proof180
  · exact certified tab181 proof181
  · exact certified tab182 proof182
  · exact certified tab204 proof204
  · exact certified tab205 proof205
  · exact certified tab206 proof206
set_option maxHeartbeats 1000000 in
theorem group120 (b c f : J) : Covers 1 b c 2 0 f := by
  fin_cases b <;> fin_cases c <;> fin_cases f
  · exact certified tab15 proof15
  · exact certified tab16 proof16
  · exact certified tab17 proof17
  · exact certified tab39 proof39
  · exact certified tab40 proof40
  · exact certified tab41 proof41
  · exact certified tab63 proof63
  · exact certified tab64 proof64
  · exact certified tab65 proof65
  · exact certified tab87 proof87
  · exact certified tab88 proof88
  · exact certified tab89 proof89
  · exact certified tab111 proof111
  · exact certified tab112 proof112
  · exact certified tab113 proof113
  · exact certified tab135 proof135
  · exact certified tab136 proof136
  · exact certified tab137 proof137
  · exact certified tab159 proof159
  · exact certified tab160 proof160
  · exact certified tab161 proof161
  · exact certified tab183 proof183
  · exact certified tab184 proof184
  · exact certified tab185 proof185
  · exact certified tab207 proof207
  · exact certified tab208 proof208
  · exact certified tab209 proof209
set_option maxHeartbeats 1000000 in
theorem group121 (b c f : J) : Covers 1 b c 2 1 f := by
  fin_cases b <;> fin_cases c <;> fin_cases f
  · exact certified tab18 proof18
  · exact certified tab19 proof19
  · exact certified tab20 proof20
  · exact certified tab42 proof42
  · exact certified tab43 proof43
  · exact certified tab44 proof44
  · exact certified tab66 proof66
  · exact certified tab67 proof67
  · exact certified tab68 proof68
  · exact certified tab90 proof90
  · exact certified tab91 proof91
  · exact certified tab92 proof92
  · exact certified tab114 proof114
  · exact certified tab115 proof115
  · exact certified tab116 proof116
  · exact certified tab138 proof138
  · exact certified tab139 proof139
  · exact certified tab140 proof140
  · exact certified tab162 proof162
  · exact certified tab163 proof163
  · exact certified tab164 proof164
  · exact certified tab186 proof186
  · exact certified tab187 proof187
  · exact certified tab188 proof188
  · exact certified tab210 proof210
  · exact certified tab211 proof211
  · exact certified tab212 proof212
set_option maxHeartbeats 1000000 in
theorem group122 (b c f : J) : Covers 1 b c 2 2 f := by
  fin_cases b <;> fin_cases c <;> fin_cases f
  · exact certified tab21 proof21
  · exact certified tab22 proof22
  · exact certified tab23 proof23
  · exact certified tab45 proof45
  · exact certified tab46 proof46
  · exact certified tab47 proof47
  · exact certified tab69 proof69
  · exact certified tab70 proof70
  · exact certified tab71 proof71
  · exact certified tab93 proof93
  · exact certified tab94 proof94
  · exact certified tab95 proof95
  · exact certified tab117 proof117
  · exact certified tab118 proof118
  · exact certified tab119 proof119
  · exact certified tab141 proof141
  · exact certified tab142 proof142
  · exact certified tab143 proof143
  · exact certified tab165 proof165
  · exact certified tab166 proof166
  · exact certified tab167 proof167
  · exact certified tab189 proof189
  · exact certified tab190 proof190
  · exact certified tab191 proof191
  · exact certified tab213 proof213
  · exact certified tab214 proof214
  · exact certified tab215 proof215
set_option maxHeartbeats 1000000 in
theorem group201 (b c f : J) : Covers 2 b c 0 1 f := by
  fin_cases b <;> fin_cases c <;> fin_cases f
  · exact certified tab216 proof216
  · exact certified tab217 proof217
  · exact certified tab218 proof218
  · exact certified tab225 proof225
  · exact certified tab226 proof226
  · exact certified tab227 proof227
  · exact certified tab234 proof234
  · exact certified tab235 proof235
  · exact certified tab236 proof236
  · exact certified tab243 proof243
  · exact certified tab244 proof244
  · exact certified tab245 proof245
  · exact certified tab252 proof252
  · exact certified tab253 proof253
  · exact certified tab254 proof254
  · exact certified tab261 proof261
  · exact certified tab262 proof262
  · exact certified tab263 proof263
  · exact certified tab270 proof270
  · exact certified tab271 proof271
  · exact certified tab272 proof272
  · exact certified tab279 proof279
  · exact certified tab280 proof280
  · exact certified tab281 proof281
  · exact certified tab288 proof288
  · exact certified tab289 proof289
  · exact certified tab290 proof290
set_option maxHeartbeats 1000000 in
theorem group210 (b c f : J) : Covers 2 b c 1 0 f := by
  fin_cases b <;> fin_cases c <;> fin_cases f
  · exact certified tab219 proof219
  · exact certified tab220 proof220
  · exact certified tab221 proof221
  · exact certified tab228 proof228
  · exact certified tab229 proof229
  · exact certified tab230 proof230
  · exact certified tab237 proof237
  · exact certified tab238 proof238
  · exact certified tab239 proof239
  · exact certified tab246 proof246
  · exact certified tab247 proof247
  · exact certified tab248 proof248
  · exact certified tab255 proof255
  · exact certified tab256 proof256
  · exact certified tab257 proof257
  · exact certified tab264 proof264
  · exact certified tab265 proof265
  · exact certified tab266 proof266
  · exact certified tab273 proof273
  · exact certified tab274 proof274
  · exact certified tab275 proof275
  · exact certified tab282 proof282
  · exact certified tab283 proof283
  · exact certified tab284 proof284
  · exact certified tab291 proof291
  · exact certified tab292 proof292
  · exact certified tab293 proof293
set_option maxHeartbeats 1000000 in
theorem group211 (b c f : J) : Covers 2 b c 1 1 f := by
  fin_cases b <;> fin_cases c <;> fin_cases f
  · exact certified tab222 proof222
  · exact certified tab223 proof223
  · exact certified tab224 proof224
  · exact certified tab231 proof231
  · exact certified tab232 proof232
  · exact certified tab233 proof233
  · exact certified tab240 proof240
  · exact certified tab241 proof241
  · exact certified tab242 proof242
  · exact certified tab249 proof249
  · exact certified tab250 proof250
  · exact certified tab251 proof251
  · exact certified tab258 proof258
  · exact certified tab259 proof259
  · exact certified tab260 proof260
  · exact certified tab267 proof267
  · exact certified tab268 proof268
  · exact certified tab269 proof269
  · exact certified tab276 proof276
  · exact certified tab277 proof277
  · exact certified tab278 proof278
  · exact certified tab285 proof285
  · exact certified tab286 proof286
  · exact certified tab287 proof287
  · exact certified tab294 proof294
  · exact certified tab295 proof295
  · exact certified tab296 proof296

set_option maxHeartbeats 1000000 in
theorem total (a b c d e f : J) : Covers a b c d e f := by
  fin_cases a <;> fin_cases d <;> fin_cases e
  · exact rest (by decide)
  · exact rest (by decide)
  · exact rest (by decide)
  · exact rest (by decide)
  · exact rest (by decide)
  · exact rest (by decide)
  · exact rest (by decide)
  · exact rest (by decide)
  · exact rest (by decide)
  · exact rest (by decide)
  · exact group101 b c f
  · exact group102 b c f
  · exact group110 b c f
  · exact group111 b c f
  · exact group112 b c f
  · exact group120 b c f
  · exact group121 b c f
  · exact group122 b c f
  · exact rest (by decide)
  · exact group201 b c f
  · exact rest (by decide)
  · exact group210 b c f
  · exact group211 b c f
  · exact rest (by decide)
  · exact rest (by decide)
  · exact rest (by decide)
  · exact rest (by decide)


def label (a : ℤ) : J := if a = 0 then 0 else if a = 1 then 1 else 2
def remn (a : ℤ) : ℕ := (a - 2).toNat

theorem represent (a : ℤ) (ha : 0 ≤ a) (i : ℕ) (u : r i = remn a) :
    evL r (weight i (label a)) = a := by
  unfold label
  split
  · exact (evZ r).trans (by omega)
  split
  · exact (evK r 1).trans (by omega)
  change evL r ⟨[([],2),([i],1)]⟩ = _
  simp [evL,ev,evM,u,remn]
  omega

def increasing (q : Z) : Prop :=
  0 ≤ q.a ∧ 0 ≤ q.b ∧ 0 ≤ q.c ∧ 0 ≤ q.d ∧ 0 ≤ q.e ∧ 0 ≤ q.f

theorem middleOne {m : ℕ} (base : ∀ k, k < m → Batch k)
    (q : Z) (u : increasing q) : A m (mu q 1) := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := u
  let R : Env := fun i => match i with
    | 0 => remn q.a | 1 => remn q.b | 2 => remn q.c
    | 3 => remn q.d | 4 => remn q.e | _ => remn q.f
  have H := total (label q.a) (label q.b) (label q.c) (label q.d) (label q.e) (label q.f)
    R m base
  simp only [seed,E,represent R _ ha 0 rfl,represent R _ hb 1 rfl,represent R _ hc 2 rfl,
    represent R _ hd 3 rfl,represent R _ he 4 rfl,represent R _ hf 5 rfl] at H
  exact H

-- 顶点 0 和 3 为源和汇。将箭头和拓扑序同时反向，把顶点 2 的情形归到顶点 1。
theorem afterSorted {m : ℕ} (base : ∀ k, k < m → Batch k) (q : Z)
    (u : increasing q) (i : I) : A m (mu q i) := by
  have back : increasing (q.fr (3,2,1,0) true) :=
    ⟨u.2.2.2.2.2,u.2.2.2.2.1,u.2.2.1,u.2.2.2.1,u.2.1,u.1⟩
  have top (y : Z) (hy : increasing y) : A m (mu y 0) := by
    apply near base (sk _)
    apply acFr (o := (1,2,3,0)) (by decide)
    apply sorted
    obtain ⟨a,b,c,d,e,f⟩ := hy
    simp [mu,Q.move,Q.fr,Q.at',dm (neg_nonpos.mpr a) b,
      dm (neg_nonpos.mpr a) c,dm (neg_nonpos.mpr b) c]
    omega
  fin_cases i
  · exact top q u
  · exact middleOne base q u
  · have h := middleOne base _ back
    rw [mfr (3,2,1,0) true (by decide), changeA (3,2,1,0) true (by decide)] at h
    exact h
  · have h := top _ back
    rw [mfr (3,2,1,0) true (by decide), changeA (3,2,1,0) true (by decide)] at h
    exact h

theorem after {m : ℕ} (base : ∀ k, k < m → Batch k) (x : M)
    (s : Sk x) (h : Acyclic x) (k : I) : P m (mutate x k) := by
  obtain ⟨p,a⟩ := h
  let y := rel p.symm x
  have sy : Sk y := fun i j => s _ _
  have ordY (i j : I) (hij : i < j) : 0 ≤ y i j := by
    by_contra! l
    have hji : 0 < y j i := by rw [sy j i]; omega
    have e := a (p.symm j) (p.symm i) hji
    simp only [Equiv.apply_symm_apply] at e
    exact hij.not_ge e.le
  have hy : increasing (six y) := ⟨ordY 0 1 (by decide),ordY 0 2 (by decide),
    ordY 0 3 (by decide),ordY 1 2 (by decide),ordY 1 3 (by decide),ordY 2 3 (by decide)⟩
  have z := afterSorted base (six y) hy (p k)
  unfold A at z
  rw [←mm,fromSix sy] at z
  have w := z.re p
  rw [←rm,show rel p y = x by ext; simp [y,rel]] at w
  exact w

theorem every (m : ℕ) : Batch m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro x k s h
    simpa only [inv] using after ih _ (ms s k) h k

theorem propagate {x : M} (s : Sk x) (w : List I) (m : ℕ)
    (h : Acyclic (runMutations x w)) : P m x := by
  induction w generalizing x m with
  | nil => exact near (fun k _ => every k) s h
  | cons k w ih =>
    have p : P (m+1) (mutate x k) := ih (ms s k) _ h
    simpa only [inv] using p.2 k

end Calc
end Four

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_36179.main := by
  rintro x s ⟨w,h⟩
  exact (Four.Calc.propagate s w 1 h).1
