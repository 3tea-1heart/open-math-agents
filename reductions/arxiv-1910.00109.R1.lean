import OMAStatements.S_arxiv_1910_00109

/-!
A local criterion for Sheydvasser's two bands.
The two open questions concern differences of rows with tails and integer
determinants at bounded ratios. All estimates across scales are derived below.
-/

namespace OMA.R_arxiv_1910_00109_R1
open OMA.S_arxiv_1910_00109

/-- Every positive shift occurs between two upward tails of residue one,
with a positive offset on the row just after the second tail. -/
def H1 : Prop :=
  ∀ (U : Set LinearForm) (l r : ℕ → LinearForm), isUlam U → standardForm U l r →
    ∀ d : ℤ, 0 < d → ∃ i M : ℤ, 0 ≤ i ∧
      (∀ a : ℤ, M ≤ a → (3*i+1,a) ∈ U ∧ (3*(i+d)+1,a) ∈ U) ∧
      (3*(i+d)+2,1) ∈ U

/-- Only compare rows at bounded ratios. Both the ratio bound and the
reciprocal accuracy are k. The threshold is allowed to depend on k. -/
def H2 : Prop :=
  ∀ (U : Set LinearForm) (l r : ℕ → LinearForm), isUlam U → standardForm U l r →
    (∀ p ∈ U, 0 < p.1 → p.1 % 3 ≠ 0) →
    ∀ k : ℤ, 1 ≤ k → ∃ K : ℤ, ∀ p ∈ U, ∀ q ∈ U,
      K ≤ p.1 → K ≤ q.1 → p.1 % 3 = 1 → q.1 % 3 = 2 →
      p.1 ≤ k*q.1 → q.1 ≤ k*p.1 →
      k * (p.1*q.2 - q.1*p.2) ≤ p.1 + q.1

variable {U : Set LinearForm} {l r : ℕ → LinearForm}

lemma positive (h : isUlam U) (p : LinearForm) (hp : p ∈ U) :
    p = (0,1) ∨ 0 < p.1 := by
  by_cases a : precedes (1,0) p
  · right
    simp [precedes] at a
    omega
  rcases (h.1 p a).mp hp with e|e
  · exact .inl e
  · subst p
    exact .inr (by decide)

lemma unit_mem (h : isUlam U) : (0,1) ∈ U :=
  (h.1 _ (by simp [precedes])).mpr (.inl rfl)

/-- Translating a high point of the first tail into the second gives
a representation different from the unit plus the predecessor. -/
lemma exclude (h : isUlam U) (s : standardForm U l r) (a : H1) :
    ∀ p ∈ U, 0 < p.1 → p.1 % 3 ≠ 0 := by
  rintro ⟨n,b⟩ hp hn hz
  change 0 < n at hn
  change n % 3 = 0 at hz
  obtain ⟨i,M,hi,t,_⟩ := a U l r h s (n/3) (by omega)
  have := abs_nonneg b
  have neg := neg_le_abs b
  let x := M + |b| + 1
  let y := 3*(i+n/3)+1
  have xm : M ≤ x := by unfold x; omega
  have ym : M ≤ x+b-1 := by unfold x; omega
  have hu : (y,x+b) ∈ U := (t _ (by omega)).2
  have hv : (y,x+b-1) ∈ U := (t _ ym).2
  have hy : 1 < y := by unfold y; omega
  obtain ⟨v,_,hv'⟩ := ((h.2.2 _ (by simp [precedes]; omega)).mp hu).1.2
  have e := hv' ((0,1),(y,x+b-1)) ⟨unit_mem h,hv,by simp [precedes]; omega,
    by ext <;> simp⟩
  have hw := (t x xm).1
  rcases lt_or_ge n (3*i+1) with w|w
  · have f := hv' ((n,b),(3*i+1,x)) ⟨hp,hw,by simp [precedes,w],
      by ext <;> simp [y] <;> omega⟩
    have := congrArg (fun z : LinearForm × LinearForm => z.1.1) (e.trans f.symm)
    simp at this
    omega
  · have f := hv' ((3*i+1,x),(n,b)) ⟨hw,hp,by simp [precedes]; omega,
      by ext <;> simp [y]; omega⟩
    have := congrArg (fun z : LinearForm × LinearForm => z.1.1) (e.trans f.symm)
    simp at this
    omega

lemma high (h : isUlam U) (s : standardForm U l r) (a : H1) (K : ℤ) :
    ∃ p ∈ U, K < p.1 ∧ p.1 % 3 = 2 ∧ p.2 = 1 := by
  have := abs_nonneg K
  have kle := le_abs_self K
  obtain ⟨i,_,hi,_,u⟩ := a U l r h s (|K|+1) (by omega)
  exact ⟨_,u,by simp; omega,by simp,rfl⟩

lemma ends (s : standardForm U l r) (i : ℕ) : l i ∈ U ∧ r i ∈ U := by
  rw [s.2.2]
  constructor <;> apply Set.mem_iUnion.mpr <;> refine ⟨i,?_⟩
  · exact ⟨by simp [precedes],s.1 i⟩
  · exact ⟨s.1 i,by simp [precedes]⟩

lemma ordered (s : standardForm U l r) {i j : ℕ} (ij : i < j) :
    precedes (r i + (0,1)) (l j) := by
  induction j, ij using Nat.le_induction with
  | base => exact s.2.1 i
  | succ j _ ih =>
    have f := s.1 j
    have g := s.2.1 j
    simp [precedes] at ih f g ⊢
    omega

lemma cofinal_rows (h : isUlam U) (s : standardForm U l r) (K : ℤ) :
    ∃ p ∈ U, K < p.1 := by
  by_contra! bound
  have inside (p) (u : p ∈ U) : p ∈ U ∩ closedInterval (0,0) (max K 0+1,0) := by
    have b := bound p u
    refine ⟨u,?_⟩
    rcases positive h p u with e|e
    · subst p
      simp [closedInterval,precedes] <;> omega
    · simp [closedInterval,precedes]; omega
  obtain ⟨_,_,p,hp,top⟩ := h.2.1 (0,0) (max K 0+1,0)
    (by simp [precedes]) ⟨_,inside _ (unit_mem h)⟩
  have hu := hp.1
  rw [s.2.2] at hu
  obtain ⟨i,_,u⟩ := Set.mem_iUnion.mp hu
  have v := (top (inside _ (ends s (i+1)).1)).2
  have g := s.2.1 i
  simp [precedes] at u v g
  omega

lemma of_unique (h : isUlam U) (s : standardForm U l r)
    (q : LinearForm) (hq : 1 < q.1)
    (uniq : ∃! v : LinearForm × LinearForm,
      v.1 ∈ U ∧ v.2 ∈ U ∧ precedes v.1 v.2 ∧ v.1 + v.2 = q) : q ∈ U := by
  obtain ⟨z,hz,gt⟩ := cofinal_rows h s q.1
  obtain ⟨p,⟨hp,lo,up⟩,_,_,b⟩ :=
    h.2.1 q z (.inl gt) ⟨z,hz,by simp [closedInterval,precedes]; omega⟩
  have bound (w : LinearForm) (hw : w ∈ U) (lt : precedes w p) : precedes w q := by
    by_contra bad
    have m := (b (show w ∈ U ∩ closedInterval q z from
      ⟨hw,bad,by simp [precedes] at *; omega⟩)).1
    exact m lt
  have big : precedes (1,0) p := by simp [precedes] at lo ⊢; omega
  have ng := ((h.2.2 p big).mp hp).2 q ⟨bound,uniq⟩
  have eq : p = q := by
    simp [precedes] at ng lo
    ext <;> omega
  exact eq ▸ hp

lemma holes (s : standardForm U l r) (i : ℕ) :
    ((l i).1,(l i).2-1) ∉ U ∧ ((r i).1,(r i).2+1) ∉ U := by
  constructor <;> intro u <;> rw [s.2.2] at u <;>
    obtain ⟨j,w⟩ := Set.mem_iUnion.mp u <;>
    have f := s.1 i <;> have g := s.1 j <;>
    rcases lt_trichotomy j i with e|e|e
  all_goals
    first | subst j | have b := ordered s e
    simp [closedInterval,precedes] at * <;>
    omega

/-- Either endpoint yields a sum of two positive rows, with a unit
correction at the right edge. -/
lemma split_edge (h : isUlam U) (s : standardForm U l r)
    {p : LinearForm} (edge : ∃ i, p = l i ∨ p = r i) (big : 1 < p.1) :
    ∃ v ∈ U, ∃ w ∈ U, 0 < v.1 ∧ 0 < w.1 ∧ p.1 = v.1 + w.1 ∧
      (p.2 = v.2 + w.2 ∨ p.2+1 = v.2 + w.2) := by
  obtain ⟨i,e|e⟩ := edge
  · subst p
    obtain ⟨⟨v,w⟩,⟨hv,hw,lt,eq⟩,_⟩ :=
      ((h.2.2 _ (show precedes (1,0) (l i) from .inl big)).mp (ends s i).1).1.2
    change v + w = l i at eq
    change precedes v w at lt
    have ef := congrArg Prod.fst eq
    have es := congrArg Prod.snd eq
    simp only [Prod.fst_add,Prod.snd_add] at ef es
    rcases positive h v hv with e|vpos
    · subst v
      exfalso
      apply (holes s i).1
      simp at ef es
      have eqw : ((l i).1,(l i).2-1) = w := Prod.ext ef.symm (by dsimp; omega)
      rwa [eqw]
    exact ⟨v,hv,w,hw,vpos,by simp [precedes] at lt; omega,ef.symm,.inl es.symm⟩
  · subst p
    by_contra fail
    apply (holes s i).2
    apply of_unique h s ((r i).1,(r i).2+1) big
    refine ⟨((0,1),r i),⟨unit_mem h,(ends s i).2, .inl (by change (0:ℤ) < (r i).1; omega),
      by ext <;> simp; omega⟩,?_⟩
    rintro ⟨v,w⟩ ⟨hv,hw,lt,eq⟩
    change v + w = ((r i).1,(r i).2+1) at eq
    change precedes v w at lt
    have ef := congrArg Prod.fst eq
    have es := congrArg Prod.snd eq
    simp only [Prod.fst_add,Prod.snd_add] at ef es
    rcases positive h v hv with e|vpos
    · subst v
      simp at ef es
      exact Prod.ext rfl (Prod.ext ef (by dsimp; omega))
    exact (fail ⟨v,hv,w,hw,vpos,by simp [precedes] at lt; omega,ef.symm,.inr es.symm⟩).elim

lemma facing (h : isUlam U) (s : standardForm U l r) (a : ∀ p ∈ U, 0 < p.1 → p.1 % 3 ≠ 0)
    {p : LinearForm} (hp : p ∈ U) (pp : 0 < p.1) :
    ∃ i, (p.1 % 3 = 1 ∧ (l i).1 = p.1 ∧ (l i).2 ≤ p.2) ∨
         (p.1 % 3 = 2 ∧ (r i).1 = p.1 ∧ p.2 ≤ (r i).2) := by
  have z := a p hp pp
  rw [s.2.2] at hp
  obtain ⟨i,u,v⟩ := Set.mem_iUnion.mp hp
  simp [precedes] at u v
  refine ⟨i,?_⟩
  by_cases f : p.1 % 3 = 1
  · left
    have le : (l i).1 = p.1 := by
      by_contra ne
      have bad : (p.1-1,(l i).2) ∈ U := by
        rw [s.2.2]
        exact Set.mem_iUnion.mpr ⟨i,by simp [closedInterval,precedes]; omega⟩
      by_cases sm : p.1 = 1
      · have b : (l i).1 = 0 := by
          rcases positive h _ (ends s i).1 with e|e
          · rw [e]
          · omega
        have b' : (0,2) ∈ U := by
          rw [s.2.2]
          refine Set.mem_iUnion.mpr ⟨i,?_⟩
          have hl := (positive h _ (ends s i).1).resolve_right (by omega)
          simp [closedInterval,precedes,hl]
          omega
        simpa using positive h _ b'
      · exact a _ bad (by dsimp; omega) (by dsimp; omega)
    exact ⟨f,le,by omega⟩
  · right
    have re : (r i).1 = p.1 := by
      by_contra ne
      have bad : (p.1+1,(r i).2) ∈ U := by
        rw [s.2.2]
        exact Set.mem_iUnion.mpr ⟨i,by simp [closedInterval,precedes]; omega⟩
      exact a _ bad (by dsimp; omega) (by dsimp; omega)
    exact ⟨by omega,re,by omega⟩

lemma late (h : isUlam U) (s : standardForm U l r) (K : ℤ) :
    ∃ j, ∀ i ≥ j, K < (l i).1 ∧ K < (r i).1 := by
  obtain ⟨p,hp,gt⟩ := cofinal_rows h s K
  rw [s.2.2] at hp
  obtain ⟨i,_,v⟩ := Set.mem_iUnion.mp hp
  refine ⟨i+1,fun j ij => ?_⟩
  have f := ordered s (show i < j by omega)
  have g := s.1 j
  simp [precedes] at v f g
  omega

lemma anchor (h : isUlam U) (s : standardForm U l r) (a : ∀ p ∈ U, 0 < p.1 → p.1 % 3 ≠ 0)
    (D : ℤ) (hd : 2 ≤ D) :
    ∃ p : LinearForm, (∃ i, p = l i ∨ p = r i) ∧ D ≤ p.1 ∧ p.1 ≤ 2*D := by
  classical
  have ex : ∃ n : ℕ, ∃ p ∈ U, p.1 = n ∧ D ≤ p.1 := by
    obtain ⟨p,u,b⟩ := cofinal_rows h s D
    exact ⟨p.1.toNat,p,u,by omega,by omega⟩
  obtain ⟨p,u,e,b⟩ := Nat.find_spec ex
  have mk {q : LinearForm} (eq : q.1 = p.1) (edge : ∃ i, q = l i ∨ q = r i) :
      ∃ z : LinearForm, (∃ i, z = l i ∨ z = r i) ∧ D ≤ z.1 ∧ z.1 ≤ 2*D := by
    refine ⟨q,edge,by omega,?_⟩
    obtain ⟨v,hv,w,hw,vp,wp,f,_⟩ := split_edge h s edge (by omega)
    have lo (x : LinearForm) (hx : x ∈ U) (sm : x.1 < p.1) : x.1 < D := by
      by_contra! ge
      have := Nat.find_min' ex (m:=x.1.toNat) ⟨x,hx,by omega,ge⟩
      omega
    have := lo v hv (by omega)
    have := lo w hw (by omega)
    omega
  obtain ⟨i,⟨_,f,_⟩|⟨_,f,_⟩⟩ := facing h s a u (by omega)
  · exact mk f ⟨i,.inl rfl⟩
  · exact mk f ⟨i,.inr rfl⟩

variable {H : ℝ → LinearForm → ℝ}
variable (hh : ∀ (t : ℝ) (p : LinearForm),
  H t p = if p.1 % 3 = 1 then p.2 - p.1*t else p.1*t - p.2)
include hh

lemma initial (h : isUlam U) (s : standardForm U l r) (a : ∀ p ∈ U, 0 < p.1 → p.1 % 3 ≠ 0) (R : ℤ) (t : ℝ) :
    ∃ C : ℝ, 4 ≤ C ∧ ∀ p ∈ U, 0 < p.1 → p.1 ≤ R → -C ≤ H t p := by
  obtain ⟨j,lt⟩ := late h s R
  have finite (n : ℕ) : ∃ C : ℝ, 4 ≤ C ∧ ∀ i < n, -C ≤ H t (l i) ∧ -C ≤ H t (r i) := by
    induction n with
    | zero => exact ⟨4,le_rfl,fun i hi => by omega⟩
    | succ n ih =>
      obtain ⟨B,b,w⟩ := ih
      refine ⟨B + |H t (l n)| + |H t (r n)|,?_,fun i hi => ?_⟩
      · linarith [abs_nonneg (H t (l n)),abs_nonneg (H t (r n))]
      rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with e|e
      · subst i
        constructor <;> linarith [neg_le_abs (H t (l n)),neg_le_abs (H t (r n)),
          abs_nonneg (H t (l n)),abs_nonneg (H t (r n))]
      · constructor <;> linarith [(w i e).1,(w i e).2,abs_nonneg (H t (l n)),abs_nonneg (H t (r n))]
  obtain ⟨C,c,w⟩ := finite j
  refine ⟨C,c,fun p u hp b => ?_⟩
  obtain ⟨i,⟨z,e,f⟩|⟨z,e,f⟩⟩ := facing h s a u hp
  · have ij : i < j := by by_contra! ge; have := (lt i ge).1; omega
    refine (w i ij).1.trans ?_
    simp only [hh,e,z,if_true]
    exact sub_le_sub (by exact_mod_cast f) le_rfl
  · have ij : i < j := by by_contra! ge; have := (lt i ge).2; omega
    refine (w i ij).2.trans ?_
    simp only [hh,e,z,show (2:ℤ) ≠ 1 by decide,if_false]
    exact sub_le_sub_left (by exact_mod_cast f) _

lemma outer (h : isUlam U) (s : standardForm U l r) (a : ∀ p ∈ U, 0 < p.1 → p.1 % 3 ≠ 0)
    {t C : ℝ} {R : ℤ} (bound : ∀ p ∈ U, 0 < p.1 → p.1 ≤ R → -C ≤ H t p)
    {p : LinearForm} (edge : ∃ i, p = l i ∨ p = r i) (big : 1 < p.1) (sm : p.1 ≤ R) :
    H t p ≤ 2*C+1 := by
  obtain ⟨v,hv,w,hw,vp,wp,f,g⟩ := split_edge h s edge big
  have u := bound v hv vp (by omega)
  have y := bound w hw wp (by omega)
  have pu : p ∈ U := by
    rcases edge with ⟨i,e|e⟩ <;> rw [e]
    · exact (ends s i).1
    · exact (ends s i).2
  have z := a p pu (by omega)
  have zv := a v hv vp
  have zw := a w hw wp
  have fc : (p.1:ℝ) = v.1 + (w.1:ℝ) := by exact_mod_cast f
  have gc : (p.2:ℝ) = v.2 + (w.2:ℝ) ∨ (p.2:ℝ)+1 = v.2 + (w.2:ℝ) := by exact_mod_cast g
  by_cases e : p.1 % 3 = 1
  · simp only [hh,e,show v.1%3 ≠ 1 by omega,show w.1%3 ≠ 1 by omega,if_false,if_true] at u y ⊢
    rcases gc with c|c <;> linarith only [u,y,c,congrArg (fun r : ℝ => r*t) fc]
  · simp only [hh,e,show v.1%3 = 1 by omega,show w.1%3 = 1 by omega,if_false,if_true] at u y ⊢
    rcases gc with c|c <;> linarith only [u,y,c,congrArg (fun r : ℝ => r*t) fc]

lemma drift (h : isUlam U) (s : standardForm U l r) (a : ∀ p ∈ U, 0 < p.1 → p.1 % 3 ≠ 0)
    {t u C B : ℝ} {D : ℤ} (hd : 2 ≤ D)
    (bt : ∀ p ∈ U, 0 < p.1 → p.1 ≤ 2*D → -C ≤ H t p)
    (bu : ∀ p ∈ U, 0 < p.1 → p.1 ≤ 2*D → -B ≤ H u p) :
    (D:ℝ)*|t-u| ≤ 2*C+2*B+2 := by
  obtain ⟨p,e,lo,up⟩ := anchor h s a D hd
  have big : 1 < p.1 := by omega
  have pu : p ∈ U := by
    rcases e with ⟨i,eq|eq⟩ <;> rw [eq]
    · exact (ends s i).1
    · exact (ends s i).2
  have one := bt p pu (by omega) up
  have two := bu p pu (by omega) up
  have three := outer hh h s a bt e big up
  have four := outer hh h s a bu e big up
  have pp : (0:ℝ) ≤ p.1 := by exact_mod_cast (show 0 ≤ p.1 by omega)
  apply (mul_le_mul_of_nonneg_right (show (D:ℝ) ≤ p.1 by exact_mod_cast lo) (abs_nonneg _)).trans
  rw [← abs_of_nonneg pp, ← abs_mul]
  simp only [hh] at one two three four
  split_ifs at one two three four <;> apply abs_le.mpr <;>
    constructor <;> linarith only [one,two,three,four]

lemma transfer (t u : ℝ) (p : LinearForm) (hp : 0 < p.1) :
    H t p - p.1*|t-u| ≤ H u p := by
  have pos : (0:ℝ) < p.1 := by exact_mod_cast hp
  have e : |(p.1:ℝ)*(t-u)| = p.1*|t-u| := by rw [abs_mul,abs_of_pos pos]
  simp only [hh,← e]
  split_ifs <;> linarith only [le_abs_self ((p.1:ℝ)*(t-u)),neg_le_abs ((p.1:ℝ)*(t-u))]

/-- Separation of the two families of slope constraints. The last
alternative handles finite windows missing a residue. -/
lemma separate {W : Set LinearForm} (pos : ∀ p ∈ W, 0 < p.1)
    (δ : ℝ) (hd : 0 ≤ δ)
    (pair : ∀ p ∈ W, ∀ q ∈ W, p.1 % 3 = 1 → q.1 % 3 ≠ 1 →
      (p.1:ℝ)*q.2 - (q.1:ℝ)*p.2 ≤ δ*(p.1+(q.1:ℝ)))
    (base : ((∃ p ∈ W, p.1 % 3 = 1) ∧ (∃ q ∈ W, q.1 % 3 ≠ 1)) ∨
      (∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ W, -B ≤ H 0 p)) :
    ∃ t : ℝ, ∀ p ∈ W, -δ ≤ H t p := by
  have pp (p) (hp : p ∈ W) : (0:ℝ) < p.1 := by exact_mod_cast pos p hp
  let S : Set ℝ := {x | ∃ q ∈ W, q.1 % 3 ≠ 1 ∧ x = ((q.2:ℝ)-δ)/q.1}
  have ub (p) (hp : p ∈ W) (f : p.1 % 3 = 1) :
      ((p.2:ℝ)+δ)/p.1 ∈ upperBounds S := by
    rintro _ ⟨q,hq,g,rfl⟩
    apply (div_le_div_iff₀ (pp q hq) (pp p hp)).mpr
    linarith only [pair p hp q hq f g]
  by_cases both : (∃ p ∈ W, p.1 % 3 = 1) ∧ (∃ q ∈ W, q.1 % 3 ≠ 1)
  · obtain ⟨⟨p,hp,f⟩,q,hq,g⟩ := both
    have bd : BddAbove S := ⟨_,ub p hp f⟩
    have ne : S.Nonempty := ⟨_,q,hq,g,rfl⟩
    refine ⟨sSup S,fun w hw => ?_⟩
    rw [hh]
    split_ifs with e
    · have le := csSup_le ne (ub w hw e)
      linarith only [(le_div_iff₀ (pp w hw)).mp le]
    · have le := le_csSup bd (show ((w.2:ℝ)-δ)/w.1 ∈ S from ⟨w,hw,e,rfl⟩)
      linarith only [(div_le_iff₀ (pp w hw)).mp le]
  obtain ⟨B,b,z⟩ := base.resolve_left both
  have m (p) (hp : p ∈ W) : B ≤ (p.1:ℝ)*B :=
    le_mul_of_one_le_left b (by exact_mod_cast (show 1 ≤ p.1 from pos p hp))
  by_cases ex : ∃ p ∈ W, p.1 % 3 = 1
  · refine ⟨-B,fun p hp => ?_⟩
    have f : p.1 % 3 = 1 := Classical.byContradiction fun e => both ⟨ex,p,hp,e⟩
    have v := z p hp
    simp only [hh,f,if_true,mul_zero] at v ⊢
    linarith only [v,m p hp,hd]
  · refine ⟨B,fun p hp => ?_⟩
    have f : p.1 % 3 ≠ 1 := fun e => ex ⟨p,hp,e⟩
    have v := z p hp
    simp only [hh,f,if_false,mul_zero] at v ⊢
    linarith only [v,m p hp,hd]

lemma windows (h : isUlam U) (s : standardForm U l r) (a : ∀ p ∈ U, 0 < p.1 → p.1 % 3 ≠ 0) (b : H2)
    {k : ℤ} (hk : 1 ≤ k) :
    ∃ K : ℤ, 2 ≤ K ∧ ∀ N : ℤ, K ≤ N → ∃ t : ℝ,
      ∀ p ∈ U, N ≤ p.1 → p.1 ≤ k*N → -(1/(k:ℝ)) ≤ H t p := by
  have z := a
  obtain ⟨M,c⟩ := b U l r h s z k hk
  have kr : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  refine ⟨max M 2,by omega,fun N hn => ?_⟩
  let W : Set LinearForm := {p | p ∈ U ∧ N ≤ p.1 ∧ p.1 ≤ k*N}
  obtain ⟨B,hB,w⟩ := initial hh h s a (k*N) 0
  have pos : ∀ p ∈ W, 0 < p.1 := fun p hp => by have := hp.2.1; omega
  suffices ∃ t : ℝ, ∀ p ∈ W, -(1/(k:ℝ)) ≤ H t p by
    obtain ⟨t,f⟩ := this
    exact ⟨t,fun p hp lo up => f _ ⟨hp,lo,up⟩⟩
  apply separate hh pos _ (by positivity) _ (.inr ⟨B,by linarith,fun p hp =>
    w p hp.1 (pos p hp) hp.2.2⟩)
  rintro p ⟨hp,lp,up⟩ q ⟨hq,lq,uq⟩ f g
  have nq := z q hq (by omega)
  have e := c p hp q hq (by omega) (by omega) f (by omega)
    (up.trans (mul_le_mul_of_nonneg_left lq (by omega)))
    (uq.trans (mul_le_mul_of_nonneg_left lp (by omega)))
  have er : (k:ℝ) * ((p.1:ℝ)*q.2 - (q.1:ℝ)*p.2) ≤ p.1+(q.1:ℝ) := by exact_mod_cast e
  rw [one_div,← div_eq_inv_mul]
  exact (le_div_iff₀ kr).mpr (by rwa [mul_comm])

/-- Comparison on an overlap. A bound at scale N controls the next
slope even though the earlier rows were omitted from that fit. -/
lemma overlap (h : isUlam U) (s : standardForm U l r) (a : ∀ p ∈ U, 0 < p.1 → p.1 % 3 ≠ 0)
    {N D : ℤ} (hn : 0 < N) (hd : 2 ≤ D) {t u C : ℝ} (hc : 4 ≤ C)
    (bt : ∀ p ∈ U, 0 < p.1 → p.1 ≤ 2*D → -C ≤ H t p)
    (bu : ∀ p ∈ U, N ≤ p.1 → p.1 ≤ 2*D → -1 ≤ H u p) :
    (D:ℝ)*|t-u| ≤ 4*C + 2*N*|t-u| + 2 := by
  have nr : (0:ℝ) < N := by exact_mod_cast hn
  have e : ∀ p ∈ U, 0 < p.1 → p.1 ≤ 2*D → -(C+N*|t-u|) ≤ H u p := by
    intro p hp pp hi
    rcases le_total N p.1 with lo|lo
    · linarith only [bu p hp lo hi,hc,mul_nonneg nr.le (abs_nonneg (t-u))]
    · have er : (p.1:ℝ) ≤ N := by exact_mod_cast lo
      linarith only [transfer hh t u p pp,bt p hp pp hi,
        mul_le_mul_of_nonneg_right er (abs_nonneg (t-u))]
  linarith only [drift hh h s a hd bt e]

/-- A linear reserve compensates for all future changes of slope. -/
lemma double_fit (h : isUlam U) (s : standardForm U l r) (a : ∀ p ∈ U, 0 < p.1 → p.1 % 3 ≠ 0)
    {N : ℤ} (hn : 2 ≤ N) {t u C : ℝ} (hc : 4 ≤ C)
    (reserve : ∀ p ∈ U, 0 < p.1 → p.1 < N →
      C*p.1 ≤ 2*N*(H t p + C))
    (bt : ∀ p ∈ U, N ≤ p.1 → p.1 ≤ 128*N → -1 ≤ H t p)
    (bu : ∀ p ∈ U, 2*N ≤ p.1 → p.1 ≤ 128*(2*N) → -1 ≤ H u p) :
    ∀ p ∈ U, 0 < p.1 → p.1 < 2*N →
      C*p.1 ≤ 2*((2*N:ℤ):ℝ)*(H u p + C) := by
  have nr : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have cp : 0 ≤ C := by linarith
  have tb : ∀ p ∈ U, 0 < p.1 → p.1 ≤ 2*(64*N) → -C ≤ H t p := by
    intro p hp pp up
    rcases lt_or_ge p.1 N with lo|lo
    · have pr : (0:ℝ) ≤ p.1 := by exact_mod_cast pp.le
      have e := (mul_nonneg cp pr).trans (reserve p hp pp lo)
      have := nonneg_of_mul_nonneg_right e (by positivity : (0:ℝ) < 2*N)
      linarith
    · linarith only [hc,bt p hp lo (by omega)]
  have e := overlap hh h s a (show 0 < 2*N by omega) (show 2 ≤ 64*N by omega)
    hc tb (fun p hp lo up => bu p hp lo (by omega))
  push_cast at e
  have small : (N:ℝ)*|t-u| ≤ C/8 := by linarith only [e,hc]
  intro p hp pp up
  have pr : (0:ℝ) < p.1 := by exact_mod_cast pp
  have err := mul_le_mul_of_nonneg_right small pr.le
  have move := mul_le_mul_of_nonneg_left (transfer hh t u p pp) nr.le
  push_cast
  rcases lt_or_ge p.1 N with lo|lo
  · linarith only [reserve p hp pp lo,err,move,mul_nonneg cp pr.le]
  · have top : (p.1:ℝ) < 2*N := by exact_mod_cast up
    have big := mul_le_mul_of_nonneg_left (bt p hp lo (by omega)) nr.le
    linarith only [big,err,move,mul_le_mul_of_nonneg_left hc nr.le,
      mul_le_mul_of_nonneg_left top.le cp]

lemma finite_fit (h : isUlam U) (s : standardForm U l r) (a : ∀ p ∈ U, 0 < p.1 → p.1 % 3 ≠ 0) (b : H2) :
    ∃ C : ℝ, 4 ≤ C ∧ ∀ R : ℤ, ∃ t : ℝ,
      ∀ p ∈ U, 0 < p.1 → p.1 ≤ R → -C ≤ H t p := by
  obtain ⟨K,hk,f⟩ := windows hh h s a b (show (1:ℤ) ≤ 128 by decide)
  have win (N : ℤ) (hn : K ≤ N) : ∃ t, ∀ p ∈ U,
      N ≤ p.1 → p.1 ≤ 128*N → -1 ≤ H t p := by
    obtain ⟨t,w⟩ := f N hn
    refine ⟨t,fun p hp lo hi => ?_⟩
    have := w p hp lo hi
    norm_num at this
    linarith
  obtain ⟨t₀,w₀⟩ := win K le_rfl
  obtain ⟨B,big,old⟩ := initial hh h s a K t₀
  let C := 2*B
  have hc : 4 ≤ C := by unfold C; linarith
  have grow (j : ℕ) : ∃ (N : ℤ) (t : ℝ), K ≤ N ∧ (j:ℤ) ≤ N ∧
      (∀ p ∈ U, 0 < p.1 → p.1 < N → C*p.1 ≤ 2*N*(H t p + C)) ∧
      (∀ p ∈ U, N ≤ p.1 → p.1 ≤ 128*N → -1 ≤ H t p) := by
    induction j with
    | zero =>
      refine ⟨K,t₀,le_rfl,by omega,?_,w₀⟩
      intro p hp pp up
      have er : (p.1:ℝ) ≤ K := by exact_mod_cast up.le
      have pos : (0:ℝ) ≤ K := by exact_mod_cast (show 0 ≤ K by omega)
      have g := mul_le_mul_of_nonneg_left (old p hp pp up.le) pos
      unfold C
      linarith only [g,mul_le_mul_of_nonneg_left er (show 0 ≤ B by linarith)]
    | succ j ih =>
      obtain ⟨N,t,hn,jn,res,bt⟩ := ih
      obtain ⟨u,bu⟩ := win (2*N) (by omega)
      exact ⟨2*N,u,by omega,by omega,double_fit hh h s a (by omega) hc res bt bu,bu⟩
  refine ⟨C,hc,fun R => ?_⟩
  obtain ⟨N,t,hn,jn,res,_⟩ := grow (R.toNat+1)
  refine ⟨t,fun p hp pp up => ?_⟩
  have cp : 0 ≤ C := by linarith
  have pr : (0:ℝ) ≤ p.1 := by exact_mod_cast pp.le
  have nr : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have e := (mul_nonneg cp pr).trans (res p hp pp (by omega))
  have := nonneg_of_mul_nonneg_right e (by positivity : (0:ℝ) < 2*N)
  linarith

lemma global_fit (h : isUlam U) (s : standardForm U l r) (a : ∀ p ∈ U, 0 < p.1 → p.1 % 3 ≠ 0) (b : H2) :
    ∃ t C : ℝ, 4 ≤ C ∧ ∀ p ∈ U, 0 < p.1 → -C ≤ H t p := by
  obtain ⟨C,hc,f⟩ := finite_fit hh h s a b
  let W : Set LinearForm := {p | p ∈ U ∧ 0 < p.1}
  have pos : ∀ p ∈ W, 0 < p.1 := fun _ hp => hp.2
  have both : (∃ p ∈ W, p.1 % 3 = 1) ∧ (∃ q ∈ W, q.1 % 3 ≠ 1) := by
    refine ⟨⟨(1,0),⟨(h.1 _ (by simp [precedes])).mpr (.inr rfl),by decide⟩,rfl⟩,?_⟩
    obtain ⟨p,e,lo,_⟩ := anchor h s a 2 le_rfl
    obtain ⟨v,hv,w,hw,vp,wp,f,_⟩ := split_edge h s e (by omega)
    by_contra! no
    have ve := no v ⟨hv,vp⟩
    have we := no w ⟨hw,wp⟩
    have pu : p ∈ U := by
      rcases e with ⟨i,eq|eq⟩ <;> rw [eq]
      · exact (ends s i).1
      · exact (ends s i).2
    have := no p ⟨pu,by omega⟩
    omega
  suffices ∃ t, ∀ p ∈ W, -C ≤ H t p by
    obtain ⟨t,e⟩ := this
    exact ⟨t,C,hc,fun p hp pp => e p ⟨hp,pp⟩⟩
  apply separate hh pos _ (by linarith) _ (.inl both)
  rintro p ⟨hp,pp⟩ q ⟨hq,qp⟩ g j
  obtain ⟨t,w⟩ := f (max p.1 q.1)
  have x := w p hp pp (le_max_left _ _)
  have y := w q hq qp (le_max_right _ _)
  simp only [hh,g,j,if_true,if_false] at x y
  have pr : (0:ℝ) ≤ p.1 := by exact_mod_cast pp.le
  have qr : (0:ℝ) ≤ q.1 := by exact_mod_cast qp.le
  linarith only [mul_le_mul_of_nonneg_left x qr,mul_le_mul_of_nonneg_left y pr]

/-- Compare the global fit with a long but fixed-ratio window starting
at the row of interest. The error at that row tends to zero. -/
lemma sharpen (h : isUlam U) (s : standardForm U l r) (a : ∀ p ∈ U, 0 < p.1 → p.1 % 3 ≠ 0) (b : H2)
    {t C : ℝ} (hc : 4 ≤ C) (bound : ∀ p ∈ U, 0 < p.1 → -C ≤ H t p)
    (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℤ, ∀ p ∈ U, K ≤ p.1 → -ε < H t p := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((8*C+6)/ε)
  let m : ℤ := (n:ℤ)+3
  have hm : 3 ≤ m := by unfold m; omega
  have mreal : (3:ℝ) ≤ m := by exact_mod_cast hm
  have me : 8*C+6 < ((m:ℝ)-2)*ε := by
    have g := (div_lt_iff₀ he).mp hn
    unfold m
    push_cast
    linarith
  obtain ⟨K,hk,f⟩ := windows hh h s a b (show 1 ≤ 2*m by omega)
  refine ⟨K,fun p hp lo => ?_⟩
  have pp : 2 ≤ p.1 := by omega
  obtain ⟨u,w⟩ := f p.1 lo
  have d : 2 ≤ m*p.1 := by nlinarith
  have small : 1/((2*m:ℤ):ℝ) < ε/2 := by
    push_cast
    apply (div_lt_iff₀ (by linarith : (0:ℝ) < 2*m)).mpr
    linarith
  have one : 1/((2*m:ℤ):ℝ) ≤ 1 := by
    push_cast
    apply (div_le_iff₀ (by linarith : (0:ℝ) < 2*m)).mpr
    linarith
  have bu : ∀ q ∈ U, p.1 ≤ q.1 → q.1 ≤ 2*(m*p.1) → -1 ≤ H u q := by
    intro q hq ql qu
    rw [← mul_assoc] at qu
    exact (neg_le_neg one).trans (w q hq ql qu)
  have e := overlap hh h s a (by omega : 0 < p.1) d hc
    (fun q hq qp _ => bound q hq qp) bu
  push_cast at e
  have err : (p.1:ℝ)*|t-u| < ε/2 := by
    apply lt_of_mul_lt_mul_left _ (by linarith : (0:ℝ) ≤ m-2)
    linarith only [e,me]
  have low := w p hp le_rfl (by rw [mul_assoc]; nlinarith)
  have mv := transfer hh u t p (by omega)
  rw [abs_sub_comm u t] at mv
  linarith only [low,mv,small,err]

lemma band {p : LinearForm} {t C ε : ℝ} (he : 0 < ε)
    (nz : p.1 % 3 ≠ 0) (lo : -ε < H t p) (hi : H t p ≤ 2*C+1) :
    inBands (3*t) (t+(2*C+1)) (2*t-(2*C+1)) ε p := by
  unfold inBands
  dsimp only
  by_cases e : p.1 % 3 = 1
  · left
    have f : (p.1:ℝ) = 3*((p.1/3:ℤ):ℝ)+1 := by
      exact_mod_cast (show p.1 = 3*(p.1/3)+1 by omega)
    simp only [hh,e,if_true,f] at lo hi
    exact ⟨e,by linarith,by linarith⟩
  · right
    have f : (p.1:ℝ) = 3*((p.1/3:ℤ):ℝ)+2 := by
      exact_mod_cast (show p.1 = 3*(p.1/3)+2 by omega)
    simp only [hh,e,if_false,f] at lo hi
    exact ⟨by omega,by linarith,by linarith⟩

omit hh in
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1910_00109.main := by
  intro tails b U l r h s
  have a := exclude h s tails
  let F (t : ℝ) (p : LinearForm) : ℝ :=
    if p.1 % 3 = 1 then p.2 - p.1*t else p.1*t - p.2
  have form : ∀ t p, F t p = if p.1 % 3 = 1 then p.2 - p.1*t else p.1*t - p.2 :=
    fun _ _ => rfl
  obtain ⟨t,C,hc,bd⟩ := global_fit form h s a b
  have sharp := sharpen form h s a b hc bd
  have pos : 0 < t := by
    obtain ⟨K,w⟩ := sharp 1 one_pos
    obtain ⟨q,hq,gt,z,u⟩ := high h s tails (max K 0)
    have g := w q hq (by omega)
    simp only [form,z,show (2:ℤ) ≠ 1 by decide,if_false,u,Int.cast_one] at g
    have qp : (0:ℝ) < q.1 := by exact_mod_cast (show 0 < q.1 by omega)
    exact pos_of_mul_pos_right (by linarith : 0 < (q.1:ℝ)*t) qp.le
  refine ⟨3*t,t+(2*C+1),2*t-(2*C+1),by positivity,?_⟩
  intro ε he
  obtain ⟨K,w⟩ := sharp ε he
  obtain ⟨N,lt⟩ := late h s (max K 1)
  refine ⟨N,fun i hi => ?_⟩
  have give (p : LinearForm) (hp : p ∈ U) (edge : p = l i ∨ p = r i)
      (big : max K 1 < p.1) :
      inBands (3*t) (t+(2*C+1)) (2*t-(2*C+1)) ε p :=
    band form he (a _ hp (by omega)) (w p hp (by omega))
      (outer form h s a (R:=p.1) (fun q hq qp _ => bd q hq qp) ⟨i,edge⟩ (by omega) le_rfl)
  exact ⟨give _ (ends s i).1 (.inl rfl) (lt i hi).1,
    give _ (ends s i).2 (.inr rfl) (lt i hi).2⟩

end OMA.R_arxiv_1910_00109_R1
