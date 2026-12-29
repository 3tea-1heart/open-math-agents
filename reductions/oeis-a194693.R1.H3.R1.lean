import OMAReductions.R_oeis_a194693_R1

-- Reduction oeis-a194693.R1.H3.R1 of step oeis-a194693.R1.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a194693_R1_H3_R1

/-!
## Four edges at the highest row and six returning diagonals

Write k = n+1, d = 2^n, C = 2^(2^k+3) and j = C+d. The desired stage
is 2j+2. At stage 2j put the origin of local coordinates at
(L,B) = (C-2d,2C+d). The top right corner is then (3d,d) locally.

Two facts hold without hypotheses on the lower part of the figure.

* At odd stage 2j+1 the highest row is governed by a binary recurrence.
  An endpoint is present exactly when one of its two parents is present
  and the other is absent two stages earlier. A jump of 2^m iterations
  takes the exclusive disjunction of two translates at distance 2^m.
  This accounts for exactly four new positive edges at height 2j+2.
* Unblocked sources at a fixed stage have a common checkerboard colour
  and alternate axial and diagonal incoming edges. Opposite diagonals
  cannot be proposed simultaneously by sources of that colour.

The three remaining questions concern only the snapshot at stage 2j.

* H1 asks for the point (1,-1) and the staircase (i,i), 1 ≤ i ≤ d,
  each with its indicated unique diagonal neighbor to the right.
* H2 confines degree-one diagonal endpoints below the highest row in
  the nonnegative half of the wedge to these positions.
* H3 asks for six specified lattice sites near the foot to be vacant.

Consecutive steps of the staircase send two edges to the same point,
which therefore cannot propagate. At the foot the only surviving lower
sources are (0,-1), (0,1) and (1,-2). Their six outgoing diagonals
avoid old crossings and one another. The final count uses both crossing
tests in the original definition of addedEdges. The three geometric
hypotheses remain open.
-/

open OMA.S_oeis_a194693 Finset
lemma disj_ne {a b : Prop} (p : ¬(a ↔ b)) : a ∨ b := by tauto

lemma cancel_mid (a b c : Prop) :
    (¬(¬(a ↔ b) ↔ ¬(b ↔ c))) ↔ ¬(a ↔ c) := by tauto

/-- Existence and orientation of the staircase and its foot. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n →
  let m : ℕ := 2^(n+1)+3
  let d : ℤ := 2^n
  let L : ℤ := 2^m-2*d
  let B : ℤ := 2*2^m+d
  let S := structureAt (2*(2^m+2^n))
  neighbors S (L+1,B-1) = {(L+2,B)} ∧
    ∀ i : ℤ, 1 ≤ i → i ≤ d → neighbors S (L+i,B+i) = {(L+i+1,B+i-1)}

/-- Lower degree-one diagonal endpoints in the right half of the wedge. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n →
  let m : ℕ := 2^(n+1)+3
  let d : ℤ := 2^n
  let L : ℤ := 2^m-2*d
  let B : ℤ := 2*2^m+d
  let S := structureAt (2*(2^m+2^n))
  ∀ v u : Point, 0 ≤ v.1 → 2*v.1 ≤ v.2 → v.2 < B+d → neighbors S v={u} →
    ((v.1=u.1+1 ∨ v.1=u.1-1) ∧ (v.2=u.2+1 ∨ v.2=u.2-1)) →
    v=(L+1,B-1) ∨ ∃ i : ℤ, 1 ≤ i ∧ i ≤ d ∧ v=(L+i,B+i)

/-- Six vacant sites near the foot. -/
def H3 : Prop := ∀ n : ℕ, 2 ≤ n →
  let m : ℕ := 2^(n+1)+3
  let d : ℤ := 2^n
  let L : ℤ := 2^m-2*d
  let B : ℤ := 2*2^m+d
  let S := structureAt (2*(2^m+2^n))
  ∀ v : Point, (v=(L,B-1) ∨ v=(L,B+1) ∨ v=(L+1,B-2) ∨ v=(L-1,B-1) ∨
    v=(L-1,B+1) ∨ v=(L+1,B-3)) → neighbors S v=∅

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a194693_R1.H3 := by
  let below (S : Finset Edge) (h : ℤ) : Prop :=
    ∀ e ∈ S, e.1.2 ≤ h ∧ e.2.2 ≤ h

  let launch (S : Finset Edge) (h x y : ℤ) : Prop :=
    2*|x| ≤ h ∧ ∃ u : Point, neighbors S (x,h) = {u} ∧
      (y-x,1) ∈ branchDirs (x-u.1,h-u.2)

  let rise (h x y : ℤ) : Edge := mkEdge (x,h) (y,h+1)

  /- Express a proposed edge using the source, its unique neighbor and a direction. -/
  have raw_spec (S : Finset Edge) (e : Edge) :
      e ∈ rawCandidates S ↔ ∃ v ∈ vertices S, ∃ u : Point,
        neighbors S v = {u} ∧ v ≠ (0,0) ∧ 2*|v.1| ≤ v.2 ∧
        ∃ d ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+d.1,v.2+d.2) = e := by
    unfold rawCandidates
    rw [mem_biUnion]
    apply exists_congr
    intro v
    apply and_congr_right
    intro _
    dsimp only
    split
    · rename_i test
      obtain ⟨u,hu⟩ := card_eq_one.mp test.1
      rw [hu,mem_biUnion]
      simp only [mem_singleton,exists_eq_left,mem_image,List.mem_toFinset,
        singleton_inj,test.2.2,true_and]
      constructor
      · exact fun h => ⟨u,rfl,test.2.1,h⟩
      · rintro ⟨w,rfl,_,h⟩
        exact h
    · rename_i test
      simp only [notMem_empty,false_iff]
      rintro ⟨u,hu,hv,hx,_⟩
      exact test ⟨card_eq_one.mpr ⟨u,hu⟩,hv,hx⟩

  have near_iff (S : Finset Edge) (u v : Point) :
      u ∈ neighbors S v ↔ (v,u) ∈ S ∨ (u,v) ∈ S := by
    simp only [neighbors,mem_image,mem_filter]
    constructor
    · rintro ⟨⟨a,b⟩,⟨h,hv⟩,eq⟩
      dsimp only at hv eq
      by_cases ha : a=v
      · rw [if_pos ha] at eq
        exact Or.inl (ha ▸ eq ▸ h)
      · rw [if_neg ha] at eq
        have hb := hv.resolve_left ha
        exact Or.inr (eq ▸ hb ▸ h)
    · rintro (h|h)
      · exact ⟨(v,u),⟨h,Or.inl rfl⟩,if_pos rfl⟩
      · refine ⟨(u,v),⟨h,Or.inr rfl⟩,?_⟩
        simp only
        split <;> simp_all

  have source_vertex {S : Finset Edge} {v u : Point} (e : neighbors S v = {u}) :
      v ∈ vertices S := by
    rcases (near_iff S u v).mp (by rw [e]; simp) with d|d
    · exact mem_biUnion.mpr ⟨(v,u),d,by simp⟩
    · exact mem_biUnion.mpr ⟨(u,v),d,by simp⟩

  have roof {S : Finset Edge} {h : ℤ} (b : below S h) (v : Point) (hv : v ∈ vertices S) :
      v.2 ≤ h := by
    obtain ⟨e,he,m⟩ := mem_biUnion.mp hv
    rcases mem_insert.mp m with rfl|m
    · exact (b _ he).1
    · rw [mem_singleton.mp m]; exact (b _ he).2

  have rise_ends (h x y : ℤ) : rise h x y = ((x,h),(y,h+1)) ∨
      rise h x y = ((y,h+1),(x,h)) := by
    unfold rise mkEdge
    split <;> simp

  have rise_inj {h x y z w : ℤ} (e : rise h x y = rise h z w) :
      x=z ∧ y=w := by
    rcases rise_ends h x y with a|a <;> rcases rise_ends h z w with b|b <;>
      rw [a,b] at e <;> simp only [Prod.mk.injEq] at e <;> omega

  let small (S : Finset Edge) : Prop :=
    ∀ e ∈ S, |e.1.1-e.2.1| ≤ 1 ∧ |e.1.2-e.2.2| ≤ 1

  have tiny {S : Finset Edge} (s : small S) {v u : Point} (e : neighbors S v = {u})
      {d : Point} (hd : d ∈ branchDirs (v.1-u.1,v.2-u.2)) :
      |d.1| ≤ 1 ∧ |d.2| ≤ 1 := by
    have h : |v.1-u.1| ≤ 1 ∧ |v.2-u.2| ≤ 1 := by
      rcases (near_iff S u v).mp (by rw [e]; simp) with m|m
      · exact s _ m
      · simpa only [abs_sub_comm u.1,abs_sub_comm u.2] using s _ m
    unfold branchDirs at hd
    split_ifs at hd <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hd <;>
      rcases hd with rfl|rfl <;> simp [h.1,h.2]

  let high (h : ℤ) (e : Edge) := h < e.1.2 ∨ h < e.2.2

  /- Only the current highest row can contribute above the height bound. -/
  have high_raw {S : Finset Edge} {h : ℤ} (s : small S) (b : below S h) {e : Edge}
      (r : e ∈ rawCandidates S) (t : high h e) :
      ∃ x y, launch S h x y ∧ rise h x y=e := by
    obtain ⟨⟨x,z⟩,hv,u,hu,_,hw,⟨dx,dy⟩,md,rfl⟩ := (raw_spec S e).mp r
    have top : z ≤ h := roof b _ hv
    have d : dy ≤ 1 := (le_abs_self dy).trans (tiny s hu md).2
    have q : z=h ∧ dy=1 := by
      unfold high mkEdge at t
      split at t <;> simp only at t <;> omega
    obtain ⟨rfl,rfl⟩ := q
    refine ⟨x,x+dx,⟨hw,u,hu,?_⟩,rfl⟩
    simpa using md

  have above {h x y : ℤ} : high h (rise h x y) := by
    rcases rise_ends h x y with a|a <;> rw [a] <;> simp [high]

  have old {S : Finset Edge} {h : ℤ} (b : below S h) {e : Edge}
      (t : high h e) : e ∉ S := by
    intro m
    exact t.elim (not_lt_of_ge (b _ m).1) (not_lt_of_ge (b _ m).2)

  have bounds_step {S : Finset Edge} {h : ℤ} (s : small S) (b : below S h) :
      small (step S) ∧ below (step S) (h+1) := by
    have subset : ∀ e ∈ step S, e ∈ S ∨ e ∈ rawCandidates S := by
      intro e m
      exact (mem_union.mp m).imp_right fun a => (mem_filter.mp (mem_filter.mp a).1).1
    constructor
    · intro e m
      rcases subset _ m with p|p
      · exact s _ p
      obtain ⟨v,_,u,hu,_,_,d,hd,rfl⟩ := (raw_spec S e).mp p
      have hd' := tiny s hu hd
      unfold mkEdge
      split <;> simp [hd'.1,hd'.2]
    · intro e m
      by_cases t : high h e
      · obtain ⟨x,y,_,rfl⟩ := high_raw s b ((subset _ m).resolve_left (old b t)) t
        rcases rise_ends h x y with a|a <;> rw [a] <;> simp
      · unfold high at t
        omega

  /- Each side length is at most one and no edge reaches above the stage number. -/
  have bounds (i : ℕ) : small (structureAt (i+1)) ∧ below (structureAt (i+1)) (i+1 : ℤ) := by
    induction i with
    | zero =>
      constructor <;> intro e he <;>
        have me : e=mkEdge (0,0) (0,1) := mem_singleton.mp he <;>
        rw [me] <;> norm_num [mkEdge,ptLe]
    | succ i ih =>
      rw [structureAt,Nat.cast_succ]
      exact bounds_step ih.1 ih.2

  have launch_raw {S : Finset Edge} {h x y : ℤ} (hp : 0<h) (l : launch S h x y) :
      rise h x y ∈ rawCandidates S := by
    obtain ⟨w,u,n,d⟩ := l
    refine (raw_spec _ _).mpr ⟨(x,h),source_vertex n,u,n,?_,w,(y-x,1),d,?_⟩
    · simp [hp.ne']
    · simp [rise]

  have free_rise {S : Finset Edge} {h : ℤ} (s : small S) (b : below S h) (hp : 0<h)
      (x y : ℤ) : rise h x y ∈ freeCandidates S ↔ launch S h x y := by
    constructor
    · intro m
      obtain ⟨z,w,l,e⟩ := high_raw s b (mem_filter.mp m).1 above
      obtain ⟨rfl,rfl⟩ := rise_inj e
      exact l
    · intro l
      refine mem_filter.mpr ⟨launch_raw hp l,old b above,?_⟩
      rintro ⟨_,m⟩
      refine old b ?_ m
      unfold oppDiag
      rcases rise_ends h x y with a|a <;> rw [a] <;>
        unfold mkEdge <;> split <;> simp [high]

  have cross {h x y : ℤ} (n : x ≠ y) : oppDiag (rise h x y) = rise h y x := by
    rcases lt_or_gt_of_ne n with l|l
    · simp [rise,oppDiag,mkEdge,ptLe,l,not_lt_of_ge l.le,n.symm]
    · simp [rise,oppDiag,mkEdge,ptLe,l,not_lt_of_ge l.le,n]

  have diag {h x y : ℤ} : isDiag (rise h x y) = true ↔ x ≠ y := by
    rcases rise_ends h x y with a|a <;> rw [a] <;> simp [isDiag,ne_comm]

  /- At the upper boundary only a simultaneous opposite proposal could block a rise. -/
  have added_rise {S : Finset Edge} {h : ℤ} (s : small S) (b : below S h) (hp : 0<h)
      (x y : ℤ) : rise h x y ∈ addedEdges S ↔
        launch S h x y ∧ (x ≠ y → ¬ launch S h y x) := by
    rw [addedEdges,mem_filter,diag,free_rise s b hp]
    apply and_congr_right
    intro _
    by_cases q : x=y
    · simp [q]
    · simp [q,cross q,free_rise s b hp]

  have high_iff {S : Finset Edge} {h : ℤ} (s : small S) (b : below S h) (hp : 0<h)
      (e : Edge) : e ∈ addedEdges S ∧ high h e ↔
        ∃ x y, (launch S h x y ∧ (x ≠ y → ¬ launch S h y x)) ∧ rise h x y=e := by
    constructor
    · rintro ⟨m,t⟩
      obtain ⟨x,y,_,rfl⟩ := high_raw s b (mem_filter.mp (mem_filter.mp m).1).1 t
      exact ⟨x,y,(added_rise s b hp x y).mp m,rfl⟩
    · rintro ⟨x,y,p,rfl⟩
      exact ⟨(added_rise s b hp x y).mpr p,above⟩

  have near_upper {S : Finset Edge} {h : ℤ} (s : small S) (b : below S h) (hp : 0<h)
      (y : ℤ) (u : Point) : u ∈ neighbors (step S) (y,h+1) ↔
        ∃ x, (launch S h x y ∧ (x ≠ y → ¬ launch S h y x)) ∧ u=(x,h) := by
    rw [near_iff]
    constructor
    · have strip : ∀ e ∈ step S, high h e →
          ∃ x z, (launch S h x z ∧ (x ≠ z → ¬ launch S h z x)) ∧ rise h x z=e :=
        fun e m t => (high_iff s b hp e).mp ⟨(mem_union.mp m).resolve_left (old b t),t⟩
      rintro (m|m)
      · obtain ⟨x,z,l,e⟩ := strip _ m (Or.inl (by simp))
        rcases rise_ends h x z with a|a <;> rw [a] at e <;> simp at e
        exact ⟨x,e.1 ▸ l,e.2.symm⟩
      · obtain ⟨x,z,l,e⟩ := strip _ m (Or.inr (by simp))
        rcases rise_ends h x z with a|a <;> rw [a] at e <;> simp at e
        exact ⟨x,e.2 ▸ l,e.1.symm⟩
    · rintro ⟨x,l,rfl⟩
      have m : rise h x y ∈ step S := mem_union_right _ ((added_rise s b hp x y).mpr l)
      rcases rise_ends h x y with a|a
      · exact Or.inr (a ▸ m)
      · exact Or.inl (a ▸ m)

  let pulse : ℕ → ℤ → Prop := Nat.rec (motive:=fun _ => ℤ → Prop)
    (fun x => x=0) (fun _ p x => ¬ (p (x-1) ↔ p (x+1)))
  have pulse_start (x : ℤ) : pulse 0 x ↔ x=0 := Iff.rfl
  have pulse_succ (j : ℕ) (x : ℤ) :
      pulse (j+1) x ↔ ¬(pulse j (x-1) ↔ pulse j (x+1)) := Iff.rfl

  /- A signal travels at speed at most one in a fixed parity class. -/
  have pulse_bound (j : ℕ) (x : ℤ) (p : pulse j x) :
      -(j:ℤ) ≤ x ∧ x ≤ j ∧ ∃ w : ℤ, x=j+2*w := by
    induction j generalizing x with
    | zero =>
      rw [pulse_start] at p
      exact ⟨by omega,by omega,0,by omega⟩
    | succ j ih =>
      rw [pulse_succ] at p
      have q : pulse j (x-1) ∨ pulse j (x+1) := disj_ne p
      rcases q with q|q
      · obtain ⟨a,b,w,e⟩ := ih _ q
        exact ⟨by omega,by omega,w,by omega⟩
      · obtain ⟨a,b,w,e⟩ := ih _ q
        exact ⟨by omega,by omega,w-1,by omega⟩

  have apart {j : ℕ} {x y : ℤ} (p : pulse j x) (d : y=x+1 ∨ y=x-1) :
      ¬pulse j y := by
    intro q
    obtain ⟨_,_,u,a⟩ := pulse_bound _ _ p
    obtain ⟨_,_,v,b⟩ := pulse_bound _ _ q
    omega

  /- At a power of two the two middle translates cancel. -/
  have pulse_jump (m j : ℕ) (x : ℤ) :
      pulse (j+2^m) x ↔ ¬(pulse j (x-2^m) ↔ pulse j (x+2^m)) := by
    induction m generalizing j x with
    | zero => simp [pulse_succ]
    | succ m ih =>
      rw [show j+2^(m+1)=j+2^m+2^m by ring,ih,ih,ih,
        show x-2^m-2^m=x-2^(m+1) by ring, sub_add_cancel,add_sub_cancel_right,
        show x+2^m+2^m=x+2^(m+1) by ring]
      exact cancel_mid _ _ _

  have pulse_pow (m : ℕ) (x : ℤ) : pulse (2^m) x ↔ x=2^m ∨ x= -2^m := by
    have a : (0 : ℤ)<2^m := by positivity
    have q := pulse_jump m 0 x
    rw [zero_add,pulse_start,pulse_start] at q
    rw [q]
    omega

  /- Two distinct powers of two give four distinct signals. -/
  have pulse_two (m n : ℕ) (lt : n < m) (x : ℤ) :
      pulse (2^m+2^n) x ↔ x=2^m+2^n ∨ x=2^m-2^n ∨ x= -2^m+2^n ∨ x= -2^m-2^n := by
    have a : (0 : ℤ)<2^n := by positivity
    have b : (2:ℤ)^n < 2^m := pow_lt_pow_right₀ (by decide) lt
    rw [pulse_jump,pulse_pow,pulse_pow]
    omega

  let rowA (S : Finset Edge) (j : ℕ) := ∀ (x : ℤ) (u : Point),
    u ∈ neighbors S (x,2*j+1) ↔ pulse j x ∧ u=(x,2*(j:ℤ))

  let rowB (S : Finset Edge) (j : ℕ) := ∀ (x : ℤ) (u : Point),
    u ∈ neighbors S (x,2*j+2) ↔
      (pulse j (x-1) ∧ u=(x-1,2*(j:ℤ)+1)) ∨ (pulse j (x+1) ∧ u=(x+1,2*(j:ℤ)+1))

  have sendA {S : Finset Edge} {j : ℕ} (a : rowA S j) (x y : ℤ) :
      launch S (2*j+1) x y ↔ pulse j x ∧ (y=x+1 ∨ y=x-1) := by
    have dirs : (y-x,1) ∈ branchDirs (x-x,(2*j+1 : ℤ)-2*j) ↔ y=x+1 ∨ y=x-1 := by
      simp [branchDirs]
      omega
    constructor
    · rintro ⟨_,u,n,m⟩
      obtain ⟨p,rfl⟩ := (a x u).mp (by rw [n];simp)
      exact ⟨p,dirs.mp m⟩
    · rintro ⟨p,d⟩
      refine ⟨?_,(x,2*j),?_,dirs.mpr d⟩
      · obtain ⟨l,r,_⟩ := pulse_bound j x p
        have := abs_le.mpr ⟨l,r⟩
        omega
      · ext u
        simp only [a x u,p,true_and,mem_singleton]

  have nextB {S : Finset Edge} {j : ℕ} (a : rowA S j)
      (s : small S) (b : below S (2*j+1)) : rowB (step S) j := by
    intro y u
    rw [show (2*j+2:ℤ)=2*j+1+1 by ring,near_upper s b (by omega)]
    simp only [sendA a]
    constructor
    · rintro ⟨x,⟨⟨p,d⟩,_⟩,rfl⟩
      rcases d with rfl|rfl
      · exact Or.inl (by simpa using p)
      · exact Or.inr (by simpa using p)
    · rintro (⟨p,rfl⟩|⟨p,rfl⟩)
      · have d : y=y-1+1 ∨ y=y-1-1 := by omega
        exact ⟨y-1,⟨⟨p,d⟩,fun _ h => apart p d h.1⟩,rfl⟩
      · have d : y=y+1+1 ∨ y=y+1-1 := by omega
        exact ⟨y+1,⟨⟨p,d⟩,fun _ h => apart p d h.1⟩,rfl⟩

  have sendB {S : Finset Edge} {j : ℕ} (a : rowB S j) (x y : ℤ) :
      launch S (2*j+2) x y ↔ pulse (j+1) x ∧ y=x := by
    have left : (y-x,1) ∈ branchDirs (x-(x-1),(2*j+2:ℤ)-(2*j+1)) ↔ y=x := by
      simp [branchDirs,sub_eq_zero]
    have right : (y-x,1) ∈ branchDirs (x-(x+1),(2*j+2:ℤ)-(2*j+1)) ↔ y=x := by
      simp [branchDirs,sub_eq_zero]
    constructor
    · rintro ⟨_,u,n,m⟩
      have bad : pulse j (x-1) → pulse j (x+1) → False := by
        intro l r
        have l' := (a x (x-1,2*j+1)).mpr (Or.inl ⟨l,rfl⟩)
        have r' := (a x (x+1,2*j+1)).mpr (Or.inr ⟨r,rfl⟩)
        rw [n,mem_singleton] at l' r'
        have e := congrArg Prod.fst (l'.trans r'.symm)
        simp only at e
        omega
      rw [pulse_succ]
      rcases (a x u).mp (by rw [n]; simp) with ⟨l,rfl⟩|⟨r,rfl⟩
      · exact ⟨fun e => bad l (e.mp l),left.mp m⟩
      · exact ⟨fun e => bad (e.mpr r) r,right.mp m⟩
    · rintro ⟨p,d⟩
      obtain ⟨l,r,_⟩ := pulse_bound (j+1) x p
      have absolute := abs_le.mpr ⟨l,r⟩
      refine ⟨by omega,?_⟩
      rw [pulse_succ] at p
      rcases Classical.em (pulse j (x-1)) with q|q
      · have f : ¬ pulse j (x+1) := fun t => p (iff_of_true q t)
        refine ⟨(x-1,2*j+1),?_,left.mpr d⟩
        ext u
        simp [a x u,q,f]
      · have t : pulse j (x+1) := (disj_ne p).resolve_left q
        refine ⟨(x+1,2*j+1),?_,right.mpr d⟩
        ext u
        simp [a x u,q,t]

  have nextA {S : Finset Edge} {j : ℕ} (a : rowB S j)
      (s : small S) (b : below S (2*j+2)) : rowA (step S) (j+1) := by
    intro y u
    rw [Nat.cast_succ,show (2*(j+1):ℤ)=2*j+2 by ring,near_upper s b (by omega)]
    simp [sendB a]

  /- At every odd stage the highest row has precisely the indicated vertical edges. -/
  have front (j : ℕ) : rowA (structureAt (2*j+1)) j := by
    induction j with
    | zero =>
      intro x u
      norm_num [structureAt,near_iff,seed,mkEdge,ptLe,pulse_start,and_comm]
      rintro rfl
      rfl
    | succ j ih =>
      have a := bounds (2*j)
      have b := bounds (2*j+1)
      push_cast at a b
      rw [show 2*(j+1)+1=2*j+1+2 by omega,structureAt]
      refine nextA ?_ b.1 ?_
      · rw [structureAt]
        exact nextB ih a.1 a.2
      · convert b.2 using 1
        ring

  have pos_rise {h x y : ℤ} : 0 < (rise h x y).1.1 ↔ 0 < x ∧ 0 < y := by
    unfold rise mkEdge
    split <;> rename_i q <;> simp [ptLe] at q <;> simp only <;> omega

  have rise_eq {h x y z w : ℤ} : rise h x y = rise h z w ↔ x=z ∧ y=w :=
    ⟨rise_inj,by rintro ⟨rfl,rfl⟩;rfl⟩

  let positive (S : Finset Edge) : Finset Edge :=
    (addedEdges S).filter (fun e => 0 < e.1.1)

  /- Compute the upper contribution without any lower-region hypotheses. -/
  have right_cap (m n : ℕ) (l : n < m) (gap : (2:ℤ) ≤ 2^m-2^n) :
      let j : ℕ := 2^m+2^n
      let h := 2*(j:ℤ)+1
      ((positive (structureAt (2*j+1))).filter (fun e => h < e.1.2 ∨ h < e.2.2)).card = 4 := by
    let j : ℕ := 2^m+2^n
    let h := 2*(j:ℤ)+1
    let lo : ℤ := 2^m-2^n
    let hi : ℤ := 2^m+2^n
    let S := structureAt (2*j+1)
    have a : 2 ≤ lo := gap
    have b : lo < hi := by
      have : (0:ℤ) < 2^n := by positivity
      unfold lo hi
      omega
    have c := bounds (2*j)
    rw [Nat.cast_mul,Nat.cast_ofNat] at c
    change small S ∧ below S h at c
    have hp : 0<h := by unfold h;positivity
    have shape (x y : ℤ) : (launch S h x y ∧ (x ≠ y → ¬ launch S h y x)) ∧
        0 < (rise h x y).1.1 ↔ (x=lo ∨ x=hi) ∧ (y=x+1 ∨ y=x-1) := by
      have rule : ∀ x y, launch S h x y ↔ pulse j x ∧ (y=x+1 ∨ y=x-1) := sendA (front j)
      rw [pos_rise,rule,rule]
      have pf (x : ℤ) : pulse j x ↔ x=hi ∨ x=lo ∨ x= -lo ∨ x= -hi := by
        unfold j hi lo
        rw [pulse_two m n l]
        omega
      constructor
      · rintro ⟨⟨⟨p,d⟩,_⟩,r,_⟩
        exact ⟨by rw [pf] at p;omega,d⟩
      · rintro ⟨q,d⟩
        have p := (pf x).mpr (q.elim (fun h => Or.inr (Or.inl h)) Or.inl)
        exact ⟨⟨⟨p,d⟩,fun _ r => apart p d r.1⟩,by omega,by omega⟩
    have eq : (positive S).filter (fun e => h < e.1.2 ∨ h < e.2.2) =
        {rise h lo (lo+1),rise h lo (lo-1),rise h hi (hi+1),rise h hi (hi-1)} := by
      ext e
      simp only [positive,mem_filter,mem_insert,mem_singleton]
      have t : e ∈ addedEdges S ∧ high h e ↔ _ := high_iff c.1 c.2 hp e
      constructor
      · rintro ⟨⟨m,p⟩,g⟩
        obtain ⟨x,y,d,rfl⟩ := t.mp ⟨m,g⟩
        rcases (shape x y).mp ⟨d,p⟩ with ⟨rfl|rfl,rfl|rfl⟩ <;> simp
      · have make (x y : ℤ) (r : x=lo ∨ x=hi) (d : y=x+1 ∨ y=x-1) :
            (rise h x y ∈ addedEdges S ∧ 0 < (rise h x y).1.1) ∧ high h (rise h x y) :=
          ⟨⟨(added_rise c.1 c.2 hp x y).mpr ((shape x y).mpr ⟨r,d⟩).1,
            ((shape x y).mpr ⟨r,d⟩).2⟩,above⟩
        rintro (rfl|rfl|rfl|rfl) <;> apply make <;> simp
    change ((positive S).filter (fun e => h < e.1.2 ∨ h < e.2.2)).card = 4
    rw [eq,card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton] <;>
      simp only [mem_insert,mem_singleton,rise_eq] <;> omega

  let ready (S : Finset Edge) (v u w : Point) : Prop :=
    neighbors S v = {u} ∧ v ≠ (0,0) ∧ 2*|v.1| ≤ v.2 ∧
      (w.1-v.1,w.2-v.2) ∈ branchDirs (v.1-u.1,v.2-u.2)

  have raw_ready (S : Finset Edge) (e : Edge) :
      e ∈ rawCandidates S ↔ ∃ v u w, ready S v u w ∧ mkEdge v w=e := by
    rw [raw_spec]
    constructor
    · rintro ⟨v,_,u,n,z,b,d,k,rfl⟩
      exact ⟨v,u,(v.1+d.1,v.2+d.2),⟨n,z,b,by simpa using k⟩,rfl⟩
    · rintro ⟨v,u,w,⟨n,z,b,k⟩,rfl⟩
      exact ⟨v,source_vertex n,u,n,z,b,(w.1-v.1,w.2-v.2),k,by simp⟩

  have join_near {S : Finset Edge} {v w : Point} (m : mkEdge v w ∈ S) :
      w ∈ neighbors S v ∧ v ∈ neighbors S w := by
    rw [near_iff,near_iff]
    unfold mkEdge at m
    split at m
    · exact ⟨Or.inl m,Or.inr m⟩
    · exact ⟨Or.inr m,Or.inl m⟩

  have axis {S : Finset Edge} {v u w : Point} (r : ready S v u w)
      (neq : w ≠ u) (dir : w.1=v.1 ∨ w.2=v.2) :
      mkEdge v w ∈ addedEdges S := by
    have d : isDiag (mkEdge v w) ≠ true := by
      unfold mkEdge
      rcases dir with t|t <;> split <;> simp [isDiag,t]
    have old' : mkEdge v w ∉ S := by
      intro m
      have p := (join_near m).1
      rw [r.1,mem_singleton] at p
      exact neq p
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(raw_ready _ _).mpr ⟨v,u,w,r,rfl⟩,
      old',fun m => d m.1⟩,fun m => d m.1⟩

  let rank (L B d : ℤ) (v u : Point) : Prop :=
    (v=(L+1,B-1) ∧ u=(L+2,B)) ∨
    (L+1 ≤ v.1 ∧ v.1 ≤ L+d ∧ v.2=B+(v.1-L) ∧ u=(v.1+1,v.2-1)) ∨
    (v=(L+3*d,B+d) ∧ u=(L+3*d-1,B+d-1))

  /- The incoming diagonal teeth at the foot and along the staircase. -/
  let complete (S : Finset Edge) (L B d : ℤ) : Prop :=
    neighbors S (L+1,B-1) = {(L+2,B)} ∧
      ∀ i : ℤ, 1 ≤ i → i ≤ d → neighbors S (L+i,B+i) = {(L+i+1,B+i-1)}

  /- An intermediate restriction on proposals, deduced from the geometric hypotheses. -/
  let confined (S : Finset Edge) (L B d : ℤ) : Prop :=
    ∀ v u w : Point, 0 ≤ v.1 → ready S v u w →
      mkEdge v w ∈ freeCandidates S → rank L B d v u

  /- Possible directed edges issued by the staircase, its foot and the outermost endpoint. -/
  let fan (L B d : ℤ) (v w : Point) : Prop :=
    (v=(L+1,B-1) ∧ (w=(L,B-1) ∨ w=(L+1,B-2))) ∨
    (L+1 ≤ v.1 ∧ v.1 ≤ L+d ∧ v.2=B+(v.1-L) ∧
      (w=(v.1-1,v.2) ∨ w=(v.1,v.2+1))) ∨
    (v=(L+3*d,B+d) ∧ (w=(L+3*d+1,B+d) ∨ w=(L+3*d,B+d+1)))

  have fan_of {S : Finset Edge} {L B d : ℤ} (c : confined S L B d)
      {v u w : Point} (z : 0 ≤ v.1) (r : ready S v u w) (m : mkEdge v w ∈ freeCandidates S) :
      fan L B d v w := by
    have k := r.2.2.2
    rcases c _ _ _ z r m with ⟨rfl,rfl⟩|⟨l,h,t,rfl⟩|⟨rfl,rfl⟩
    · left
      refine ⟨rfl,?_⟩
      rcases w with ⟨x,y⟩
      simp only [Prod.mk.injEq]
      simp only [branchDirs] at k
      split_ifs at k <;> simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k <;> omega
    · right; left
      refine ⟨l,h,t,?_⟩
      rcases w with ⟨x,y⟩
      simp only [Prod.mk.injEq]
      simp [branchDirs] at k
      omega
    · right; right
      refine ⟨rfl,?_⟩
      rcases w with ⟨x,y⟩
      simp only [Prod.mk.injEq]
      simp only [branchDirs] at k
      split_ifs at k <;> simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k <;> omega

  /- An unblocked lower source cannot have persisted from the preceding stage. -/
  have fresh {S : Finset Edge} {L B d : ℤ} (c : confined S L B d)
      {v u w : Point} (z : 0 < v.1) (r : ready (step S) v u w)
      (m : mkEdge v w ∈ freeCandidates (step S)) : neighbors S v = ∅ := by
    by_contra t
    have eq : neighbors S v = {u} := by
      have sub : neighbors S v ⊆ neighbors (step S) v := by
        intro y q
        rw [near_iff] at q ⊢
        exact q.imp (mem_union_left _) (mem_union_left _)
      rw [r.1] at sub
      exact (subset_singleton_iff.mp sub).resolve_left t
    have r' : ready S v u w := ⟨eq,r.2⟩
    have m' : mkEdge v w ∈ freeCandidates S := by
      obtain ⟨_,p,q⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨(raw_ready _ _).mpr ⟨v,u,w,r',rfl⟩,
        fun a => p (mem_union_left _ a),fun a => q ⟨a.1,mem_union_left _ a.2⟩⟩
    have f := fan_of c z.le r' m'
    have a : w.1=v.1 ∨ w.2=v.2 := by
      rcases f with ⟨rfl,rfl|rfl⟩|⟨_,_,_,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;> simp
    have nd : isDiag (mkEdge v w) ≠ true := by
      unfold mkEdge
      rcases a with e|e <;> split <;> simp [isDiag,e]
    have h : mkEdge v w ∈ addedEdges S := mem_filter.mpr ⟨m',fun a => nd a.1⟩
    exact (mem_filter.mp m).2.1 (mem_union_right _ h)

  /- A new neighbor of an empty positive site must come from the allowed fan. -/
  have incoming {S : Finset Edge} {L B d : ℤ} (s : small S) (c : confined S L B d)
      {v u : Point} (z : 0 < v.1) (h : neighbors S v=∅) (m : u ∈ neighbors (step S) v) :
      fan L B d u v := by
    have source (p q : Point) (r : ready S v p q) : False := by
      have e := r.1
      rw [h] at e
      simp at e
    have target (p : Point) (r : ready S u p v) (n : mkEdge u v ∈ freeCandidates S) :
        fan L B d u v := by
      have dx : |v.1-u.1| ≤ 1 := (tiny s r.1 r.2.2.2).1
      have := (le_abs_self _).trans dx
      exact fan_of c (by omega) r n
    have hit (e : Edge) (e' : e=(v,u) ∨ e=(u,v)) (n : e ∈ step S) : fan L B d u v := by
      rcases mem_union.mp n with n|n
      · have g : u ∈ neighbors S v := (near_iff _ _ _).mpr (by
          rcases e' with rfl|rfl
          · exact Or.inl n
          · exact Or.inr n)
        simp [h] at g
      have f := (mem_filter.mp n).1
      obtain ⟨a,p,b,r,rfl⟩ := (raw_ready S e).mp (mem_filter.mp f).1
      unfold mkEdge at e'
      split at e' <;> simp only [Prod.mk.injEq] at e' <;>
        rcases e' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | exact target p r f | exact (source _ _ r).elim
    rcases (near_iff _ _ _).mp m with n|n
    · exact hit _ (Or.inl rfl) n
    · exact hit _ (Or.inr rfl) n

  have stair {S : Finset Edge} {L B d : ℤ} (q : complete S L B d)
      (l : 2 ≤ L) (h : B=2*L+5*d) (i : ℤ) (p : 1 ≤ i) (t : i ≤ d) :
      (L+i,B+i) ∈ neighbors (step S) (L+i-1,B+i) ∧
      (L+i,B+i) ∈ neighbors (step S) (L+i,B+i+1) := by
    have make (w : Point) (k : w=(L+i-1,B+i) ∨ w=(L+i,B+i+1)) :
        (L+i,B+i) ∈ neighbors (step S) w := by
      apply And.right (join_near (v := (L+i,B+i)) _)
      apply mem_union_right
      refine axis (u := (L+i+1,B+i-1)) ⟨q.2 i p t,?_,?_,?_⟩ ?_ ?_
      · simp only [ne_eq,Prod.mk.injEq]; omega
      · simp only [abs_of_nonneg (show 0 ≤ L+i by omega)]; omega
      · rcases k with rfl|rfl <;> simp [branchDirs]
      · rcases k with rfl|rfl <;> simp only [ne_eq,Prod.mk.injEq] <;> omega
      · rcases k with rfl|rfl <;> simp
    exact ⟨make _ (Or.inl rfl),make _ (Or.inr rfl)⟩

  /- Adjacent staircase sites meet and disable further growth from their common destination. -/
  have paired {S : Finset Edge} {L B d : ℤ} (q : complete S L B d)
      (l : 2 ≤ L) (h : B=2*L+5*d) {v u : Point} (n : neighbors (step S) v = {u})
      (p : L+1 ≤ v.1) (t : v.1 < L+d) (e : v.2=B+(v.1-L)+1) : False := by
    let i := v.1-L
    have a := (stair q l h i (by unfold i; omega) (by unfold i; omega)).2
    have b := (stair q l h (i+1) (by unfold i; omega) (by unfold i; omega)).1
    rw [show (L+i,B+i+1)=v from Prod.ext (by dsimp [i];omega) (by dsimp [i];omega),
      n,mem_singleton] at a
    rw [show (L+(i+1)-1,B+(i+1))=v from Prod.ext (by dsimp [i];omega) (by dsimp [i];omega),
      n,mem_singleton] at b
    have ne := congrArg Prod.fst (a.trans b.symm)
    simp only at ne
    omega

  let tip (L B : ℤ) (v u : Point) : Prop :=
    (v=(L,B-1) ∧ u=(L+1,B-1)) ∨
    (v=(L,B+1) ∧ u=(L+1,B+1)) ∨
    (v=(L+1,B-2) ∧ u=(L+1,B-1))

  let shadow (L B : ℤ) (v : Point) : Prop :=
    v=(L-1,B-1) ∨ v=(L-1,B+1) ∨ v=(L+1,B-3)

  /- The three tips and three sites needed to exclude opposite edges. -/
  let vacant (S : Finset Edge) (L B : ℤ) : Prop :=
    ∀ v, (∃ u, tip L B v u) ∨ shadow L B v → neighbors S v=∅

  /- Each of the three lower tips acquires exactly one neighbor. -/
  have near_tip {S : Finset Edge} {L B d : ℤ} (s : small S) (c : confined S L B d)
      (q : complete S L B d) (l : 2 ≤ L) (h : B=2*L+5*d) (dd : 4 ≤ d) (a : vacant S L B)
      {v u : Point} (t : tip L B v u) : neighbors (step S) v={u} := by
    have emit (w : Point) (k : w=(L,B-1) ∨ w=(L+1,B-2)) :
        (L+1,B-1) ∈ neighbors (step S) w := by
      apply And.right (join_near (v := (L+1,B-1)) _)
      apply mem_union_right
      refine axis (u := (L+2,B)) ⟨q.1,?_,?_,?_⟩ ?_ ?_
      · simp only [ne_eq,Prod.mk.injEq];omega
      · simp only [abs_of_nonneg (show 0 ≤ L+1 by omega)];omega
      · rcases k with rfl|rfl <;> simp only [branchDirs] <;> split_ifs <;>
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] <;> omega
      · rcases k with rfl|rfl <;> simp only [ne_eq,Prod.mk.injEq] <;> omega
      · rcases k with rfl|rfl <;> simp
    ext w
    rw [mem_singleton]
    constructor
    · intro m
      have z : 0 < v.1 := by
        rcases t with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> dsimp <;> omega
      have b := incoming s c z (a v (Or.inl ⟨u,t⟩)) m
      rcases w with ⟨x,y⟩
      rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp only [fan,Prod.mk.injEq] at b ⊢ <;> omega
    · rintro rfl
      rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact emit _ (Or.inl rfl)
      · simpa using (stair q l h 1 le_rfl (by omega)).1
      · exact emit _ (Or.inr rfl)

  /- A site on the opposite diagonal of each relevant square stays vacant. -/
  have near_shadow {S : Finset Edge} {L B d : ℤ} (s : small S) (c : confined S L B d)
      (l : 2 ≤ L) (dd : 4 ≤ d) (a : vacant S L B)
      {v : Point} (t : shadow L B v) : neighbors (step S) v=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y⟩ m
    have z : 0 < v.1 := by
      rcases t with rfl|rfl|rfl <;> dsimp <;> omega
    have b := incoming s c z (a v (Or.inr t)) m
    rcases t with rfl|rfl|rfl <;> simp only [fan,Prod.mk.injEq] at b <;> omega

  /- A paired destination, an exterior site or a vertical riser cannot emit a lower edge. -/
  have only_tip {S : Finset Edge} {L B d : ℤ} (s : small S) (c : confined S L B d)
      (q : complete S L B d) (l : 2 ≤ L) (h : B=2*L+5*d) (dd : 4 ≤ d)
      {v u w : Point} (z : 0 < v.1) (r : ready (step S) v u w)
      (m : mkEdge v w ∈ freeCandidates (step S)) (low : w.2 ≤ B+d+1) :
      tip L B v u := by
    have b := incoming s c z (fresh c z r m) (u:=u) (by rw [r.1];simp)
    have nx : ¬(L+1 ≤ v.1 ∧ v.1 < L+d ∧ v.2=B+(v.1-L)+1) :=
      fun p => paired q l h r.1 p.1 p.2.1 p.2.2
    have ny : ¬(v.2=B+d+1 ∧ u.1=v.1 ∧ u.2=B+d) := by
      rintro ⟨e,g,f⟩
      have k := r.2.2.2
      rw [g,f,e] at k
      simp [branchDirs] at k
      omega
    have x := (mul_le_mul_of_nonneg_left (le_abs_self v.1) (by decide : (0:ℤ) ≤ 2)).trans r.2.2.1
    rcases v with ⟨i,j⟩
    rcases u with ⟨p,t⟩
    simp only [fan,tip,Prod.mk.injEq] at b nx ny x ⊢
    omega


  let six (L B : ℤ) : Finset Edge :=
    {((L-1,B-2),(L,B-1)),((L-1,B),(L,B-1)),((L-1,B),(L,B+1)),
     ((L-1,B+2),(L,B+1)),((L,B-3),(L+1,B-2)),((L+1,B-2),(L+2,B-3))}

  have six_size (L B : ℤ) : (six L B).card=6 := by
    unfold six
    rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,
      card_insert_of_notMem,card_insert_of_notMem,card_singleton] <;>
      simp only [mem_insert,mem_singleton,Prod.mk.injEq] <;> omega

  let shoot (L B : ℤ) (v u w : Point) : Prop :=
    tip L B v u ∧ (w.1-v.1,w.2-v.2) ∈ branchDirs (v.1-u.1,v.2-u.2)

  have shot_six {L B : ℤ} {v u w : Point} (t : shoot L B v u w) :
      mkEdge v w ∈ six L B ∧ w ≠ u := by
    obtain ⟨p,k⟩ := t
    have ne : L ≠ L-1 := by omega
    rcases w with ⟨x,y⟩
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have dx : x=L-1 ∧ (y=B-2 ∨ y=B) := by
        simp only [branchDirs] at k
        split_ifs at k <;> simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k <;> omega
      rcases dx with ⟨rfl,rfl|rfl⟩ <;> simp [mkEdge,ptLe,six,ne]
      omega
    · have dx : x=L-1 ∧ (y=B ∨ y=B+2) := by
        simp only [branchDirs] at k
        split_ifs at k <;> simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k <;> omega
      rcases dx with ⟨rfl,rfl|rfl⟩ <;> simp [mkEdge,ptLe,six,ne]
    · have dy : y=B-3 ∧ (x=L ∨ x=L+2) := by
        simp only [branchDirs] at k
        split_ifs at k <;> simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k <;> omega
      rcases dy with ⟨rfl,rfl|rfl⟩ <;> simp [mkEdge,ptLe,six]

  have six_shot {L B : ℤ} {e : Edge} (m : e ∈ six L B) :
      ∃ v u w, shoot L B v u w ∧ mkEdge v w=e := by
    have ne : L ≠ L-1 := by omega
    simp only [six,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨(L,B-1),(L+1,B-1),(L-1,B-2),⟨Or.inl ⟨rfl,rfl⟩,by simp [branchDirs]⟩,
        by simp [mkEdge,ptLe,ne]⟩
    · exact ⟨(L,B-1),(L+1,B-1),(L-1,B),⟨Or.inl ⟨rfl,rfl⟩,by simp [branchDirs]⟩,
        by simp [mkEdge,ptLe,ne]⟩
    · exact ⟨(L,B+1),(L+1,B+1),(L-1,B),⟨Or.inr (Or.inl ⟨rfl,rfl⟩),by simp [branchDirs]⟩,
        by simp [mkEdge,ptLe,ne]⟩
    · exact ⟨(L,B+1),(L+1,B+1),(L-1,B+2),⟨Or.inr (Or.inl ⟨rfl,rfl⟩),by simp [branchDirs]⟩,
        by simp [mkEdge,ptLe,ne]⟩
    · exact ⟨(L+1,B-2),(L+1,B-1),(L,B-3),⟨Or.inr (Or.inr ⟨rfl,rfl⟩),by simp [branchDirs]⟩,
        by simp [mkEdge,ptLe]⟩
    · exact ⟨(L+1,B-2),(L+1,B-1),(L+2,B-3),⟨Or.inr (Or.inr ⟨rfl,rfl⟩),by simp [branchDirs]⟩,
        by simp [mkEdge,ptLe]⟩

  let lower (h : ℤ) (e : Edge) : Prop := 0 < e.1.1 ∧ ¬ high h e

  /- Each returning edge has a distinct opposite outside the list and touching a shadow site. -/
  have clear_six {L B d : ℤ} (l : 2 ≤ L) (dd : 4 ≤ d) {e : Edge} (m : e ∈ six L B) :
      lower (B+d+1) e ∧ lower (B+d+1) (oppDiag e) ∧ oppDiag e ∉ six L B ∧
        (shadow L B (e.1.1,e.2.2) ∨ shadow L B (e.2.1,e.1.2)) := by
    simp only [six,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [lower,high,oppDiag,mkEdge,ptLe,six,shadow] <;> omega

  have free_low {S : Finset Edge} {L B d : ℤ} (s : small S) (c : confined S L B d)
      (q : complete S L B d) (l : 2 ≤ L) (h : B=2*L+5*d) (dd : 4 ≤ d)
      {e : Edge} (m : e ∈ freeCandidates (step S)) (p : lower (B+d+1) e) :
      e ∈ six L B := by
    obtain ⟨v,u,w,r,rfl⟩ := (raw_ready _ _).mp (mem_filter.mp m).1
    have z : 0 < v.1 ∧ w.2 ≤ B+d+1 := by
      unfold lower high mkEdge at p
      split at p <;> rename_i a <;> simp [ptLe] at a <;> simp only at p <;> omega
    exact (shot_six (v:=v) (u:=u) (w:=w) ⟨only_tip s c q l h dd z.1 r m z.2,r.2.2.2⟩).1

  /- Check both the old and simultaneous crossing tests. -/
  have six_added {S : Finset Edge} {L B d : ℤ} (s : small S) (c : confined S L B d)
      (q : complete S L B d) (l : 2 ≤ L) (h : B=2*L+5*d) (dd : 4 ≤ d)
      (a : vacant S L B) {e : Edge} (m : e ∈ six L B) : e ∈ addedEdges (step S) := by
    obtain ⟨_,o,k,t⟩ := clear_six l dd m
    have miss : oppDiag e ∉ step S := by
      intro old'
      have both := join_near (S:=step S) (v := (e.1.1,e.2.2)) (w := (e.2.1,e.1.2)) old'
      rcases t with t|t
      · have u := both.1
        simp [near_shadow s c l dd a t] at u
      · have u := both.2
        simp [near_shadow s c l dd a t] at u
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_,fun i => miss i.2⟩,
      fun i => k (free_low s c q l h dd i.2 o)⟩
    · obtain ⟨v,u,w,f,rfl⟩ := six_shot m
      refine (raw_ready _ _).mpr ⟨v,u,w,⟨near_tip s c q l h dd a f.1,?_,?_,f.2⟩,rfl⟩
      · rcases f.1 with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> simp only [ne_eq,Prod.mk.injEq] <;> omega
      · rcases f.1 with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> dsimp <;>
          rw [abs_of_nonneg (by omega)] <;> omega
    · obtain ⟨v,u,w,f,rfl⟩ := six_shot m
      intro old'
      have near := (join_near old').1
      rw [near_tip s c q l h dd a f.1,mem_singleton] at near
      exact (shot_six f).2 near

  /- Partition the positive edges according to whether they enter the new highest row. -/
  have total {S : Finset Edge} {L B d : ℤ} (s : small S) (c : confined S L B d)
      (q : complete S L B d) (l : 2 ≤ L) (h : B=2*L+5*d) (dd : 4 ≤ d)
      (a : vacant S L B)
      (top : ((positive (step S)).filter (fun e => B+d+1 < e.1.2 ∨ B+d+1 < e.2.2)).card=4) :
      (positive (step S)).card=10 := by
    let P (e : Edge) := B+d+1 < e.1.2 ∨ B+d+1 < e.2.2
    have eq : (positive (step S)).filter (fun e => ¬P e) = six L B := by
      ext e
      simp only [positive,mem_filter]
      constructor
      · rintro ⟨⟨m,y⟩,n⟩
        exact free_low s c q l h dd (mem_filter.mp m).1 ⟨y,n⟩
      · intro m
        obtain ⟨p,_⟩ := clear_six l dd m
        exact ⟨⟨six_added s c q l h dd a m,p.1⟩,p.2⟩
    have sum := card_filter_add_card_filter_not (s := positive (step S)) P
    change ((positive (step S)).filter P).card = 4 at top
    rw [eq,top,six_size] at sum
    exact sum.symm

  let axial (v u : Point) : Prop :=
    (v.1=u.1 ∧ (v.2=u.2+1 ∨ v.2=u.2-1)) ∨
    (v.2=u.2 ∧ (v.1=u.1+1 ∨ v.1=u.1-1))

  let slant (v u : Point) : Prop :=
    (v.1=u.1+1 ∨ v.1=u.1-1) ∧ (v.2=u.2+1 ∨ v.2=u.2-1)

  let wave (S : Finset Edge) (p : ℤ) (a : Bool) : Prop :=
    ∀ v u w, ready S v u w → mkEdge v w ∈ freeCandidates S →
      (v.1+v.2)%2 = p%2 ∧ (if a then axial v u else slant v u)

  have turn {v u w : Point} {a : Bool} (k : if a then axial v u else slant v u)
      (t : (w.1-v.1,w.2-v.2) ∈ branchDirs (v.1-u.1,v.2-u.2)) :
      if !a then axial w v else slant w v := by
    cases a <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,
      if_false,if_true,axial,slant] at k ⊢ <;>
      unfold branchDirs at t <;> split_ifs at t <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at t <;> omega

  /- The sources of opposite diagonals would have different checkerboard colours. -/
  have wave_pass {S : Finset Edge} {p : ℤ} {a : Bool} (g : wave S p a)
      {v u w : Point} (r : ready S v u w) (m : mkEdge v w ∈ freeCandidates S) :
      mkEdge v w ∈ addedEdges S := by
    refine mem_filter.mpr ⟨m,?_⟩
    rintro ⟨dg,op⟩
    obtain ⟨x,y,z,r',e⟩ := (raw_ready _ _).mp (mem_filter.mp op).1
    rw [←e] at op
    have hx := (g _ _ _ r' op).1
    obtain ⟨hv,hk⟩ := g _ _ _ r m
    have sl : slant w v := by
      have d := turn hk r.2.2.2
      cases a
      · change axial w v at d
        rcases d with ⟨j,_⟩|⟨j,_⟩ <;> unfold mkEdge at dg <;> split at dg <;> simp [isDiag,j] at dg
      · exact d
    have coord : x=(v.1,w.2) ∨ x=(w.1,v.2) := by
      unfold oppDiag mkEdge at e
      split_ifs at e <;> simp only [Prod.mk.injEq] at e <;>
        first | exact Or.inl e.1 | exact Or.inr e.1 | exact Or.inl e.2 | exact Or.inr e.2
    unfold slant at sl
    rcases coord with rfl|rfl <;> dsimp only at hx <;> omega

  /- Every unblocked source is newly reached, so the colour and orientation advance together. -/
  have wave_next {S : Finset Edge} {p : ℤ} {a : Bool} (g : wave S p a) :
      wave (step S) (if a then p else p+1) (!a) := by
    intro v u w r m
    have empty' : neighbors S v = ∅ := by
      by_contra t
      have eq : neighbors S v = {u} := by
        have sub : neighbors S v ⊆ neighbors (step S) v := by
          intro y q
          rw [near_iff] at q ⊢
          exact q.imp (mem_union_left _) (mem_union_left _)
        rw [r.1] at sub
        exact (subset_singleton_iff.mp sub).resolve_left t
      have r' : ready S v u w := ⟨eq,r.2⟩
      obtain ⟨_,b,c⟩ := mem_filter.mp m
      have m' : mkEdge v w ∈ freeCandidates S := mem_filter.mpr
        ⟨(raw_ready _ _).mpr ⟨v,u,w,r',rfl⟩,
         fun j => b (mem_union_left _ j),fun j => c ⟨j.1,mem_union_left _ j.2⟩⟩
      exact b (mem_union_right _ (wave_pass g r' m'))
    have source : ∃ y, ready S u y v ∧ mkEdge u v ∈ freeCandidates S := by
      have n : u ∈ neighbors (step S) v := by rw [r.1];simp
      have hit : ∃ e ∈ addedEdges S, e=(v,u) ∨ e=(u,v) := by
        have f : u ∉ neighbors S v := by simp [empty']
        rw [near_iff] at n f
        rcases n with n|n
        · exact ⟨_,(mem_union.mp n).resolve_left (fun j => f (Or.inl j)),Or.inl rfl⟩
        · exact ⟨_,(mem_union.mp n).resolve_left (fun j => f (Or.inr j)),Or.inr rfl⟩
      obtain ⟨e,b,d⟩ := hit
      have f := (mem_filter.mp b).1
      obtain ⟨x,y,z,k,rfl⟩ := (raw_ready _ _).mp (mem_filter.mp f).1
      have no (y z : Point) (i : ready S v y z) : False := by
        have h := i.1
        simp [empty'] at h
      unfold mkEdge at d
      split at d <;> simp only [Prod.mk.injEq] at d <;>
        rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | exact ⟨y,k,f⟩ | exact (no _ _ k).elim
    obtain ⟨y,k,f⟩ := source
    obtain ⟨b,d⟩ := g _ _ _ k f
    have t := turn d k.2.2.2
    refine ⟨?_,t⟩
    cases a <;> simp [axial,slant] at t ⊢ <;> omega

  have odd_wave (j : ℕ) : wave (structureAt (2*j+1)) (j+1) true := by
    induction j with
    | zero =>
      intro v u w r _
      have n : u ∈ neighbors (structureAt (2*0+1)) v := by rw [r.1];simp
      norm_num [near_iff,structureAt,seed,mkEdge,ptLe] at n
      rcases n with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [axial]
      exact r.2.1 rfl
    | succ j ih =>
      rw [show 2*(j+1)+1=2*j+1+2 by omega,structureAt,structureAt,Nat.cast_succ]
      exact wave_next (wave_next ih)

  have even_state (j : ℕ) : rowB (structureAt (2*(j+1))) j ∧
      wave (structureAt (2*(j+1))) (j+1) false ∧
      below (structureAt (2*(j+1))) (2*(j+1:ℤ)) := by
    have c := bounds (2*j)
    push_cast at c
    have b := bounds (2*j+1)
    push_cast at b
    rw [show 2*(j+1)=2*j+1+1 by omega]
    refine ⟨?_,?_,?_⟩
    · rw [structureAt]
      exact nextB (front j) c.1 c.2
    · rw [structureAt]
      exact wave_next (odd_wave j)
    · convert b.2 using 1
      ring

  /- At the rightmost possible coordinate the neighbor must be to the left. -/
  have summit {S : Finset Edge} {j : ℕ} (a : rowB S j)
      {v u : Point} (h : neighbors S v={u}) (top : v.2 = 2*(j+1:ℤ)) :
      pulse (j+1) v.1 ∧ (v.1 = j+1 → u=(v.1-1,v.2-1)) := by
    have e : v=(v.1,2*(j:ℤ)+2) := Prod.ext rfl (by dsimp;omega)
    have f : ∀ w, w ∈ neighbors S (v.1,2*j+2) ↔ w=u := by
      intro w
      rw [← e,h,mem_singleton]
    have unique : ¬(pulse j (v.1-1) ∧ pulse j (v.1+1)) := by
      rintro ⟨l,r⟩
      have l' := (f _).mp ((a _ _).mpr (Or.inl ⟨l,rfl⟩))
      have r' := (f _).mp ((a _ _).mpr (Or.inr ⟨r,rfl⟩))
      have g := congrArg Prod.fst (l'.trans r'.symm)
      dsimp only at g
      omega
    rw [pulse_succ]
    rcases (a _ u).mp ((f _).mpr rfl) with ⟨l,q⟩|⟨r,q⟩
    · refine ⟨fun e => unique ⟨l,e.mp l⟩,fun _ => ?_⟩
      exact q.trans (Prod.ext rfl (by dsimp;omega))
    · refine ⟨fun e => unique ⟨e.mpr r,r⟩,fun x => ?_⟩
      obtain ⟨_,b,_⟩ := pulse_bound _ _ r
      omega

  /- Location only, with no reference to proposals or their crossing tests. -/
  let located (S : Finset Edge) (L B d : ℤ) : Prop :=
    ∀ v u : Point, 0 ≤ v.1 → 2*v.1 ≤ v.2 → v.2 < B+d → neighbors S v={u} → slant v u →
      v=(L+1,B-1) ∨ ∃ i : ℤ, 1 ≤ i ∧ i ≤ d ∧ v=(L+i,B+i)

  have pin_down {S : Finset Edge} {L B d : ℤ} (q : complete S L B d)
      {v u : Point} (h : neighbors S v={u})
      (w : v=(L+1,B-1) ∨ ∃ i : ℤ, 1 ≤ i ∧ i ≤ d ∧ v=(L+i,B+i)) : rank L B d v u := by
    rcases w with rfl|⟨i,p,t,rfl⟩
    · exact Or.inl ⟨rfl,singleton_inj.mp (h.symm.trans q.1)⟩
    · have e := singleton_inj.mp (h.symm.trans (q.2 i p t))
      exact Or.inr (Or.inl ⟨by dsimp;omega,by dsimp;omega,by dsimp;omega,e⟩)

  /- Recover all unblocked sources from lower diagonal sites and the computed highest row. -/
  have locate {L B d : ℤ} {m n : ℕ} (lt : n < m) (dd : 4 ≤ d) (l : 2 ≤ L)
      (ex : L=2^m-2*d) (ey : B=2*2^m+d) (ed : d=2^n)
      (q : complete (structureAt (2*(2^m+2^n))) L B d)
      (loc : located (structureAt (2*(2^m+2^n))) L B d) :
      confined (structureAt (2*(2^m+2^n))) L B d := by
    obtain ⟨j,e⟩ : ∃ j : ℕ, 2^m+2^n=j+1 := by
      have : 0 < (2^m+2^n : ℕ) := by positivity
      exact ⟨2^m+2^n-1,by omega⟩
    rw [e] at q loc ⊢
    obtain ⟨a,g,b⟩ := even_state j
    have cast : (2:ℤ)^m+2^n=(j:ℤ)+1 := by exact_mod_cast e
    intro v u w z r f
    have cap : v.2 ≤ 2*(j+1:ℤ) := roof b _ (source_vertex r.1)
    by_cases t : v.2 = 2*(j+1:ℤ)
    · obtain ⟨p,right⟩ := summit a r.1 t
      rw [←e,pulse_two m n lt] at p
      by_cases ext : v.1=j+1
      · right;right
        refine ⟨Prod.ext (by dsimp;omega) (by dsimp;omega),?_⟩
        exact (right ext).trans (Prod.ext (by dsimp;omega) (by dsimp;omega))
      · exact pin_down q r.1 (Or.inr ⟨d,by omega,le_rfl,Prod.ext (by dsimp;omega) (by dsimp;omega)⟩)
    · exact pin_down q r.1 (loc v u z
        ((mul_le_mul_of_nonneg_left (le_abs_self v.1) (by decide : (0:ℤ) ≤ 2)).trans r.2.2.1)
        (by omega) r.1 (g v u w r f).2)

  let level (n : ℕ) := 2^(n+1)+2
  let stride (n : ℕ) : ℕ := 2^(level n+1)+2^n
  let before (n : ℕ) := structureAt (2*stride n)
  let halfWidth (n : ℕ) : ℤ := 2^n
  let leftX (n : ℕ) : ℤ := 2^(level n+1)-2*halfWidth n
  let baseY (n : ℕ) : ℤ := 2*2^(level n+1)+halfWidth n

  have advance (j : ℕ) (p : 0 < j) :
      small (structureAt j) ∧ step (structureAt j) = structureAt (j+1) := by
    cases j with
    | zero => omega
    | succ i => exact ⟨(bounds i).1,by rw [structureAt]⟩

  intro h1 h2 h3 k hk
  obtain _|n := k
  · omega
  have hn : 2 ≤ n := by omega
  have sep : n+2 ≤ level n+1 := by
    have : n+1 < 2^(n+1) := Nat.lt_two_pow_self
    unfold level
    omega
  have dd : (4:ℤ) ≤ 2^n := by
    rw [show (4:ℤ)=2^2 by norm_num]
    exact pow_le_pow_right₀ (by decide) hn
  have big : 4*(2:ℤ)^n ≤ 2^(level n+1) := by
    calc
      _ = (2:ℤ)^(n+2) := by ring
      _ ≤ _ := pow_le_pow_right₀ (by decide) sep
  have size : 2 ≤ leftX n := by unfold leftX halfWidth;omega
  have stepN := advance (2*stride n) (by unfold stride; positivity)
  have index : 2^(level n+2)+level n-1=2*stride n+1 := by
    unfold stride
    rw [show 2^(level n+2)=2*2^(level n+1) by ring]
    unfold level
    rw [show 2^(n+1)=2*2^n by ring]
    omega
  change (positive (structureAt (2^(level n+2)+level n-1))).card = 10
  rw [index,←stepN.2]
  have c : confined (before n) (leftX n) (baseY n) (halfWidth n) :=
    locate (m:=level n+1) (n:=n) (by omega) dd size rfl rfl rfl (h1 n hn) (h2 n hn)
  have vct : vacant (before n) (leftX n) (baseY n) := by
    intro v hv
    apply h3 n hn v
    change v=(leftX n,baseY n-1) ∨ v=(leftX n,baseY n+1) ∨
      v=(leftX n+1,baseY n-2) ∨ shadow (leftX n) (baseY n) v
    rcases hv with ⟨u,t⟩|t
    · rcases t with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr t))
  refine total stepN.1 c (h1 n hn) size ?_ dd vct ?_
  · unfold baseY leftX
    ring
  · have cap := right_cap (level n+1) n (by omega) (by omega)
    have height : baseY n + halfWidth n + 1 = 2*(stride n:ℤ)+1 := by
      unfold baseY halfWidth stride
      push_cast
      ring
    rw [height,stepN.2]
    exact cap
end OMA.R_oeis_a194693_R1_H3_R1
