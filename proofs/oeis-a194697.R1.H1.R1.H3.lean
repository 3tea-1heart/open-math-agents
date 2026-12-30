import OMAReductions.R_oeis_a194697_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob
-- Adapted from the Apache-2.0 side-copy proof for A194443 by @thematthewdunlop-cpu:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a194443.R1.H1.lean
-- Apache-2.0 License

/-!
# Exterior side-copy isolation for the narrow D-toothpick triangle (`oeis-a194697.R1.H1.R1.H3`)

We prove `OMA.R_oeis_a194697_R1_H1_R1.H3`: assuming that at stage `2 * h` (`h = 2^k`) the only
active vertices that can emit a free, non-crossing edge are the two extreme tips `(h, 2*h)` and
`(2*h, h)`, every active vertex at stage `4 * h` outside the strict middle region
`3*h < x + y ∧ 2*y - x < 3*h ∧ 2*x - y < 3*h` that can emit a free, non-crossing edge must be
one of the two new extreme tips `(2*h, 4*h)` or `(4*h, 2*h)`.

The proof adapts the Pascal-front and shifted side-copy machinery (`NarrowCopy`) from the merged
A194443 proof (`proofs/oeis-a194443.R1.H1.lean`) to the identical `step narrowActive` automaton of
`OMA.S_oeis_a194697`, and then resolves the three exterior regions:
1. Lower region `x + y ≤ 3*h`: every active vertex with `3*h - 1 ≤ x + y ≤ 3*h` is already
   occupied at stage `2*h` (from full Pascal row `2^k - 1`), so an induction from `2*h` to `4*h`
   shows no new active vertex with `x + y ≤ 3*h` is created; any old active tip would violate the
   stage-`2*h` hypothesis or have degree at least two at stage `4*h`.
2. Upper side `2*y - x ≥ 3*h`: shifting by `(h, 2*h)` via `Same h (2*h)` shows boundary wall
   vertices (`-1 ≤ sl p0 ≤ 0`) already have degree at least two at stage `4*h` (including
   `(3*h, 3*h)` by swap symmetry), while strict interior vertices (`sl p0 ≤ -2`) reflect an offer
   back to stage `2*h`, forcing `p = (2*h, 4*h)`.
3. Right side `2*x - y ≥ 3*h`: immediate from the upper side by swap symmetry `mirror_at`.
-/

open OMA.S_oeis_a194697

namespace NarrowCopy

def Active (p : Point) : Prop :=
  p ≠ (0, 0) ∧ p.1 ≤ 2*p.2 ∧ p.2 ≤ 2*p.1

lemma active_iff_narrowActive (p : Point) : Active p ↔ narrowActive p = true := by
  simp [Active, narrowActive]

def Turn (u v w : Point) : Prop :=
  ∃ d ∈ branchDirs (v.1-u.1, v.2-u.2), w = (v.1+d.1, v.2+d.2)

def Proposes (S : Finset Edge) (v w : Point) : Prop :=
  Active v ∧ ∃ u, neighbors S v = {u} ∧ Turn u v w

def rawCandidates (S : Finset Edge) : Finset Edge :=
  OMA.S_oeis_a194697.rawCandidates narrowActive S

def freeCandidates (S : Finset Edge) : Finset Edge :=
  (rawCandidates S).filter fun e =>
    e ∉ S ∧ ¬ (isDiag e = true ∧ oppDiag e ∈ S)

def addedEdges (S : Finset Edge) : Finset Edge :=
  OMA.S_oeis_a194697.addedEdges narrowActive S

def step (S : Finset Edge) : Finset Edge :=
  OMA.S_oeis_a194697.step narrowActive S

def seed : Finset Edge := narrowSeed

def structureAt : ℕ → Finset Edge
  | 0 => ∅
  | 1 => seed
  | n + 2 => step (structureAt (n + 1))

lemma structureAt_eq_iter (n : ℕ) (hn : 1 ≤ n) :
    structureAt n = (OMA.S_oeis_a194697.step narrowActive)^[n - 1] narrowSeed := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    change OMA.S_oeis_a194697.step narrowActive (structureAt (m + 1)) =
      (OMA.S_oeis_a194697.step narrowActive)^[m + 1] narrowSeed
    rw [ih, Function.iterate_succ_apply']

lemma edgeCases (u v : Point) : mkEdge u v = (u,v) ∨ mkEdge u v = (v,u) := by
  unfold mkEdge
  split <;> simp

lemma nbr_iff {S : Finset Edge} {p q : Point} :
    q ∈ neighbors S p ↔ (p,q) ∈ S ∨ (q,p) ∈ S :=
  OMA.R_oeis_a194697_R1.incident S p q

lemma nbr_mk {S : Finset Edge} {p q : Point} (he : mkEdge p q ∈ S) :
    q ∈ neighbors S p ∧ p ∈ neighbors S q := by
  rw [nbr_iff, nbr_iff]
  rcases edgeCases p q with h|h <;> rw [h] at he <;> tauto

lemma touches {p q v w : Point}
    (h : (p,q) = mkEdge v w ∨ (q,p) = mkEdge v w) :
    (p = v ∧ q = w) ∨ (p = w ∧ q = v) := by
  rcases edgeCases v w with he|he <;> rw [he] at h <;> simp only [Prod.mk.injEq] at h <;> tauto

lemma raw_iff {S : Finset Edge} {e : Edge} :
    e ∈ rawCandidates S ↔ ∃ v w, e = mkEdge v w ∧ Proposes S v w := by
  rw [rawCandidates, OMA.R_oeis_a194697_R1.raw]
  constructor
  · rintro ⟨v, u, w, ha, hu, hd, rfl⟩
    refine ⟨v, w, rfl, (active_iff_narrowActive v).mpr ha, u, hu,
      (w.1 - v.1, w.2 - v.2), hd, ?_⟩
    ext <;> simp
  · rintro ⟨v, w, rfl, ha, u, hu, d, hd, rfl⟩
    refine ⟨v, u, (v.1 + d.1, v.2 + d.2), (active_iff_narrowActive v).mp ha, hu, ?_, rfl⟩
    simpa using hd

lemma raw_of_added {S : Finset Edge} {e : Edge} (h : e ∈ addedEdges S) :
    e ∈ rawCandidates S :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1

lemma add_good {S : Finset Edge} {e : Edge} (hr : e ∈ rawCandidates S)
    (h₀ : e ∉ S) (h₁ : isDiag e = true → oppDiag e ∉ S)
    (h₂ : isDiag e = true → oppDiag e ∉ rawCandidates S) : e ∈ addedEdges S := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr, h₀, ?_⟩, ?_⟩
  · exact fun h => h₁ h.1 h.2
  · exact fun h => h₂ h.1 (Finset.mem_filter.mp h.2).1

lemma stage_mono : Monotone structureAt := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => exact Finset.empty_subset _
  | succ n => exact Finset.subset_union_left

def DStep (u v : Point) : Prop :=
  (v.1 = u.1+1 ∨ v.1 = u.1-1) ∧ (v.2 = u.2+1 ∨ v.2 = u.2-1)

def AStep (u v : Point) : Prop :=
  (v.1 = u.1 ∧ (v.2 = u.2+1 ∨ v.2 = u.2-1)) ∨
  (v.2 = u.2 ∧ (v.1 = u.1+1 ∨ v.1 = u.1-1))

-- A path ending in a diagonal has odd length, one ending on an axis
-- even length. Each lost unit of forward speed costs at least two in x+y.
def AtTime (n : ℕ) (u v : Point) : Prop :=
  (DStep u v ∧ ∃ t : ℤ, 2*t+1 ≤ n ∧ v.1 ≤ 2*t+1 ∧ v.2 ≤ 2*t+1 ∧
    (v.1+v.2 = 3*t+2 ∨ v.1+v.2 ≤ 3*t)) ∨
  (AStep u v ∧ ∃ t : ℤ, 2*t ≤ n ∧ v.1 ≤ 2*t ∧ v.2 ≤ 2*t ∧
    (v.1+v.2 = 3*t ∨ v.1+v.2 ≤ 3*t-2))

lemma at_mono {n : ℕ} {u v : Point} (h : AtTime n u v) : AtTime (n+1) u v := by
  rcases h with ⟨d,t,ht,hv⟩|⟨a,t,ht,hv⟩
  · exact .inl ⟨d,t,by omega,hv⟩
  · exact .inr ⟨a,t,by omega,hv⟩

lemma bounds {n : ℕ} {u v : Point} (h : AtTime n u v) :
    v.1 ≤ n ∧ v.2 ≤ n ∧ 2*(v.1+v.2) ≤ 3*(n:ℤ)+1 := by
  rcases h with ⟨_,t,ht,hx,hy,hs⟩|⟨_,t,ht,hx,hy,hs⟩ <;> omega

lemma diagonal_turn {u v w : Point} (hd : DStep u v) (h : Turn u v w) :
    AStep v w := by
  obtain ⟨d, hd', rfl⟩ := h
  unfold DStep at hd
  have h₁ : v.1-u.1 ≠ 0 := by omega
  have h₂ : v.2-u.2 ≠ 0 := by omega
  simp [branchDirs, h₁, h₂] at hd'
  rcases hd' with rfl|rfl <;> simp only [AStep] <;> omega

lemma axial_turn {u v w : Point} (ha : AStep u v) (h : Turn u v w) :
    DStep v w := by
  obtain ⟨d, hd, rfl⟩ := h
  rcases ha with ⟨hx,hy⟩|⟨hy,hx⟩
  · simp [branchDirs, hx] at hd
    rcases hd with rfl|rfl <;> unfold DStep <;> constructor <;> first | exact .inl rfl | omega
  · have h₁ : v.1-u.1 ≠ 0 := by omega
    simp [branchDirs, h₁, hy] at hd
    rcases hd with rfl|rfl <;> unfold DStep <;> constructor <;> first | exact .inl rfl | omega

lemma at_next {n : ℕ} {u v w : Point} (ht : AtTime n u v) (h : Turn u v w) :
    AtTime (n+1) v w := by
  rcases ht with ⟨d,t,h₁,h₂,h₃,h₄⟩|⟨a,t,h₁,h₂,h₃,h₄⟩
  · have H := diagonal_turn d h
    refine .inr ⟨H,t+1,?_⟩
    unfold AStep at H
    omega
  · have H := axial_turn a h
    refine .inl ⟨H,t,?_⟩
    unfold DStep at H
    omega

lemma startTime : AtTime 1 (0,0) (1,1) := by
  exact .inl ⟨by unfold DStep; decide, 0, by norm_num⟩

lemma tip_time {p q : Point} (hp : p ≠ (0,0)) (n : ℕ)
    (h : neighbors (structureAt n) p = {q}) : AtTime n q p := by
  have hm : q ∈ neighbors (structureAt n) p := by rw [h]; simp
  induction n using Nat.twoStepInduction generalizing p q with
  | zero => simp [nbr_iff, structureAt] at hm
  | one =>
    simp [nbr_iff, structureAt, seed, narrowSeed, mkEdge, hp] at hm
    obtain ⟨rfl,rfl⟩ := hm
    exact startTime
  | more n _ ih =>
    by_cases hq : q ∈ neighbors (structureAt (n+1)) p
    · have he : neighbors (structureAt (n+1)) p = {q} := by
        refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hq)
        intro z hz
        rw [← h, nbr_iff]
        exact (nbr_iff.mp hz).imp (fun h₀ => stage_mono (Nat.le_succ _) h₀) (fun h₀ => stage_mono (Nat.le_succ _) h₀)
      exact at_mono (ih hp he hq)
    · have hn : (p,q) ∈ addedEdges (structureAt (n+1)) ∨
          (q,p) ∈ addedEdges (structureAt (n+1)) := by
        rw [nbr_iff] at hq hm
        rw [structureAt, step, OMA.S_oeis_a194697.step, Finset.mem_union, Finset.mem_union] at hm
        tauto
      have hex : ∃ v w, ((p,q) = mkEdge v w ∨ (q,p) = mkEdge v w) ∧
          Proposes (structureAt (n+1)) v w := by
        rcases hn with he|he
        · obtain ⟨v,w,hmk,hp'⟩ := raw_iff.mp (raw_of_added he)
          exact ⟨v,w,.inl hmk,hp'⟩
        · obtain ⟨v,w,hmk,hp'⟩ := raw_iff.mp (raw_of_added he)
          exact ⟨v,w,.inr hmk,hp'⟩
      obtain ⟨v,w,hvw,ha,u,hu,ht⟩ := hex
      have u_mem : u ∈ neighbors (structureAt (n+1)) v := by rw [hu]; simp
      rcases touches hvw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have um : u ∈ neighbors (structureAt (n+2)) p :=
          nbr_iff.mpr ((nbr_iff.mp u_mem).imp (fun h₀ => stage_mono (Nat.le_succ _) h₀) (fun h₀ => stage_mono (Nat.le_succ _) h₀))
        rw [h, Finset.mem_singleton] at um
        exact (hq (um ▸ u_mem)).elim
      · exact at_next (ih ha.1 hu u_mem) ht

-- All edges have a source in the wedge and a finite directed history.
def Origin (n : ℕ) (u v : Point) : Prop :=
  (Active u ∨ (u = (0,0) ∧ v = (1,1))) ∧ u.1 < n ∧ u.2 < n ∧
  2*(u.1+u.2) ≤ 3*(n:ℤ)-2 ∧ AtTime n u v

lemma propose_time {n : ℕ} {u v : Point} (h : Proposes (structureAt n) u v) :
    Origin (n+1) u v := by
  obtain ⟨ha,w,hw,ht⟩ := h
  have hc := tip_time ha.1 n hw
  have hb := bounds hc
  exact ⟨.inl ha, by omega, by omega, by omega, at_next hc ht⟩

lemma origin_of_mem (n : ℕ) {e : Edge} (he : e ∈ structureAt n) :
    ∃ u v, e = mkEdge u v ∧ Origin n u v := by
  induction n using Nat.twoStepInduction with
  | zero => simp [structureAt] at he
  | one =>
    have he' : e = mkEdge (0,0) (1,1) := Finset.mem_singleton.mp he
    exact ⟨_,_,he', .inr ⟨rfl,rfl⟩, by norm_num, by norm_num, by norm_num, startTime⟩
  | more n _ ih =>
    rw [structureAt, step, OMA.S_oeis_a194697.step, Finset.mem_union] at he
    rcases he with he|he
    · obtain ⟨u,v,h₀,h₁,h₂,h₃,h₄,ht⟩ := ih he
      exact ⟨u,v,h₀,h₁,by omega,by omega,by omega,at_mono ht⟩
    · obtain ⟨u,v,he',hc⟩ := raw_iff.mp (raw_of_added he)
      exact ⟨u,v,he',propose_time hc⟩

lemma nbr_origin {n : ℕ} {p q : Point} (h : q ∈ neighbors (structureAt n) p) :
    Origin n p q ∨ Origin n q p := by
  rcases nbr_iff.mp h with he|he
  · obtain ⟨u,v,h₀,hv⟩ := origin_of_mem n he
    rcases touches (.inl h₀) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl hv
    · exact .inr hv
  · obtain ⟨u,v,h₀,hv⟩ := origin_of_mem n he
    rcases touches (.inr h₀) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl hv
    · exact .inr hv

lemma point_bound {n : ℕ} {p q : Point} (h : q ∈ neighbors (structureAt n) p) :
    2*(p.1+p.2) ≤ 3*(n:ℤ)+1 := by
  rcases nbr_origin h with h'|h'
  · have := h'.2.2.2.1
    omega
  · exact (bounds h'.2.2.2.2).2.2

def front (t : ℕ) (i : ℤ) : Point := (t+i, 2*(t:ℤ)-i)
def apex (t : ℕ) (i : ℤ) : Point := (t+i+1, 2*(t:ℤ)-i+1)

-- At time zero use a virtual exposed seed.
def Hot (t : ℕ) (i : ℤ) : Prop :=
  if t = 0 then i = 0
  else Active (front t i) ∧ (neighbors (structureAt (2*t)) (front t i)).card = 1

lemma hot_bounds {t : ℕ} {i : ℤ} (h : Hot t i) : 0 ≤ i ∧ i ≤ (t:ℤ) := by
  unfold Hot at h
  split at h
  · omega
  · simp only [Active, front] at h
    omega

lemma hot_apex {t : ℕ} {i : ℤ} (h : Hot t i) : Active (apex t i) := by
  have := hot_bounds h
  simp only [Active,apex,Ne,Prod.mk.injEq]
  omega

lemma far_proposal {p q : Point} {n : ℕ} (hn : n ≠ 0)
    (hs : 3*(n:ℤ)+1 < 2*(p.1+p.2)) (h : q ∈ neighbors (structureAt (n+1)) p) :
    Proposes (structureAt n) q p := by
  have h₀ : q ∉ neighbors (structureAt n) p := fun hm => by
    have := point_bound hm
    omega
  have he : (p,q) ∈ addedEdges (structureAt n) ∨ (q,p) ∈ addedEdges (structureAt n) := by
    rw [nbr_iff] at h h₀
    have hn' : structureAt (n+1) = structureAt n ∪ addedEdges (structureAt n) := by
      cases n with
      | zero => contradiction
      | succ n => rfl
    rw [hn', Finset.mem_union, Finset.mem_union] at h
    tauto
  have hex : ∃ v w, ((p,q) = mkEdge v w ∨ (q,p) = mkEdge v w) ∧
      Proposes (structureAt n) v w := by
    rcases he with he|he
    · obtain ⟨v,w,hmk,hp⟩ := raw_iff.mp (raw_of_added he)
      exact ⟨v,w,.inl hmk,hp⟩
    · obtain ⟨v,w,hmk,hp⟩ := raw_iff.mp (raw_of_added he)
      exact ⟨v,w,.inr hmk,hp⟩
  obtain ⟨v,w,hvw,ha⟩ := hex
  rcases touches hvw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have := (propose_time ha).2.2.2.1
    omega
  · exact ha

lemma front_in {p q : Point} {t : ℕ} (hs : p.1 + p.2 = 3*(t:ℤ))
    (h : q ∈ neighbors (structureAt (2*t)) p) :
    (p.1 = q.1+1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.2 = q.2+1) := by
  rcases nbr_origin h with ⟨_,_,_,hu,_⟩|⟨_,_,_,hv,ht⟩
  · omega
  · rcases ht with ⟨_,r,hr,_,_,hd⟩|⟨ha,_⟩
    · omega
    · unfold AStep at ha
      omega

lemma front_turn {p q : Point}
    (h : (p.1 = q.1+1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.2 = q.2+1)) :
    Turn q p (p.1+1,p.2+1) := by
  refine ⟨(1,1),?_,rfl⟩
  rcases h with ⟨hx,hy⟩|⟨hx,hy⟩ <;> simp [branchDirs,hx,hy]

lemma hot_proposal {t : ℕ} {i : ℤ} (ht : t ≠ 0) (h : Hot t i) :
    Proposes (structureAt (2*t)) (front t i) (apex t i) := by
  rw [Hot, if_neg ht] at h
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h.2
  have hm : u ∈ neighbors (structureAt (2*t)) (front t i) := by rw [hu]; simp
  exact ⟨h.1, u, hu, front_turn (front_in (by simp only [front]; omega) hm)⟩

lemma off_front {n : ℕ} {p q : Point} (hs : 3*(n:ℤ)+1 < 2*(p.1+p.2)) :
    mkEdge q p ∉ structureAt n := by
  intro he
  have := point_bound (nbr_mk he).2
  omega

lemma no_cross_far {n : ℕ} {p q : Point}
    (hp : 3*(n:ℤ)+1 < 2*(p.1+p.2)) (hq : 3*(n:ℤ)+1 < 2*(q.1+q.2)) :
    mkEdge p q ∉ rawCandidates (structureAt n) := by
  intro he
  obtain ⟨v,w,he',h⟩ := raw_iff.mp he
  have hs := (propose_time h).2.2.2.1
  have h' : (p,q) = mkEdge v w ∨ (q,p) = mkEdge v w := by
    rw [← he']
    rcases edgeCases p q with h₀|h₀ <;> simp [h₀]
  rcases touches h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

lemma newly {n : ℕ} {e : Edge} (hn : n ≠ 0) (h : e ∈ addedEdges (structureAt n)) :
    e ∈ structureAt (n+1) := by
  cases n with
  | zero => contradiction
  | succ n => exact Finset.mem_union_right _ h

lemma opp_ne (x y : ℤ) :
    oppDiag (mkEdge (x,y) (x+1,y+1)) = mkEdge (x,y+1) (x+1,y) := by
  have hm : mkEdge (x,y) (x+1,y+1) = ((x,y),(x+1,y+1)) := by
    simp [mkEdge]
  rw [hm]
  rfl

lemma hot_edge {t : ℕ} {i : ℤ} (h : Hot t i) :
    mkEdge (front t i) (apex t i) ∈ structureAt (2*t+1) := by
  by_cases ht : t = 0
  · simp [Hot,ht] at h
    subst t i
    exact Finset.mem_singleton_self _
  apply newly (by omega)
  apply add_good (raw_iff.mpr ⟨_,_,rfl,hot_proposal ht h⟩)
  · apply off_front
    simp only [apex]
    omega
  · intro _
    unfold front apex
    rw [opp_ne]
    apply off_front
    dsimp
    omega
  · intro _
    unfold front apex
    rw [opp_ne]
    apply no_cross_far <;> dsimp <;> omega

lemma odd_front {t : ℕ} {p q : Point} (hs : p.1+p.2 = 3*(t:ℤ)+2)
    (h : q ∈ neighbors (structureAt (2*t+1)) p) :
    ∃ i, p = apex t i ∧ q = front t i ∧ Hot t i := by
  by_cases ht : t = 0
  · subst t
    simp [nbr_iff, structureAt, seed, narrowSeed, mkEdge] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · norm_num at hs
    · exact ⟨0,by norm_num [apex],by norm_num [front],by simp [Hot]⟩
  have ha := far_proposal (n:=2*t) (by omega) (by omega) h
  have ⟨_,_,_,hq,htime⟩ := propose_time ha
  have hd : p.1 = q.1+1 ∧ p.2 = q.2+1 := by
    rcases htime with ⟨hD,_⟩|⟨hA,_⟩
    · unfold DStep at hD
      omega
    · unfold AStep at hA
      omega
  have he : q = front t (q.1 - t) := by ext <;> simp only [front] <;> omega
  refine ⟨q.1-t, by ext <;> simp only [apex] <;> omega, he, ?_⟩
  rw [Hot, if_neg ht, ← he]
  obtain ⟨ha', u, hu, -⟩ := ha
  exact ⟨ha',Finset.card_eq_one.mpr ⟨_,hu⟩⟩

lemma apex_neighbors {t : ℕ} {i : ℤ} (h : Hot t i) :
    neighbors (structureAt (2*t+1)) (apex t i) = {front t i} := by
  refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr (nbr_mk (hot_edge h)).2)
  intro q hq
  obtain ⟨j, hj, rfl, _⟩ := odd_front (by simp only [apex]; omega) hq
  have : i = j := by
    simp only [apex,Prod.mk.injEq] at hj
    omega
  simp [this]

lemma apex_sends {t : ℕ} {i : ℤ} {p : Point} (h : Hot t i)
    (ht : p = ((apex t i).1+1, (apex t i).2) ∨ p = ((apex t i).1, (apex t i).2+1)) :
    apex t i ∈ neighbors (structureAt (2*(t+1))) p := by
  have hr : Proposes (structureAt (2*t+1)) (apex t i) p := by
    refine ⟨hot_apex h, front t i, apex_neighbors h, ?_⟩
    rcases ht with rfl|rfl
    · exact ⟨(1,0), by simp [branchDirs,apex,front],by simp⟩
    · exact ⟨(0,1), by simp [branchDirs,apex,front],by simp⟩
  have hfalse : isDiag (mkEdge (apex t i) p) ≠ true := by
    rcases edgeCases (apex t i) p with h'|h' <;>
      rw [h'] <;> rcases ht with rfl|rfl <;> simp [isDiag]
  rw [show 2*(t+1) = 2*t+1+1 by omega]
  apply (nbr_mk (p:=apex t i) (q:=p) ?_).2
  apply newly (by omega)
  apply add_good (raw_iff.mpr ⟨_,_,rfl,hr⟩) _ (fun hd => (hfalse hd).elim)
    (fun hd => (hfalse hd).elim)
  apply off_front
  rcases ht with rfl|rfl <;> simp only [apex] <;> omega

lemma even_front (t : ℕ) (i : ℤ) (q : Point) :
    q ∈ neighbors (structureAt (2*(t+1))) (front (t+1) i) ↔
      (q = apex t (i-1) ∧ Hot t (i-1)) ∨ (q = apex t i ∧ Hot t i) := by
  constructor
  · intro h
    have hp := front_in (by simp only [front]; omega) h
    have hh : q ∈ neighbors (structureAt (2*t+1+1)) (front (t+1) i) := by
      rwa [show 2*t+1+1 = 2*(t+1) by omega]
    have hc := far_proposal (n:=2*t+1) (by omega) (by simp only [front]; omega) hh
    obtain ⟨_, u, hu, -⟩ := hc
    have hm : u ∈ neighbors (structureAt (2*t+1)) q := by rw [hu]; simp
    have hq : q.1+q.2 = 3*(t:ℤ)+2 := by
      simp only [front] at hp
      omega
    obtain ⟨j, rfl, _, hj⟩ := odd_front hq hm
    simp only [apex, front] at hp
    rcases hp with hp|hp
    · have he : j = i-1 := by omega
      exact .inl ⟨by rw [he], he ▸ hj⟩
    · have he : j = i := by omega
      exact .inr ⟨by rw [he], he ▸ hj⟩
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · exact apex_sends h (.inl (by ext <;> simp only [apex,front] <;> omega))
    · exact apex_sends h (.inr (by ext <;> simp only [apex,front] <;> omega))

lemma apex_ne (t : ℕ) (i : ℤ) : apex t (i-1) ≠ apex t i := by
  simp only [Ne,apex,Prod.mk.injEq]
  omega

lemma west {t : ℕ} {i : ℤ} (hl : Hot t (i-1)) (hr : ¬Hot t i) :
    neighbors (structureAt (2*(t+1))) (front (t+1) i) = {apex t (i-1)} := by
  ext q
  simp [even_front,hl,hr]

lemma south {t : ℕ} {i : ℤ} (hl : ¬Hot t (i-1)) (hr : Hot t i) :
    neighbors (structureAt (2*(t+1))) (front (t+1) i) = {apex t i} := by
  ext q
  simp [even_front,hl,hr]

lemma hot_succ (t : ℕ) (i : ℤ) : Hot (t+1) i ↔ (Hot t (i-1) ↔ ¬Hot t i) := by
  rw [Hot, if_neg (Nat.succ_ne_zero t)]
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨u,hu⟩ := Finset.card_eq_one.mp h
    constructor
    · intro hl hr
      have he : apex t (i-1) ∈ neighbors (structureAt (2*(t+1))) (front (t+1) i) :=
        (even_front t i _).mpr (.inl ⟨rfl, hl⟩)
      have hn : apex t i ∈ neighbors (structureAt (2*(t+1))) (front (t+1) i) :=
        (even_front t i _).mpr (.inr ⟨rfl, hr⟩)
      rw [hu, Finset.mem_singleton] at he hn
      exact apex_ne t i (he.trans hn.symm)
    · intro hr
      have hm : u ∈ neighbors (structureAt (2*(t+1))) (front (t+1) i) := by rw [hu]; simp
      simp [even_front,hr] at hm
      exact hm.2
  · intro hx
    by_cases hr : Hot t i
    · have hl : ¬ Hot t (i-1) := fun h => hx.mp h hr
      have := hot_bounds hr
      refine ⟨?_, Finset.card_eq_one.mpr ⟨_,south hl hr⟩⟩
      simp only [Active,Ne,front,Prod.mk.injEq]
      omega
    · have hl := hx.mpr hr
      have := hot_bounds hl
      refine ⟨?_, Finset.card_eq_one.mpr ⟨_,west hl hr⟩⟩
      simp only [Active,Ne,front,Prod.mk.injEq]
      omega

-- Two applications of Pascal's recurrence cancel the middle term.
lemma hot_two (t : ℕ) (i : ℤ) : Hot (t+2) i ↔ (Hot t (i-2) ↔ ¬ Hot t i) := by
  rw [hot_succ,hot_succ,hot_succ,show i-1-1 = i-2 by omega]
  tauto

lemma hot_double (t : ℕ) (i : ℤ) : Hot (2*t) (2*i) ↔ Hot t i := by
  induction t generalizing i with
  | zero => simp [Hot]
  | succ t ih =>
    rw [show 2*(t+1) = 2*t+2 by omega, hot_two, show 2*i-2 = 2*(i-1) by omega,
      ih,ih, hot_succ]

lemma cold_odd (t : ℕ) (i : ℤ) : ¬ Hot (2*t) (2*i+1) := by
  induction t generalizing i with
  | zero =>
    simp only [Hot, mul_zero, if_true]
    omega
  | succ t ih =>
    rw [show 2*(t+1) = 2*t+2 by omega, hot_two, show 2*i+1-2 = 2*(i-1)+1 by omega]
    simp [ih]

lemma hot_odd_odd (t : ℕ) (i : ℤ) : Hot (2*t+1) (2*i+1) ↔ Hot t i := by
  rw [hot_succ,show 2*i+1-1 = 2*i by omega,hot_double]
  simp [cold_odd]

lemma hot_left (t : ℕ) : Hot t 0 := by
  induction t with
  | zero => simp [Hot]
  | succ t ih =>
    have hc : ¬Hot t (0-1) := fun h => by have := hot_bounds h; omega
    rw [hot_succ]
    tauto

lemma hot_right (t : ℕ) : Hot t t := by
  induction t with
  | zero => simp [Hot]
  | succ t ih =>
    have hc : ¬Hot t (↑(t+1:ℕ)) := fun h => by have := hot_bounds h; omega
    rw [hot_succ,show (↑(t+1:ℕ):ℤ)-1 = t by omega]
    simp only [hc,ih,not_false_eq_true]

-- The other diagonal starts one unit behind the leading line.
-- It cannot be proposed there, by the two-unit gap for axial steps.
lemma no_opposite (t : ℕ) (x y : ℤ) (hs : x+y+1 = 3*(t:ℤ)) :
    mkEdge (x,y) (x+1,y+1) ∉ rawCandidates (structureAt (2*t)) := by
  intro h
  obtain ⟨v,w,hvw,hp⟩ := raw_iff.mp h
  have hh : ((x,y),(x+1,y+1)) = mkEdge v w := by
    have : mkEdge (x,y) (x+1,y+1) = ((x,y),(x+1,y+1)) := by simp [mkEdge]
    exact this.symm.trans hvw
  rcases touches (.inl hh) with ⟨hv,hw⟩|⟨hw,hv⟩
  · subst v w
    obtain ⟨ha,u,hu,ht⟩ := hp
    rcases tip_time ha.1 _ hu with ⟨hd,_⟩|⟨_,r,hr,_,_,h₀⟩
    · have := diagonal_turn hd ht
      simp only [AStep] at this
      omega
    · dsimp at h₀
      omega
  · subst v
    have := (propose_time hp).2.2.2.1
    dsimp at this
    omega

lemma slash_birth {t : ℕ} {x y : ℤ} (ht : t ≠ 0) (hs : x+y+1 = 3*(t:ℤ))
    (hp : Proposes (structureAt (2*t)) (x,y+1) (x+1,y) ∨
        Proposes (structureAt (2*t)) (x+1,y) (x,y+1)) :
    ((x,y+1),(x+1,y)) ∈ structureAt (2*t+1) \ structureAt (2*t) := by
  have h₀ : ((x,y+1),(x+1,y)) ∉ structureAt (2*t) := by
    intro h
    have hm : (x+1,y) ∈ neighbors (structureAt (2*t)) (x,y+1) := nbr_iff.mpr (.inl h)
    have := front_in (by dsimp; omega) hm
    dsimp at this
    omega
  refine Finset.mem_sdiff.mpr ⟨newly (by omega) (add_good ?_ h₀ ?_ ?_), h₀⟩
  · apply raw_iff.mpr
    rcases hp with hp|hp
    · exact ⟨_,_,by simp [mkEdge], hp⟩
    · exact ⟨_,_,by simp [mkEdge], hp⟩
  · intro _
    change mkEdge (x,y) (x+1,y+1) ∉ structureAt (2*t)
    apply off_front
    dsimp
    omega
  · exact fun _ => no_opposite t x y hs

lemma hot_active {t : ℕ} {i : ℤ} (h : Hot (t+1) i) : Active (front (t+1) i) := by
  rw [Hot, if_neg (Nat.succ_ne_zero t)] at h
  exact h.1

-- A unique arrival from the west gives the southeast diagonal.
lemma fire_west {t : ℕ} {i x y : ℤ} (hl : Hot t (i-1)) (hr : ¬Hot t i)
    (h : front (t+1) i = (x,y+1)) :
    ((x,y+1),(x+1,y)) ∈ structureAt (2*(t+1)+1) \ structureAt (2*(t+1)) := by
  have he := west hl hr
  have ha := hot_active ((hot_succ t i).mpr (by tauto))
  rw [h] at he ha
  simp only [front,Prod.mk.injEq] at h
  apply slash_birth (Nat.succ_ne_zero _) (by omega)
  refine .inl ⟨ha,_,he,(1,-1),?_,by ext <;> simp⟩
  have hx : x - (apex t (i-1)).1 = 1 := by simp only [apex]; omega
  have hy : y+1 - (apex t (i-1)).2 = 0 := by simp only [apex]; omega
  simp [branchDirs, hx, hy]

def liftP (a : ℕ) (p : Point) : Point := (p.1+a,p.2+2*(a:ℤ))

lemma lift_inj (a : ℕ) : Function.Injective (liftP a) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simpa [liftP] using h

lemma lift_surj (a : ℕ) : Function.Surjective (liftP a) := by
  intro p
  exact ⟨(p.1-a,p.2-2*(a:ℤ)),by ext <;> simp [liftP]⟩

def sl (p : Point) : ℤ := p.1-2*p.2

def Tip (n : ℕ) (p q : Point) : Prop :=
  Active p ∧ neighbors (structureAt n) p = {q}

def Row (a h : ℕ) : Prop := ∀ t : ℕ, t < h → Hot (a+t) t

lemma local_row (h : ℕ) : Row 0 h := by
  intro t _
  simpa using hot_right t

lemma dyadic_row (k : ℕ) : Row (2^k) (2^k) := by
  induction k with
  | zero =>
    intro t ht
    rw [pow_zero] at ht
    have : t = 0 := by omega
    subst t
    simpa using hot_left 1
  | succ k ih =>
    intro t ht
    rw [pow_succ] at ht ⊢
    have hw := ih (t/2) (by omega)
    by_cases he : t%2 = 0
    · rw [show 2^k*2+t = 2*(2^k+t/2) by omega,show (t:ℤ) = 2*↑(t/2:ℕ) by omega]
      exact (hot_double _ _).mpr hw
    · rw [show 2^k*2+t = 2*(2^k+t/2)+1 by omega,show (t:ℤ) = 2*↑(t/2:ℕ)+1 by omega]
      exact (hot_odd_odd _ _).mpr hw

lemma wall_front (a t : ℕ) :
    liftP a (2*(t:ℤ),t) = front (a+t) t := by
  ext <;> simp only [liftP,front] <;> omega

lemma wall_apex (a t : ℕ) :
    liftP a (2*(t:ℤ)+1,(t:ℤ)+1) = apex (a+t) t := by
  ext <;> simp only [liftP,apex] <;> omega

lemma wall_west {a h : ℕ} (hr : Row a h) (t : ℕ) (ht : 0 < t) (hm : t < h) :
    Hot (a+t-1) ((t:ℤ)-1) ∧ ¬Hot (a+t-1) t := by
  have hw := hr (t-1) (by omega)
  rw [show a+(t-1) = a+t-1 by omega, show (↑(t-1:ℕ):ℤ) = t-1 by omega] at hw
  have hx := hr t hm
  rw [show a+t = (a+t-1)+1 by omega,hot_succ] at hx
  exact ⟨hw,hx.mp hw⟩

lemma wall_neighbor {a h : ℕ} (hr : Row a h) (t : ℕ) (ht : 0 < t) (hm : t < h) :
    neighbors (structureAt (2*(a+t))) (liftP a (2*(t:ℤ),t)) =
      {liftP a (2*(t:ℤ)-1,t)} := by
  have ⟨hl,hx⟩ := wall_west hr t ht hm
  have he := west hl hx
  rw [show a+t-1+1 = a+t by omega] at he
  rw [wall_front,he]
  congr 1
  ext <;> simp only [apex,liftP] <;> omega

lemma lower_time {n : ℕ} {p q : Point} (h : Tip n p q) :
    2*(p.1+p.2) ≤ 3*(n:ℤ)+1 :=
  point_bound (q:=q) (by rw [h.2]; simp)

lemma nbr_le {n m : ℕ} {p q : Point} (hn : n ≤ m) (hm : q ∈ neighbors (structureAt n) p) :
    q ∈ neighbors (structureAt m) p :=
  nbr_iff.mpr ((nbr_iff.mp hm).imp (fun h => stage_mono hn h) (fun h => stage_mono hn h))

lemma spent {n m : ℕ} {p q z : Point} (h : Tip n p q)
    (h₁ : (neighbors (structureAt m) p).card = 1)
    (hz : z ∈ neighbors (structureAt (m+1)) p)
    (hs : 3*(m:ℤ)+1 < 2*(z.1+z.2)) : n ≤ m := by
  by_contra! hlt
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp h₁
  have hm : u ∈ neighbors (structureAt m) p := by rw [hu]; simp
  have hp := nbr_le (show m ≤ n by omega) hm
  have hq := nbr_le (show m+1 ≤ n by omega) hz
  rw [h.2, Finset.mem_singleton] at hp hq
  have hh := point_bound (p:=u) (q:=p) (n:=m) (nbr_iff.mpr (nbr_iff.mp hm).symm)
  subst u z
  omega

lemma front_deadline {m n : ℕ} {i : ℤ} {q : Point}
    (hh : Hot m i) (hm : m ≠ 0) (hp : Tip n (front m i) q) : n = 2*m := by
  have hr := (nbr_mk (hot_edge hh)).1
  have hs := lower_time hp
  rw [Hot, if_neg hm] at hh
  have hl := spent hp hh.2 hr (by simp only [apex]; omega)
  simp only [front] at hs
  omega

lemma apex_deadline {m n : ℕ} {i : ℤ} {q : Point}
    (hh : Hot m i) (hp : Tip n (apex m i) q) : n = 2*m+1 := by
  have hf := apex_sends (p:=((apex m i).1+1, (apex m i).2)) hh (.inl rfl)
  rw [show 2*(m+1) = 2*m+1+1 by omega] at hf
  have hc : (neighbors (structureAt (2*m+1)) (apex m i)).card = 1 :=
    Finset.card_eq_one.mpr ⟨_,apex_neighbors hh⟩
  have hl := spent hp hc (nbr_iff.mpr (nbr_iff.mp hf).symm) (by simp only [apex]; omega)
  have hs := lower_time hp
  simp only [apex] at hs
  omega

lemma lifted_front_tip {a h n t : ℕ} {u : Point}
    (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h) :
    Tip (2*a+n) (liftP a (2*(t:ℤ),t)) (liftP a u) ↔
      n = 2*t ∧ u = (2*(t:ℤ)-1,(t:ℤ)) := by
  rw [wall_front]
  constructor
  · intro hp
    have hs := lower_time hp
    simp only [front] at hs
    have ht : t < h := by omega
    have ha : a+t ≠ 0 := by
      intro he
      have h₀ := hp.1.1
      simp only [front,Ne,Prod.mk.injEq] at h₀
      omega
    have hx := front_deadline (hr t ht) ha hp
    have he := wall_neighbor hr t (by omega) ht
    rw [wall_front, ← hx, hp.2, Finset.singleton_inj] at he
    exact ⟨by omega, lift_inj a he⟩
  · rintro ⟨rfl,rfl⟩
    have he := wall_neighbor hr t (by omega) (by omega)
    rw [wall_front] at he
    rw [show 2*a+2*t = 2*(a+t) by omega]
    refine ⟨?_,he⟩
    have := hr t (by omega)
    rw [Hot, if_neg (by omega : a+t ≠ 0)] at this
    exact this.1

lemma lifted_apex_tip {a h n t : ℕ} {u : Point}
    (hr : Row a h) (hn : n < 2*h) :
    Tip (2*a+n) (liftP a (2*(t:ℤ)+1,(t:ℤ)+1)) (liftP a u) ↔
      n = 2*t+1 ∧ u = (2*(t:ℤ),(t:ℤ)) := by
  rw [wall_apex]
  constructor
  · intro hp
    have hs := lower_time hp
    simp only [apex] at hs
    have ht : t < h := by omega
    have hx := apex_deadline (hr t ht) hp
    have he := apex_neighbors (hr t ht)
    rw [← hx,hp.2,Finset.singleton_inj,←wall_front] at he
    exact ⟨by omega,lift_inj a he⟩
  · rintro ⟨rfl,rfl⟩
    rw [show 2*a+(2*t+1) = 2*(a+t)+1 by omega,wall_front]
    exact ⟨hot_apex (hr t (by omega)),apex_neighbors (hr t (by omega))⟩

-- Relations on endpoint pairs make reflection and translation transparent.
def Good (S : Finset Edge) : Prop := ∀ e ∈ S, e = mkEdge e.1 e.2

def Across (p q : Point) : Point := (p.1,q.2)

def Diag (p q : Point) : Prop := p.1 ≠ q.1 ∧ p.2 ≠ q.2

lemma edge_swap (p q : Point) : mkEdge p q = mkEdge q p := by
  by_cases h : p = q
  · rw [h]
  · unfold mkEdge
    have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
      by_contra! ht
      exact h (Prod.ext ht.1 ht.2)
    split <;> split <;> first | rfl | omega

lemma edge_eq {p q u v : Point} (h : mkEdge p q = mkEdge u v) :
    (p = u ∧ q = v) ∨ (p = v ∧ q = u) := by
  apply touches
  rw [← h]
  rcases edgeCases p q with h₀|h₀ <;> simp [h₀]

lemma good_mk (u v : Point) :
    mkEdge u v = mkEdge (mkEdge u v).1 (mkEdge u v).2 := by
  rcases edgeCases u v with h|h
  · nth_rw 2 [h]
    nth_rw 2 [h]
  · nth_rw 2 [h]
    nth_rw 2 [h]
    exact edge_swap _ _

lemma good_at (n : ℕ) : Good (structureAt n) := by
  intro e he
  obtain ⟨u,v,rfl,_⟩ := origin_of_mem _ he
  exact good_mk u v

lemma mem_iff {S : Finset Edge} (hg : Good S) {p q : Point} :
    mkEdge p q ∈ S ↔ q ∈ neighbors S p := by
  constructor
  · exact fun h => (nbr_mk h).1
  · intro h
    rcases nbr_iff.mp h with he|he
    · have hx : (p,q) = mkEdge p q := hg _ he
      rwa [← hx]
    · have hx : (q,p) = mkEdge q p := hg _ he
      rwa [edge_swap,← hx]

lemma raw_pair {S : Finset Edge} (p q : Point) :
    mkEdge p q ∈ rawCandidates S ↔ Proposes S p q ∨ Proposes S q p := by
  rw [raw_iff]
  constructor
  · rintro ⟨v,w,h,hp⟩
    rcases edge_eq h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl hp
    · exact .inr hp
  · rintro (hp|hp)
    · exact ⟨p,q,rfl,hp⟩
    · exact ⟨q,p,edge_swap p q,hp⟩

lemma diagonal_pair (p q : Point) : isDiag (mkEdge p q) = true ↔ Diag p q := by
  rcases edgeCases p q with h|h <;> rw [h] <;> simp [isDiag,Diag,ne_comm]

lemma opposite_pair (p q : Point) :
    oppDiag (mkEdge p q) = mkEdge (Across p q) (Across q p) := by
  rcases edgeCases p q with h|h <;> rw [h]
  · rfl
  · exact edge_swap _ _

lemma free_pair (S : Finset Edge) (p q : Point) :
    mkEdge p q ∈ freeCandidates S ↔ mkEdge p q ∈ rawCandidates S ∧ mkEdge p q ∉ S ∧
      ¬(Diag p q ∧ mkEdge (Across p q) (Across q p) ∈ S) := by
  rw [freeCandidates, Finset.mem_filter, diagonal_pair, opposite_pair]

lemma added_pair (S : Finset Edge) (p q : Point) :
    mkEdge p q ∈ addedEdges S ↔ mkEdge p q ∈ freeCandidates S ∧
      ¬(Diag p q ∧ mkEdge (Across p q) (Across q p) ∈ freeCandidates S) := by
  rw [addedEdges, OMA.S_oeis_a194697.addedEdges, Finset.mem_filter, diagonal_pair, opposite_pair]; rfl

lemma stage_union {n : ℕ} (hn : 0 < n) :
    structureAt (n+1) = structureAt n ∪ addedEdges (structureAt n) := by
  cases n with
  | zero => omega
  | succ => rfl

lemma diag_reverse {p q : Point} (hd : Diag p q) : Diag (Across p q) (Across q p) :=
  ⟨hd.1,Ne.symm hd.2⟩

lemma no_crossing {p q : Point} (hd : Diag p q) (n : ℕ)
    (he : mkEdge p q ∈ structureAt n) :
    mkEdge (Across p q) (Across q p) ∉ structureAt n := by
  intro ho
  induction n using Nat.twoStepInduction with
  | zero => simp [structureAt] at he
  | one =>
    simp only [structureAt, seed, narrowSeed, Finset.mem_singleton] at he ho
    rcases edge_eq he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Across, mkEdge] at ho
  | more n _ ih =>
    rw [stage_union (Nat.succ_pos _),Finset.mem_union,added_pair] at he ho
    rcases he with he|⟨hf,hn⟩
    · rcases ho with ho|⟨hg,_⟩
      · exact ih he ho
      · exact ((free_pair _ _ _).mp hg).2.2 ⟨diag_reverse hd,he⟩
    · rcases ho with ho|⟨hg,_⟩
      · exact ((free_pair _ _ _).mp hf).2.2 ⟨hd,ho⟩
      · exact hn ⟨hd,hg⟩

lemma unit_bound {n : ℕ} {p q : Point} (he : mkEdge p q ∈ structureAt n) :
    p.1 ≤ q.1+1 ∧ q.1 ≤ p.1+1 ∧ p.2 ≤ q.2+1 ∧ q.2 ≤ p.2+1 := by
  rcases nbr_origin (nbr_mk he).1 with h|h <;>
    rcases h.2.2.2.2 with ⟨hd,_⟩|⟨ha,_⟩
  all_goals first | (unfold DStep at hd; omega) | (unfold AStep at ha; omega)

lemma separated {a h n : ℕ} {p q : Point} (hr : Row a h) (hn : n ≤ 2*h)
    (hp : sl p ≤ -2) (hq : 0 < sl q) :
    mkEdge (liftP a p) (liftP a q) ∉ structureAt (2*a+n) := by
  intro hm
  have hu := unit_bound hm
  simp only [liftP] at hu
  unfold sl at hp hq
  have hx : q.1 = p.1+1 := by omega
  have hy : q.2 = p.2-1 := by omega
  have hv : p.2 ≤ 2*p.1 ∨ q.2 ≤ 2*q.1 := by
    rcases nbr_origin (nbr_mk hm).1 with hv|hv
    · left
      rcases hv.1 with hv|⟨hv,_⟩
      · have := hv.2.2
        simp only [liftP] at this
        omega
      · simp only [liftP,Prod.mk.injEq] at hv
        omega
    · right
      rcases hv.1 with hv|⟨hv,_⟩
      · have := hv.2.2
        simp only [liftP] at this
        omega
      · simp only [liftP,Prod.mk.injEq] at hv
        omega
  have hs := point_bound (nbr_mk hm).1
  simp only [liftP] at hs
  let t := q.2.toNat
  have ht : (t:ℤ) = q.2 := by dsimp [t]; omega
  have hl : 2*t+1 ≤ n := by omega
  have hh := hot_edge (hr t (by omega))
  have hd : Diag (liftP a p) (liftP a q) := by simp only [liftP,Diag]; omega
  have hb := no_crossing hd _ hm
  have he : Across (liftP a p) (liftP a q) = front (a+t) t := by
    ext <;> simp only [Across,liftP,front] <;> omega
  have hf : Across (liftP a q) (liftP a p) = apex (a+t) t := by
    ext <;> simp only [Across,liftP,apex] <;> omega
  rw [he,hf] at hb
  exact hb (stage_mono (by omega : 2*(a+t)+1 ≤ 2*a+n) hh)

lemma lift_zero (p : Point) : liftP 0 p = p := by simp [liftP]

lemma is_wall {p : Point} (hp : -1 ≤ sl p) (hq : sl p ≤ 0) (hy : p.2 ≤ 2*p.1) :
    (∃ t : ℕ, p = (2*(t:ℤ),(t:ℤ))) ∨ (∃ t : ℕ, p = (2*(t:ℤ)+1,(t:ℤ)+1)) := by
  unfold sl at hp hq
  by_cases he : p.1=2*p.2
  · exact .inl ⟨p.2.toNat,by ext <;> dsimp <;> omega⟩
  · exact .inr ⟨(p.2-1).toNat,by ext <;> dsimp <;> omega⟩

lemma wall_tip {a h n : ℕ} {p u : Point} (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h)
    (hp : -1 ≤ sl p) (hq : sl p ≤ 0) :
    Tip (2*a+n) (liftP a p) (liftP a u) ↔ Tip n p u := by
  by_cases hy : p.2 ≤ 2*p.1
  · rcases is_wall hp hq hy with ⟨t,rfl⟩|⟨t,rfl⟩
    · have he := lifted_front_tip (t:=t) (u:=u) (local_row h) hn hn'
      simp only [lift_zero,mul_zero,zero_add] at he
      exact (lifted_front_tip hr hn hn').trans he.symm
    · have he := lifted_apex_tip (t:=t) (u:=u) (local_row h) hn'
      simp only [lift_zero,mul_zero,zero_add] at he
      exact (lifted_apex_tip hr hn').trans he.symm
  · constructor
    · intro ht
      have := ht.1.2.2
      simp only [liftP] at this
      omega
    · exact fun ht => (hy ht.1.2.2).elim

lemma turn_shift (a : ℕ) (u v w : Point) :
    Turn (liftP a u) (liftP a v) (liftP a w) ↔ Turn u v w := by
  simp only [Turn,liftP,add_sub_add_right_eq_sub]
  apply exists_congr
  intro d
  apply and_congr_right
  intro _
  rw [Prod.ext_iff,Prod.ext_iff]
  dsimp
  omega

def Extra (p q : Point) : Prop :=
  (p = (0,0) ∧ q = (-1,1)) ∨ (q = (0,0) ∧ p = (-1,1))

def Same (a n : ℕ) : Prop :=
  ∀ p q : Point, sl p ≤ 0 → sl q ≤ 0 → ¬Extra p q →
    (mkEdge (liftP a p) (liftP a q) ∈ structureAt (2*a+n) ↔ mkEdge p q ∈ structureAt n)

lemma star_iff {a h n : ℕ} (hr : Row a h) (hn : n ≤ 2*h)
    (hm : Same a n) {p : Point} (hp : sl p ≤ -2) (hy : p.2 ≤ 2*p.1) (q : Point) :
    liftP a q ∈ neighbors (structureAt (2*a+n)) (liftP a p) ↔ q ∈ neighbors (structureAt n) p := by
  rw [← mem_iff (good_at _),← mem_iff (good_at _)]
  by_cases hq : sl q ≤ 0
  · apply hm p q (by omega) hq
    rintro (⟨rfl,_⟩|⟨_,rfl⟩)
    · norm_num [sl] at hp
    · norm_num at hy
  · have hl := separated hr hn hp (lt_of_not_ge hq)
    have hs := separated (local_row h) hn hp (lt_of_not_ge hq)
    simp only [lift_zero,mul_zero,zero_add] at hs
    exact iff_of_false hl hs

lemma tip_iff {a h n : ℕ} (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h)
    (hm : Same a n) {p : Point} (hp : sl p ≤ 0) (u : Point) :
    Tip (2*a+n) (liftP a p) (liftP a u) ↔ Tip n p u := by
  by_cases hw : -1 ≤ sl p
  · exact wall_tip hr hn hn' hw hp
  have hl : Active (liftP a p) ↔ Active p := by
    unfold sl at hp hw
    simp only [Active,Ne,liftP,Prod.ext_iff]
    omega
  unfold Tip
  rw [hl]
  apply and_congr_right
  intro ha
  have hx := star_iff hr hn'.le hm (show sl p ≤ -2 by omega) ha.2.2
  constructor
  · intro he
    ext v
    rw [←hx,he,Finset.mem_singleton,Finset.mem_singleton,(lift_inj a).eq_iff]
  · intro he
    ext v
    obtain ⟨w,rfl⟩ := lift_surj a v
    rw [hx,he,Finset.mem_singleton,Finset.mem_singleton,(lift_inj a).eq_iff]

lemma propose_iff {a h n : ℕ} (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h)
    (hm : Same a n) {p : Point} (hp : sl p ≤ 0) (q : Point) :
    Proposes (structureAt (2*a+n)) (liftP a p) (liftP a q) ↔ Proposes (structureAt n) p q := by
  constructor
  · rintro ⟨ha,v,hv,hd⟩
    obtain ⟨u,rfl⟩ := lift_surj a v
    have hh := (tip_iff hr hn hn' hm hp u).mp ⟨ha,hv⟩
    exact ⟨hh.1,u,hh.2,(turn_shift _ _ _ _).mp hd⟩
  · rintro ⟨ha,u,hu,hd⟩
    have hh := (tip_iff hr hn hn' hm hp u).mpr ⟨ha,hu⟩
    exact ⟨hh.1,liftP a u,hh.2,(turn_shift _ _ _ _).mpr hd⟩

lemma raw_match {a h n : ℕ} (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h)
    (hm : Same a n) {p q : Point} (hp : sl p ≤ 0) (hq : sl q ≤ 0) :
    mkEdge (liftP a p) (liftP a q) ∈ rawCandidates (structureAt (2*a+n)) ↔
      mkEdge p q ∈ rawCandidates (structureAt n) := by
  rw [raw_pair,raw_pair,propose_iff hr hn hn' hm hp,propose_iff hr hn hn' hm hq]

lemma across_shift (a : ℕ) (p q : Point) :
    Across (liftP a p) (liftP a q) = liftP a (Across p q) := rfl

lemma shift_diag (a : ℕ) (p q : Point) : Diag (liftP a p) (liftP a q) ↔ Diag p q := by
  simp [Diag,liftP]

lemma not_extra {p : Point} (ha : Active p) (q : Point) :
    ¬Extra p q ∧ ¬Extra (Across p q) (Across q p) := by
  simp only [Extra,Across,Prod.ext_iff,Active,Ne] at *
  omega

lemma inside_cross {p q : Point} (hp : sl p ≤ -2) {n : ℕ}
    (h : Proposes (structureAt n) p q) :
    sl (Across p q) ≤ 0 ∧ sl (Across q p) ≤ 0 := by
  simp only [sl,Across] at hp ⊢
  rcases (propose_time h).2.2.2.2 with ⟨hd,_⟩|⟨ha,_⟩
  · unfold DStep at hd
    omega
  · unfold AStep at ha
    omega

lemma across_twice (p q : Point) : Across (Across p q) (Across q p) = p := rfl

lemma inside_add {a h n : ℕ} (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h)
    (hm : Same a n) {p q : Point} (hp : sl p ≤ -2) (hq : sl q ≤ 0)
    (ha : Proposes (structureAt n) p q) :
    mkEdge (liftP a p) (liftP a q) ∈ addedEdges (structureAt (2*a+n)) ↔
      mkEdge p q ∈ addedEdges (structureAt n) := by
  obtain ⟨hx,hy⟩ := inside_cross hp ha
  obtain ⟨he,hc⟩ := not_extra ha.1 q
  have hl : sl p ≤ 0 := by omega
  simp only [added_pair, free_pair, across_shift, shift_diag, across_twice,
    raw_match hr hn hn' hm hl hq, raw_match hr hn hn' hm hx hy, hm p q hl hq he,
    hm (Across p q) (Across q p) hx hy hc]

lemma emit_west {a h : ℕ} (hr : Row a h) (t : ℕ) (ht : 0 < t) (hm : t < h) :
    mkEdge (liftP a (2*(t:ℤ),t)) (liftP a (2*(t:ℤ)+1,(t:ℤ)-1)) ∈
      structureAt (2*a+2*t+1) := by
  obtain ⟨hl,hx⟩ := wall_west hr t ht hm
  let x : ℤ := 2*(t:ℤ)+a
  let y : ℤ := (t:ℤ)-1+2*(a:ℤ)
  have hb := fire_west (x:=x) (y:=y) hl hx
    (by simp only [front,Prod.mk.injEq,x,y]; omega)
  have he : mkEdge (liftP a (2*(t:ℤ),t)) (liftP a (2*(t:ℤ)+1,(t:ℤ)-1)) =
      ((x,y+1),(x+1,y)) := by
    unfold mkEdge
    rw [if_pos]
    · simp only [liftP,x,y,Prod.mk.injEq,true_and,and_true]
      omega
    · simp [liftP]
  rw [he,show 2*a+2*t+1 = 2*(a+t-1+1)+1 by omega]
  exact (Finset.mem_sdiff.mp hb).1

lemma wall_fire {a h n : ℕ} (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h)
    {p q : Point} (hp : -1 ≤ sl p) (hd : sl p ≤ 0) (hc : Proposes (structureAt n) p q) :
    mkEdge (liftP a p) (liftP a q) ∈ structureAt (2*a+n+1) := by
  obtain ⟨ha,u,hu,d,hd',rfl⟩ := hc
  have hT : Tip n p u := ⟨ha,hu⟩
  rcases is_wall hp hd ha.2.2 with ⟨t,rfl⟩|⟨t,rfl⟩
  · have he := lifted_front_tip (t:=t) (u:=u) (local_row h) hn hn'
    simp only [lift_zero,mul_zero,zero_add] at he
    obtain ⟨rfl,rfl⟩ := he.mp hT
    have hm : t < h := by omega
    simp [branchDirs] at hd'
    rcases hd' with rfl|rfl
    · rw [wall_front,wall_apex,show 2*a+2*t+1 = 2*(a+t)+1 by omega]
      exact hot_edge (hr t hm)
    · simpa [sub_eq_add_neg] using emit_west hr t (by omega) hm
  · have he := lifted_apex_tip (t:=t) (u:=u) (local_row h) hn'
    simp only [lift_zero,mul_zero,zero_add] at he
    obtain ⟨rfl,rfl⟩ := he.mp hT
    have hm : t < h := by omega
    rw [wall_apex,show 2*a+(2*t+1)+1 = 2*(a+t+1) by omega,
      edge_swap,mem_iff (good_at _)]
    apply apex_sends (hr t hm)
    simp [branchDirs] at hd'
    rcases hd' with rfl|rfl
    · left
      ext <;> simp only [liftP,apex] <;> omega
    · right
      ext <;> simp only [liftP,apex] <;> omega

lemma left_low {a n : ℕ} {p q : Point} (hp : sl p ≤ 0) (hn : n ≤ 2*a+1)
    (ho : Origin n (liftP a p) (liftP a q)) :
    p = (0,0) ∧ n = 2*a+1 := by
  obtain ⟨ha,_,_,hu,_⟩ := ho
  simp only [sl,liftP,Active,Prod.ext_iff] at hp ha hu ⊢
  omega

lemma empty_start (a : ℕ) (p q : Point) (hp : sl p ≤ 0) (hq : sl q ≤ 0) :
    mkEdge (liftP a p) (liftP a q) ∉ structureAt (2*a) := by
  intro he
  rcases nbr_origin (nbr_mk he).1 with h|h
  · have := (left_low hp (by omega) h).2
    omega
  · have := (left_low hq (by omega) h).2
    omega

lemma first_source {a : ℕ} {p q : Point} (hp : sl p ≤ 0) (hq : sl q ≤ 0) (hex : ¬ Extra p q)
    (ho : Origin (2*a+1) (liftP a p) (liftP a q)) : p = (0,0) ∧ q = (1,1) := by
  obtain ⟨rfl,_⟩ := left_low hp le_rfl ho
  have hh : q ≠ (-1,1) := fun h => hex (.inl ⟨rfl,h⟩)
  refine ⟨rfl,?_⟩
  rcases ho.2.2.2.2 with ⟨hd,_⟩|⟨ha,t,ht,hx,hy,hz⟩
  · simp only [DStep,liftP,sl,Ne,Prod.ext_iff] at hh hd hq ⊢
    omega
  · simp only [AStep,liftP,sl] at ha hx hy hz hq
    ext <;> dsimp <;> omega

lemma extra_symm {p q : Point} (h : ¬Extra p q) : ¬Extra q p := fun he => h he.symm

lemma same_one (a : ℕ) : Same a 1 := by
  intro p q hp hq hx
  constructor
  · intro he
    rcases nbr_origin (nbr_mk he).1 with h|h
    · obtain ⟨rfl,rfl⟩ := first_source hp hq hx h
      exact Finset.mem_singleton_self _
    · obtain ⟨rfl,rfl⟩ := first_source hq hp (extra_symm hx) h
      rw [edge_swap]
      exact Finset.mem_singleton_self _
  · intro he
    have hs : mkEdge p q = mkEdge (0,0) (1,1) := Finset.mem_singleton.mp he
    have hf : liftP a (0,0) = front a 0 := by ext <;> simp [liftP,front]
    have hg : liftP a (1,1) = apex a 0 := by ext <;> simp [liftP,apex] <;> omega
    rcases edge_eq hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [hf,hg]
      exact hot_edge (hot_left a)
    · rw [hf,hg,edge_swap]
      exact hot_edge (hot_left a)

lemma one_match {a h n : ℕ} (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h)
    (hm : Same a n) {p q : Point} (hp : sl p ≤ 0) (hq : sl q ≤ 0)
    (ha : Proposes (structureAt n) p q) :
    mkEdge (liftP a p) (liftP a q) ∈ structureAt (2*a+(n+1)) ↔
      mkEdge p q ∈ structureAt (n+1) := by
  by_cases hw : -1 ≤ sl p
  · have hg := wall_fire hr hn hn' hw hp ha
    have hl := wall_fire (local_row h) hn hn' hw hp ha
    simp only [mul_zero,zero_add,lift_zero] at hl
    exact iff_of_true hg hl
  · rw [← Nat.add_assoc, stage_union (show 0 < 2*a+n by omega), stage_union hn,
      Finset.mem_union, Finset.mem_union, hm p q hp hq (not_extra ha.1 q).1,
      inside_add hr hn hn' hm (show sl p ≤ -2 by omega) hq ha]

lemma same_next {a h n : ℕ} (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h)
    (hm : Same a n) : Same a (n+1) := by
  intro p q hp hq hne
  by_cases hc : mkEdge p q ∈ rawCandidates (structureAt n)
  · rcases (raw_pair _ _).mp hc with ha|ha
    · exact one_match hr hn hn' hm hp hq ha
    · rw [edge_swap (liftP a p),edge_swap p]
      exact one_match hr hn hn' hm hq hp ha
  · have hg : mkEdge (liftP a p) (liftP a q) ∉ addedEdges (structureAt (2*a+n)) :=
      fun he => hc ((raw_match hr hn hn' hm hp hq).mp (raw_of_added he))
    have hl : mkEdge p q ∉ addedEdges (structureAt n) := fun he => hc (raw_of_added he)
    rw [← Nat.add_assoc, stage_union (show 0 < 2*a+n by omega), stage_union hn,
      Finset.mem_union, Finset.mem_union, hm p q hp hq hne]
    tauto

lemma same_all {a h : ℕ} (hr : Row a h) (n : ℕ) (hn : n ≤ 2*h) : Same a n := by
  induction n with
  | zero =>
    intro p q hp hq _
    rw [Nat.add_zero]
    exact iff_of_false (empty_start a p q hp hq) (by simp [structureAt])
  | succ n ih =>
    by_cases h₀ : n = 0
    · subst n; exact same_one a
    exact same_next hr (by omega) (by omega) (ih (by omega))

lemma from_raw {n : ℕ} {e : Edge} (he : e ∈ structureAt n) :
    e = mkEdge (0,0) (1,1) ∨ ∃ m : ℕ, 0 < m ∧ m < n ∧ e ∈ rawCandidates (structureAt m) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [structureAt] at he
  | one => exact .inl (Finset.mem_singleton.mp he)
  | more n _ ih =>
    rw [stage_union (Nat.succ_pos _),Finset.mem_union] at he
    rcases he with he|he
    · rcases ih he with hs|⟨m,hm,hn,hg⟩
      · exact .inl hs
      · exact .inr ⟨m,hm,by omega,hg⟩
    · exact .inr ⟨_,Nat.succ_pos _,Nat.lt_succ_self _,raw_of_added he⟩

lemma no_extra {n : ℕ} {p q : Point} (he : mkEdge p q ∈ structureAt n) : ¬Extra p q := by
  rcases from_raw he with hs|⟨m,_,_,hc⟩
  · rcases edge_eq hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [Extra]
  · rcases (raw_pair _ _).mp hc with ha|ha
    · exact (not_extra ha.1 q).1
    · exact extra_symm (not_extra ha.1 p).1

lemma exterior_offer {h : ℕ} {p q : Point} (he : mkEdge p q ∈ structureAt (2*h))
    (hq : 0 < sl q) :
    ∃ m : ℕ, 0 < m ∧ m < 2*h ∧ -1 ≤ sl p ∧ sl p ≤ 0 ∧ Proposes (structureAt m) p q := by
  rcases from_raw he with hs|⟨m,hm,hn,hc⟩
  · rcases edge_eq hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [sl] at hq
  rcases (raw_pair _ _).mp hc with ha|ha
  · refine ⟨m,hm,hn,?_,sub_nonpos.mpr ha.1.2.1,ha⟩
    by_contra! hg
    have hs := separated (local_row h) (le_refl (2*h)) (show sl p ≤ -2 by omega) hq
    simp only [lift_zero,mul_zero,zero_add] at hs
    exact hs he
  · have := ha.1.2.1
    unfold sl at hq
    omega

lemma exterior_time {h m : ℕ} {p q : Point} (hn : 0 < m) (hn' : m < 2*h)
    (hp : -1 ≤ sl p) (hd : sl p ≤ 0) (hq : 0 < sl q) (hc : Proposes (structureAt m) p q) :
    3*(m:ℤ) ≤ 2*(p.1+p.2) ∧ 3*(m:ℤ) ≤ 2*(q.1+q.2) := by
  obtain ⟨ha,u,hu,d,hd',rfl⟩ := hc
  have hT : Tip m p u := ⟨ha,hu⟩
  rcases is_wall hp hd ha.2.2 with ⟨t,rfl⟩|⟨t,rfl⟩
  · have he := lifted_front_tip (t:=t) (u:=u) (local_row h) hn hn'
    simp only [lift_zero,mul_zero,zero_add] at he
    obtain ⟨rfl,rfl⟩ := he.mp hT
    simp [branchDirs] at hd'
    rcases hd' with rfl|rfl <;> dsimp <;> omega
  · have he := lifted_apex_tip (t:=t) (u:=u) (local_row h) hn'
    simp only [lift_zero,mul_zero,zero_add] at he
    obtain ⟨rfl,rfl⟩ := he.mp hT
    simp [branchDirs] at hd'
    rcases hd' with rfl|rfl <;> dsimp <;> omega

lemma outside_match {h a j : ℕ} {p q : Point} (hr : Row a h) (hq : 0 < sl q)
    (he : mkEdge p q ∈ structureAt (2*h)) :
    mkEdge (liftP a p) (liftP a q) ∈ structureAt (2*a+j) ↔ mkEdge p q ∈ structureAt j := by
  obtain ⟨m,hn,hn',hp,hd,hc⟩ := exterior_offer he hq
  have ⟨hx,hy⟩ := exterior_time hn hn' hp hd hq hc
  constructor
  · intro hg
    have ht : m < j := by
      rcases nbr_origin (nbr_mk hg).1 with h₁|h₁ <;>
        have hs := h₁.2.2.2.1 <;> simp only [liftP] at hs <;> omega
    have hf := wall_fire (local_row h) hn hn' hp hd hc
    simp only [lift_zero,mul_zero,zero_add] at hf
    exact stage_mono ht hf
  · intro hl
    have ht : m < j := by
      rcases nbr_origin (nbr_mk hl).1 with h₁|h₁ <;> have hs := h₁.2.2.2.1 <;> omega
    exact stage_mono (show 2*a+m+1 ≤ 2*a+j by omega) (wall_fire hr hn hn' hp hd hc)

lemma first_copy {h a j : ℕ} {p q : Point} (hr : Row a h) (hj : j ≤ 2*h)
    (he : mkEdge p q ∈ structureAt (2*h)) :
    mkEdge (liftP a p) (liftP a q) ∈ structureAt (2*a+j) ↔ mkEdge p q ∈ structureAt j := by
  by_cases hq : sl q ≤ 0
  · by_cases hp : sl p ≤ 0
    · exact same_all hr j hj p q hp hq (no_extra he)
    · rw [edge_swap (liftP a p),edge_swap p]
      exact outside_match hr (lt_of_not_ge hp) (by rwa [edge_swap])
  · exact outside_match hr (lt_of_not_ge hq) he

def Mirror (S : Finset Edge) : Prop :=
  ∀ p q : Point, mkEdge p q ∈ S ↔ mkEdge p.swap q.swap ∈ S

lemma tip_ne {n : ℕ} {v u : Point} (ht : Tip n v u) : u ≠ v := by
  rcases tip_time ht.1.1 _ ht.2 with ⟨hd,_⟩|⟨ha,_⟩
  · rintro rfl
    unfold DStep at hd
    omega
  · rintro rfl
    unfold AStep at ha
    omega

lemma swap_turn {u v w : Point} (hne : u ≠ v) (h : Turn u v w) :
    Turn u.swap v.swap w.swap := by
  obtain ⟨d, hd, rfl⟩ := h
  refine ⟨d.swap,?_,rfl⟩
  by_cases hx : v.1-u.1 = 0
  · have hy : v.2-u.2 ≠ 0 := by
      intro hy
      exact hne (Prod.ext (by omega) (by omega))
    simp [branchDirs,hx,hy] at hd ⊢
    rcases hd with rfl|rfl <;> simp
  · by_cases hy : v.2-u.2 = 0
    · simp [branchDirs,hx,hy] at hd ⊢
      rcases hd with rfl|rfl <;> simp
    · simp [branchDirs,hx,hy] at hd ⊢
      rcases hd with rfl|rfl <;> simp

lemma mirror_tip {n : ℕ} (hm : Mirror (structureAt n)) {p q : Point} (ht : Tip n p q) :
    Tip n p.swap q.swap := by
  constructor
  · have ⟨h,hx,hy⟩ := ht.1
    exact ⟨fun he => h (congrArg Prod.swap he),hy,hx⟩
  · ext w
    have hh := hm p w.swap
    rw [Prod.swap_swap,mem_iff (good_at _),mem_iff (good_at _),ht.2,Finset.mem_singleton] at hh
    rw [←hh,Finset.mem_singleton]
    exact ⟨fun h => congrArg Prod.swap h,fun h => congrArg Prod.swap h⟩

lemma mirror_offer {n : ℕ} (hm : Mirror (structureAt n)) {p q : Point}
    (hp : Proposes (structureAt n) p q) : Proposes (structureAt n) p.swap q.swap := by
  obtain ⟨ha,u,hu,hd⟩ := hp
  have hf := mirror_tip hm (p:=p) (q:=u) ⟨ha,hu⟩
  exact ⟨hf.1,u.swap,hf.2,swap_turn (tip_ne (n:=n) ⟨ha,hu⟩) hd⟩

lemma mirror_raw {n : ℕ} (hm : Mirror (structureAt n)) : Mirror (rawCandidates (structureAt n)) := by
  intro p q
  rw [raw_pair,raw_pair]
  constructor <;> exact Or.imp (mirror_offer hm) (mirror_offer hm)

lemma mirror_across {S : Finset Edge} (hm : Mirror S) (p q : Point) :
    mkEdge (Across p q) (Across q p) ∈ S ↔
      mkEdge (Across p.swap q.swap) (Across q.swap p.swap) ∈ S := by
  rw [hm (Across p q) (Across q p),edge_swap]
  rfl

lemma diag_swap (p q : Point) : Diag p.swap q.swap ↔ Diag p q := and_comm

lemma mirror_free {n : ℕ} (hm : Mirror (structureAt n)) :
    Mirror (freeCandidates (structureAt n)) := by
  intro p q
  rw [free_pair,free_pair,mirror_raw hm p q,hm p q,diag_swap,mirror_across hm]

lemma mirror_added {n : ℕ} (hm : Mirror (structureAt n)) :
    Mirror (addedEdges (structureAt n)) := by
  intro p q
  rw [added_pair,added_pair,mirror_free hm p q,diag_swap,mirror_across (mirror_free hm)]

lemma mirror_at (n : ℕ) : Mirror (structureAt n) := by
  induction n using Nat.twoStepInduction with
  | zero => intro p q; simp [structureAt]
  | one =>
    have aux : ∀ p q : Point, mkEdge p q ∈ structureAt 1 → mkEdge p.swap q.swap ∈ structureAt 1 := by
      intro p q hp
      have hs : mkEdge p q = mkEdge (0,0) (1,1) := Finset.mem_singleton.mp hp
      rcases edge_eq hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Finset.mem_singleton_self _
      · rw [edge_swap]; exact Finset.mem_singleton_self _
    exact fun p q => ⟨aux p q,aux p.swap q.swap⟩
  | more n _ ih =>
    intro p q
    rw [stage_union (Nat.succ_pos _),Finset.mem_union, Finset.mem_union, ih p q,
      mirror_added ih p q]


/-! ## Exterior side-copy resolution for `oeis-a194697.R1.H1.R1.H3` -/

def Offer (n : ℕ) (p q : Point) : Prop :=
  Active p ∧ ∃ u, neighbors (structureAt n) p = {u} ∧
    Turn u p q ∧ mkEdge p q ∉ structureAt n ∧
    ¬ (Diag p q ∧ mkEdge (Across p q) (Across q p) ∈ structureAt n)

lemma offer_iff_f {n : ℕ} (hn : 1 ≤ n) (p q : Point) :
    Offer n p q ↔
      narrowActive p = true ∧ ∃ u,
        neighbors ((OMA.S_oeis_a194697.step narrowActive)^[n - 1] narrowSeed) p = {u} ∧
        (q.1 - p.1, q.2 - p.2) ∈ branchDirs (p.1 - u.1, p.2 - u.2) ∧
        mkEdge p q ∉ (OMA.S_oeis_a194697.step narrowActive)^[n - 1] narrowSeed ∧
        ¬ (isDiag (mkEdge p q) = true ∧
          oppDiag (mkEdge p q) ∈ (OMA.S_oeis_a194697.step narrowActive)^[n - 1] narrowSeed) := by
  rw [← structureAt_eq_iter n hn]
  unfold Offer
  rw [active_iff_narrowActive, diagonal_pair, opposite_pair]
  refine and_congr_right fun _ => exists_congr fun u => and_congr_right fun _ => ?_
  refine and_congr_left fun _ => ?_
  constructor
  · rintro ⟨d, hd, rfl⟩
    simpa using hd
  · intro hd
    exact ⟨(q.1 - p.1, q.2 - p.2), hd, by ext <;> simp⟩

lemma hot_full : ∀ (k : ℕ) (i : ℤ), 0 ≤ i → i < (2^k : ℕ) → Hot (2^k - 1) i := by
  intro k
  induction k with
  | zero =>
    intro i hi hlt
    have hi0 : i = 0 := by omega
    subst hi0
    simp [Hot]
  | succ k ih =>
    intro i hi hlt
    have hpow : (2 : ℕ)^(k+1) - 1 = 2*(2^k - 1) + 1 := by
      have hp : 1 ≤ (2 : ℕ)^k := Nat.one_le_pow k 2 (by decide)
      rw [pow_succ]; omega
    rw [hpow]
    rcases Int.even_or_odd' i with ⟨j, rfl | rfl⟩
    · rw [hot_succ]
      have hodd : ¬ Hot (2*(2^k - 1)) (2*j - 1) := by
        simpa [show 2*(j-1)+1 = 2*j-1 by omega] using cold_odd (2^k - 1) (j - 1)
      have hev : Hot (2*(2^k - 1)) (2*j) := by
        rw [hot_double]
        have hj : 0 ≤ j ∧ j < (2^k : ℕ) := by rw [pow_succ] at hlt; omega
        exact ih j hj.1 hj.2
      tauto
    · rw [hot_odd_odd]
      have hj : 0 ≤ j ∧ j < (2^k : ℕ) := by rw [pow_succ] at hlt; omega
      exact ih j hj.1 hj.2

lemma extreme_left_nbrs (k : ℕ) :
    let h : ℕ := 2^k
    let b : ℤ := h
    neighbors (structureAt (2*h)) (b, 2*b) = {(b, 2*b - 1)} ∧
    (b, 2*b - 1) ∈ neighbors (structureAt (4*h)) (b, 2*b) ∧
    (b + 1, 2*b + 1) ∈ neighbors (structureAt (4*h)) (b, 2*b) := by
  intro h b
  have hh : 1 ≤ h := Nat.one_le_pow k 2 (by decide)
  have h0 : Hot (h - 1) 0 := hot_left (h - 1)
  have hneg : ¬ Hot (h - 1) (-1) := fun hc => by have := hot_bounds hc; omega
  have hs := south hneg h0
  rw [show h - 1 + 1 = h by omega] at hs
  have hfr : front h 0 = (b, 2*b) := by simp [front, b]
  have hap : apex (h - 1) 0 = (b, 2*b - 1) := by
    simp only [apex, b, Prod.mk.injEq]; omega
  rw [hfr, hap] at hs
  refine ⟨hs, ?_, ?_⟩
  · have hm : (b, 2*b - 1) ∈ neighbors (structureAt (2*h)) (b, 2*b) := by rw [hs]; simp
    exact nbr_le (by omega) hm
  · have hseed : mkEdge (0, 0) (1, 1) ∈ structureAt (2*h) := by
      have h1 : mkEdge (0, 0) (1, 1) ∈ structureAt 1 := Finset.mem_singleton_self _
      exact stage_mono (by omega) h1
    have hcopy := same_all (dyadic_row k) (2*h) le_rfl (0, 0) (1, 1)
      (by simp [sl]) (by simp [sl]) (by simp [Extra])
    have hl : mkEdge (liftP h (0, 0)) (liftP h (1, 1)) ∈ structureAt (4*h) := by
      rw [show 4*h = 2*h + 2*h by omega]
      exact hcopy.mpr hseed
    have h1 : liftP h (0, 0) = (b, 2*b) := by simp [liftP, b]
    have h2 : liftP h (1, 1) = (b + 1, 2*b + 1) := by
      simp only [liftP, b, Prod.mk.injEq]; omega
    rw [h1, h2] at hl
    exact (nbr_mk hl).1

lemma extreme_right_nbrs (k : ℕ) :
    let h : ℕ := 2^k
    let b : ℤ := h
    neighbors (structureAt (2*h)) (2*b, b) = {(2*b - 1, b)} ∧
    (2*b - 1, b) ∈ neighbors (structureAt (4*h)) (2*b, b) ∧
    (2*b + 1, b + 1) ∈ neighbors (structureAt (4*h)) (2*b, b) := by
  intro h b
  obtain ⟨hs, h1, h2⟩ := extreme_left_nbrs k
  have hmir2 := mirror_at (2*h)
  have hmir4 := mirror_at (4*h)
  refine ⟨?_, ?_, ?_⟩
  · ext w
    rw [← mem_iff (good_at _), hmir2, mem_iff (good_at _)]
    change w.swap ∈ neighbors (structureAt (2*h)) (b, 2*b) ↔ w ∈ ({(2*b - 1, b)} : Finset Point)
    rw [hs, Finset.mem_singleton, Finset.mem_singleton]
    constructor
    · intro hw; exact Prod.ext (congrArg Prod.snd hw) (congrArg Prod.fst hw)
    · rintro rfl; rfl
  · rw [← mem_iff (good_at _), hmir4, mem_iff (good_at _)]
    exact h1
  · rw [← mem_iff (good_at _), hmir4, mem_iff (good_at _)]
    exact h2

lemma join_point_two_nbrs (k : ℕ) :
    let h : ℕ := 2^k
    let b : ℤ := h
    (3*b - 1, 3*b) ∈ neighbors (structureAt (4*h)) (3*b, 3*b) ∧
    (3*b, 3*b - 1) ∈ neighbors (structureAt (4*h)) (3*b, 3*b) := by
  intro h b
  have hh : 1 ≤ h := Nat.one_le_pow k 2 (by decide)
  have hmem : (2*b - 1, b) ∈ neighbors (structureAt (2*h)) (2*b, b) := by
    rw [show neighbors (structureAt (2*h)) (2*b, b) = {(2*b - 1, b)} from (extreme_right_nbrs k).1]
    simp
  have hedge : mkEdge (2*b, b) (2*b - 1, b) ∈ structureAt (2*h) :=
    (mem_iff (good_at _)).mpr hmem
  have hcopy := same_all (dyadic_row k) (2*h) le_rfl (2*b, b) (2*b - 1, b)
    (by simp [sl]) (by simp [sl]) (by simp [Extra, b]; omega)
  have hl : mkEdge (liftP h (2*b, b)) (liftP h (2*b - 1, b)) ∈ structureAt (4*h) := by
    rw [show 4*h = 2*h + 2*h by omega]
    exact hcopy.mpr hedge
  have h1 : liftP h (2*b, b) = (3*b, 3*b) := by simp only [liftP, b, Prod.mk.injEq]; omega
  have h2 : liftP h (2*b - 1, b) = (3*b - 1, 3*b) := by simp only [liftP, b, Prod.mk.injEq]; omega
  rw [h1, h2] at hl
  refine ⟨(nbr_mk hl).1, ?_⟩
  have hm := (mirror_at (4*h) (3*b, 3*b) (3*b - 1, 3*b)).mp hl
  exact (nbr_mk hm).1

lemma top_two_occupied (k : ℕ) :
    let h : ℕ := 2^k
    let b : ℤ := h
    ∀ p : Point, Active p → 3*b - 1 ≤ p.1 + p.2 → p.1 + p.2 ≤ 3*b →
      (neighbors (structureAt (2*h)) p).Nonempty := by
  intro h b p ha hlo hhi
  have hh : 1 ≤ h := Nat.one_le_pow k 2 (by decide)
  by_cases hsum : p.1 + p.2 = 3*b - 1
  · let i : ℤ := p.1 - b
    have hi0 : 0 ≤ i := by unfold Active at ha; omega
    have hi1 : i < h := by unfold Active at ha; omega
    have hhot : Hot (h - 1) i := hot_full k i hi0 hi1
    have hp : p = apex (h - 1) i := by
      ext <;> simp only [apex, i, b] <;> omega
    have he := hot_edge hhot
    have hsub : mkEdge (front (h - 1) i) (apex (h - 1) i) ∈ structureAt (2*h) :=
      stage_mono (by omega) he
    rw [← hp] at hsub
    exact ⟨front (h - 1) i, (nbr_mk hsub).2⟩
  · have hsum' : p.1 + p.2 = 3*b := by omega
    let i : ℤ := p.1 - b
    have hi0 : 0 ≤ i := by unfold Active at ha; omega
    have hi1 : i ≤ h := by unfold Active at ha; omega
    have hp : p = front h i := by
      ext <;> simp only [front, i, b] <;> omega
    by_cases hih : i < h
    · have hhot : Hot (h - 1) i := hot_full k i hi0 hih
      have hn : apex (h - 1) i ∈ neighbors (structureAt (2*h)) (front h i) := by
        rw [show h = h - 1 + 1 by omega]
        exact (even_front (h - 1) i _).mpr (.inr ⟨rfl, hhot⟩)
      rw [← hp] at hn
      exact ⟨apex (h - 1) i, hn⟩
    · have hie : i = h := by omega
      have hp' : p = (2*b, b) := by
        rw [hp, hie]; simp only [front, b, Prod.mk.injEq]; omega
      rw [hp', show neighbors (structureAt (2*h)) (2*b, b) = {(2*b - 1, b)} from (extreme_right_nbrs k).1]
      exact ⟨(2*b - 1, b), by simp⟩

lemma no_new_low_active (k : ℕ)
    (h2h : ∀ p q, Offer (2 * 2^k) p q →
      p = (((2^k : ℕ) : ℤ), 2 * ((2^k : ℕ) : ℤ)) ∨ p = (2 * ((2^k : ℕ) : ℤ), ((2^k : ℕ) : ℤ))) :
    ∀ m : ℕ, ∀ v : Point, Active v → v.1 + v.2 ≤ 3 * ((2^k : ℕ) : ℤ) →
      (neighbors (structureAt (2 * 2^k + m)) v).Nonempty →
      (neighbors (structureAt (2 * 2^k)) v).Nonempty := by
  let h : ℕ := 2^k
  let b : ℤ := h
  have hh : 1 ≤ h := Nat.one_le_pow k 2 (by decide)
  intro m
  induction m with
  | zero => intro v _ _ hv; simpa using hv
  | succ m ih =>
    intro v hv hle ⟨w, hw⟩
    have hedge : mkEdge v w ∈ structureAt (2*h + m + 1) := (mem_iff (good_at _)).mpr hw
    rw [stage_union (by omega), Finset.mem_union] at hedge
    rcases hedge with hold | hnew
    · exact ih v hv hle ⟨w, (mem_iff (good_at _)).mp hold⟩
    · have hfree := ((added_pair _ _ _).mp hnew).1
      have hraw := ((free_pair _ _ _).mp hfree).1
      rcases (raw_pair v w).mp hraw with hprop | hprop
      · obtain ⟨_, u, hu, _⟩ := hprop
        exact ih v hv hle ⟨u, by rw [hu]; simp⟩
      · by_cases hw_hi : 3*b + 1 ≤ w.1 + w.2
        · obtain ⟨hwA, u, hu, hturn⟩ := hprop
          have hstep : -1 ≤ v.1 - w.1 ∧ v.1 - w.1 ≤ 1 ∧ -1 ≤ v.2 - w.2 ∧ v.2 - w.2 ≤ 1 := by
            rcases tip_time hwA.1 (2*h + m) hu with ⟨hds, _⟩ | ⟨has, _⟩
            · have := diagonal_turn hds hturn
              unfold AStep at this
              omega
            · have := axial_turn has hturn
              unfold DStep at this
              omega
          exact top_two_occupied k v hv (by omega) hle
        · have hw_le : w.1 + w.2 ≤ 3*b := by omega
          obtain ⟨hwA, u, hu, hturn⟩ := hprop
          obtain ⟨u', hu'⟩ := ih w hwA hw_le ⟨u, by rw [hu]; simp⟩
          have hu2 : neighbors (structureAt (2*h)) w = {u} := by
            have hsub : neighbors (structureAt (2*h)) w ⊆ {u} := by
              rw [← hu]
              intro z hz
              exact nbr_le (by omega) hz
            have heq : u' = u := Finset.mem_singleton.mp (hsub hu')
            rw [heq] at hu'
            exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hu')
          have hfree' := (free_pair _ _ _).mp hfree
          have hnot_old : mkEdge w v ∉ structureAt (2*h) := by
            rw [edge_swap]
            exact fun hm => hfree'.2.1 (stage_mono (by omega) hm)
          have hnot_cross : ¬ (Diag w v ∧ mkEdge (Across w v) (Across v w) ∈ structureAt (2*h)) := by
            rintro ⟨hd, hc⟩
            apply hfree'.2.2
            refine ⟨⟨Ne.symm hd.1, Ne.symm hd.2⟩, ?_⟩
            rw [edge_swap]
            exact stage_mono (by omega) hc
          have hoff : Offer (2*h) w v := ⟨hwA, u, hu2, hturn, hnot_old, hnot_cross⟩
          rcases h2h w v hoff with rfl | rfl
          · have hu_eq : u = (b, 2*b - 1) := by
              have h1 : neighbors (structureAt (2*h)) (b, 2*b) = {(b, 2*b - 1)} :=
                (extreme_left_nbrs k).1
              rw [hu2, Finset.singleton_inj] at h1
              exact h1
            subst hu_eq
            obtain ⟨d, hd, rfl⟩ := hturn
            have hdir : (((b, 2*b) : Point).1 - (b, 2*b - 1).1,
                ((b, 2*b) : Point).2 - (b, 2*b - 1).2) = (0, 1) := by
              simp only [Prod.mk.injEq]; omega
            change d ∈ branchDirs (((b, 2*b) : Point).1 - (b, 2*b - 1).1,
                ((b, 2*b) : Point).2 - (b, 2*b - 1).2) at hd
            rw [hdir] at hd
            simp only [branchDirs, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl
            · dsimp at hle; omega
            · unfold Active at hv; dsimp at hv; omega
          · have hu_eq : u = (2*b - 1, b) := by
              have h1 : neighbors (structureAt (2*h)) (2*b, b) = {(2*b - 1, b)} :=
                (extreme_right_nbrs k).1
              rw [hu2, Finset.singleton_inj] at h1
              exact h1
            subst hu_eq
            obtain ⟨d, hd, rfl⟩ := hturn
            have hdir : (((2*b, b) : Point).1 - (2*b - 1, b).1,
                ((2*b, b) : Point).2 - (2*b - 1, b).2) = (1, 0) := by
              simp only [Prod.mk.injEq]; omega
            change d ∈ branchDirs (((2*b, b) : Point).1 - (2*b - 1, b).1,
                ((2*b, b) : Point).2 - (2*b - 1, b).2) at hd
            rw [hdir] at hd
            simp only [branchDirs, one_ne_zero, ite_false, ite_true, List.mem_cons,
              List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl
            · dsimp at hle; omega
            · unfold Active at hv; dsimp at hv; omega

lemma offer_mirror {n : ℕ} {p q : Point} (h : Offer n p q) : Offer n p.swap q.swap := by
  obtain ⟨ha, u, hu, hturn, hnot, hncross⟩ := h
  have htip := mirror_tip (mirror_at n) (p := p) (q := u) ⟨ha, hu⟩
  refine ⟨htip.1, u.swap, htip.2, swap_turn (tip_ne (n := n) ⟨ha, hu⟩) hturn, ?_, ?_⟩
  · exact fun hm => hnot ((mirror_at n p q).mpr hm)
  · rintro ⟨hd, hc⟩
    exact hncross ⟨(diag_swap p q).mp hd, (mirror_across (mirror_at n) p q).mpr hc⟩

lemma case_upper (k : ℕ)
    (h2h : ∀ p q, Offer (2 * 2^k) p q →
      p = (((2^k : ℕ) : ℤ), 2 * ((2^k : ℕ) : ℤ)) ∨ p = (2 * ((2^k : ℕ) : ℤ), ((2^k : ℕ) : ℤ)))
    {p q : Point} (hf : Offer (4 * 2^k) p q) (hup : 3 * ((2^k : ℕ) : ℤ) ≤ 2 * p.2 - p.1) :
    p = (2 * ((2^k : ℕ) : ℤ), 4 * ((2^k : ℕ) : ℤ)) := by
  let h : ℕ := 2^k
  let b : ℤ := h
  have hh : 1 ≤ h := Nat.one_le_pow k 2 (by decide)
  obtain ⟨ha, u, hu, hturn, hnot, hncross⟩ := hf
  obtain ⟨p0, hp0⟩ := lift_surj h p
  obtain ⟨q0, hq0⟩ := lift_surj h q
  obtain ⟨u0, hu0⟩ := lift_surj h u
  subst hp0 hq0 hu0
  have hsl : sl p0 ≤ 0 := by simp only [sl, liftP] at hup ⊢; omega
  have hy : p0.2 ≤ 2 * p0.1 := by unfold Active at ha; simp only [liftP] at ha; omega
  have hpb : 2 * ((liftP h p0).1 + (liftP h p0).2) ≤ 3 * ((4*h : ℕ) : ℤ) + 1 :=
    point_bound (show liftP h u0 ∈ neighbors (structureAt (4*h)) (liftP h p0) by rw [hu]; simp)
  have hsum0 : p0.1 + p0.2 ≤ 3*b := by simp only [liftP] at hpb; omega
  have hsame := same_all (dyadic_row k) (2*h) le_rfl
  by_cases hw : -1 ≤ sl p0
  · exfalso
    rcases is_wall hw hsl hy with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have htle : t ≤ h := by simp only [b] at hsum0; omega
      by_cases ht0 : t = 0
      · subst ht0
        have hp_eq : liftP h (2*(0 : ℕ), (0 : ℕ)) = (b, 2*b) := by simp [liftP, b]
        rw [hp_eq] at hu
        obtain ⟨_, hn1, hn2⟩ := extreme_left_nbrs k
        rw [hu, Finset.mem_singleton] at hn1 hn2
        have := congrArg Prod.fst (hn1.trans hn2.symm)
        dsimp at this; omega
      · by_cases hth : t = h
        · subst hth
          have hp_eq : liftP h (2*(h : ℕ), (h : ℕ)) = (3*b, 3*b) := by
            simp only [liftP, b, Prod.mk.injEq]; omega
          rw [hp_eq] at hu
          obtain ⟨hn1, hn2⟩ := join_point_two_nbrs k
          rw [hu, Finset.mem_singleton] at hn1 hn2
          have := congrArg Prod.fst (hn1.trans hn2.symm)
          dsimp at this; omega
        · have ht_lt : t < h := by omega
          have he1 : mkEdge (apex (t - 1) (t - 1)) (front t t) ∈ structureAt (2*h) := by
            have hfr : front t t = front ((t - 1) + 1) ((t - 1 : ℕ) + 1) := by
              simp only [front, Prod.mk.injEq]; omega
            have hne : ¬ Hot (t - 1) ((t - 1 : ℕ) + 1) := fun hc => by
              have := hot_bounds hc; omega
            have hw1 := west (by simpa using hot_right (t - 1)) hne
            have hm1 : apex (t - 1) ((t - 1 : ℕ) + 1 - 1) ∈
                neighbors (structureAt (2*((t - 1) + 1))) (front ((t - 1) + 1) ((t - 1 : ℕ) + 1)) := by
              rw [hw1]; simp
            rw [show ((t - 1 : ℕ) : ℤ) + 1 - 1 = (t - 1 : ℕ) by omega, ← hfr,
              ← mem_iff (good_at _), edge_swap] at hm1
            rw [show ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 by omega] at hm1
            exact stage_mono (show 2 * ((t - 1) + 1) ≤ 2 * h by omega) hm1
          have he2 : mkEdge (front t t) (apex t t) ∈ structureAt (2*h) :=
            stage_mono (by omega) (hot_edge (hot_right t))
          have hft : front t t = (2*(t : ℤ), (t : ℤ)) := by simp only [front, Prod.mk.injEq]; omega
          have ha1 : sl (apex (t - 1) (t - 1)) ≤ 0 := by simp [sl, apex]; omega
          have ha2 : sl (apex t t) ≤ 0 := by simp [sl, apex]; omega
          have hex1 : ¬ Extra (apex (t - 1) (t - 1)) (2*(t : ℤ), (t : ℤ)) := by
            simp only [Extra, apex, Prod.mk.injEq]; omega
          have hex2 : ¬ Extra (2*(t : ℤ), (t : ℤ)) (apex t t) := by
            simp only [Extra, apex, Prod.mk.injEq]; omega
          rw [hft] at he1 he2
          have hl1 : mkEdge (liftP h (apex (t - 1) (t - 1))) (liftP h (2*(t : ℤ), (t : ℤ))) ∈
              structureAt (4*h) := by
            rw [show 4*h = 2*h + 2*h by omega]
            exact (hsame _ _ ha1 (by simp [sl]) hex1).mpr he1
          have hl2 : mkEdge (liftP h (2*(t : ℤ), (t : ℤ))) (liftP h (apex t t)) ∈
              structureAt (4*h) := by
            rw [show 4*h = 2*h + 2*h by omega]
            exact (hsame _ _ (by simp [sl]) ha2 hex2).mpr he2
          have hn1 := (nbr_mk hl1).2
          have hn2 := (nbr_mk hl2).1
          rw [hu, Finset.mem_singleton] at hn1 hn2
          have heq := lift_inj h (hn1.trans hn2.symm)
          have := congrArg Prod.fst heq
          simp only [apex] at this; omega
    · have ht_lt : t < h := by simp only [b] at hsum0; omega
      have hat : apex t t = (2*(t : ℤ) + 1, (t : ℤ) + 1) := by
        simp only [apex, Prod.mk.injEq]; omega
      have he1 : mkEdge (front t t) (apex t t) ∈ structureAt (2*h) :=
        stage_mono (by omega) (hot_edge (hot_right t))
      have he2 : mkEdge (apex t t) (front (t + 1) (t + 1)) ∈ structureAt (2*h) := by
        have hne : ¬ Hot t ((t : ℤ) + 1) := fun hc => by have := hot_bounds hc; omega
        have hw1 := west (by simpa using hot_right t) hne
        have hm1 : apex t t ∈ neighbors (structureAt (2*(t + 1))) (front (t + 1) (t + 1)) := by
          simpa [show ((t : ℤ) + 1) - 1 = t by omega] using
            (show apex t (((t : ℤ) + 1) - 1) ∈ neighbors (structureAt (2*(t + 1))) (front (t + 1) ((t : ℤ) + 1)) by
              rw [hw1]; simp)
        rw [← mem_iff (good_at _), edge_swap] at hm1
        exact stage_mono (by omega) hm1
      have hf1 : sl (front t t) ≤ 0 := by simp [sl, front]; omega
      have hf2 : sl (front (t + 1) (t + 1)) ≤ 0 := by simp [sl, front]; omega
      have hex1 : ¬ Extra (front t t) (apex t t) := by
        simp only [Extra, front, apex, Prod.mk.injEq]; omega
      have hex2 : ¬ Extra (apex t t) (front (t + 1) (t + 1)) := by
        simp only [Extra, front, apex, Prod.mk.injEq]; omega
      have hl1 : mkEdge (liftP h (front t t)) (liftP h (apex t t)) ∈ structureAt (4*h) := by
        rw [show 4*h = 2*h + 2*h by omega]
        exact (hsame _ _ hf1 (by simp [sl, apex]; omega) hex1).mpr he1
      have hl2 : mkEdge (liftP h (apex t t)) (liftP h (front (t + 1) (t + 1))) ∈ structureAt (4*h) := by
        rw [show 4*h = 2*h + 2*h by omega]
        exact (hsame _ _ (by simp [sl, apex]; omega) hf2 hex2).mpr he2
      rw [hat] at hl1 hl2
      have hn1 := (nbr_mk hl1).2
      have hn2 := (nbr_mk hl2).1
      rw [hu, Finset.mem_singleton] at hn1 hn2
      have heq := lift_inj h (hn1.trans hn2.symm)
      have := congrArg Prod.fst heq
      simp only [front] at this; omega
  · have hsl2 : sl p0 ≤ -2 := by omega
    have ha0 : Active p0 := by
      unfold sl at hsl2
      simp only [Active, Ne, Prod.ext_iff]
      omega
    have hstar := star_iff (dyadic_row k) le_rfl hsame hsl2 hy
    have hu0_eq : neighbors (structureAt (2*h)) p0 = {u0} := by
      ext v
      rw [← hstar, show 2*h + 2*h = 4*h by omega, hu, Finset.mem_singleton, Finset.mem_singleton,
        (lift_inj h).eq_iff]
    have hturn0 : Turn u0 p0 q0 := (turn_shift h u0 p0 q0).mp hturn
    have hprop0 : Proposes (structureAt (2*h)) p0 q0 := ⟨ha0, u0, hu0_eq, hturn0⟩
    have hnot0 : mkEdge p0 q0 ∉ structureAt (2*h) := by
      intro hm
      have hl := (first_copy (dyadic_row k) le_rfl hm).mpr hm
      rw [show 2*h + 2*h = 4*h by omega] at hl
      exact hnot hl
    have hncross0 : ¬ (Diag p0 q0 ∧ mkEdge (Across p0 q0) (Across q0 p0) ∈ structureAt (2*h)) := by
      rintro ⟨hd, hc⟩
      obtain ⟨hx, hyc⟩ := inside_cross hsl2 hprop0
      obtain ⟨_, hexc⟩ := not_extra ha0 q0
      have hl := (hsame (Across p0 q0) (Across q0 p0) hx hyc hexc).mpr hc
      rw [show 2*h + 2*h = 4*h by omega] at hl
      exact hncross ⟨(shift_diag h p0 q0).mpr hd, hl⟩
    have hoff0 : Offer (2*h) p0 q0 := ⟨ha0, u0, hu0_eq, hturn0, hnot0, hncross0⟩
    rcases h2h p0 q0 hoff0 with rfl | rfl
    · simp only [liftP, Prod.mk.injEq]; omega
    · exfalso; simp only [sl] at hsl2; omega

end NarrowCopy

theorem OMA.solution : OMA.R_oeis_a194697_R1_H1_R1.H3 := by
  intro k
  dsimp only
  let h : ℕ := 2^k
  let b : ℤ := h
  have hh1 : 1 ≤ 2*h := by have := Nat.one_le_pow k 2 (by decide); omega
  have hh2 : 1 ≤ 4*h := by omega
  intro h2h_raw p q hf_raw hnotmid
  have h2h : ∀ p q, NarrowCopy.Offer (2*h) p q → p = (b, 2*b) ∨ p = (2*b, b) := by
    intro x y ho
    exact h2h_raw x y ((NarrowCopy.offer_iff_f hh1 x y).mp ho)
  have hf : NarrowCopy.Offer (4*h) p q := (NarrowCopy.offer_iff_f hh2 p q).mpr hf_raw
  by_cases hlow : p.1 + p.2 ≤ 3*b
  · exfalso
    obtain ⟨ha, u, hu, hturn, hnot, hncross⟩ := hf
    have hne : (neighbors (NarrowCopy.structureAt (2*h)) p).Nonempty := by
      exact NarrowCopy.no_new_low_active k h2h (2*h) p ha hlow
        ⟨u, by rw [show 2 * 2^k + 2 * h = 4 * h by omega, hu]; simp⟩
    obtain ⟨u', hu'⟩ := hne
    have hsub : neighbors (NarrowCopy.structureAt (2*h)) p ⊆ {u} := by
      rw [← hu]
      intro z hz
      exact NarrowCopy.nbr_le (by omega) hz
    have heq : u' = u := Finset.mem_singleton.mp (hsub hu')
    rw [heq] at hu'
    have hu2 : neighbors (NarrowCopy.structureAt (2*h)) p = {u} :=
      Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hu')
    have hoff2 : NarrowCopy.Offer (2*h) p q :=
      ⟨ha, u, hu2, hturn, fun hm => hnot (NarrowCopy.stage_mono (by omega) hm),
        fun ⟨hd, hc⟩ => hncross ⟨hd, NarrowCopy.stage_mono (by omega) hc⟩⟩
    rcases h2h p q hoff2 with rfl | rfl
    · obtain ⟨_, hn1, hn2⟩ := NarrowCopy.extreme_left_nbrs k
      rw [hu, Finset.mem_singleton] at hn1 hn2
      have := congrArg Prod.fst (hn1.trans hn2.symm)
      dsimp at this; omega
    · obtain ⟨_, hn1, hn2⟩ := NarrowCopy.extreme_right_nbrs k
      rw [hu, Finset.mem_singleton] at hn1 hn2
      have := congrArg Prod.fst (hn1.trans hn2.symm)
      dsimp at this; omega
  · by_cases hup : 3*b ≤ 2*p.2 - p.1
    · exact .inl (NarrowCopy.case_upper k h2h hf hup)
    · have hrt : 3*b ≤ 2*p.1 - p.2 := by omega
      have hsw := NarrowCopy.case_upper k h2h (NarrowCopy.offer_mirror hf)
        (by simpa [Prod.swap, b, h] using hrt)
      exact .inr (Prod.ext (congrArg Prod.snd hsw) (congrArg Prod.fst hsw))
