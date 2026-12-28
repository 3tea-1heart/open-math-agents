import OMAReductions.R_oeis_a194697_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob
-- Adapted from the Apache-2.0 side-copy proof for A194443 by @thematthewdunlop-cpu:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a194443.R1.H1.lean
-- Apache-2.0 License

/-!
# Interior room transfer for the narrow D-toothpick triangle (`oeis-a194697.R1.H1.R1.H2`)

We prove `OMA.R_oeis_a194697_R1_H1_R1.H2`: assuming that at stage `2 * h` (`h = 2^k`) the only
active vertices that can emit a free, non-crossing edge are the two extreme tips `(h, 2*h)` and
`(2*h, h)`, every active tip at stage `4 * h` in the strict middle region
`3*h < x + y ∧ 2*y - x < 3*h ∧ 2*x - y < 3*h` appears (shifted by `(-h, -h)`) in the finite
room frontier `(C h (2*h)).2`.

The proof adapts the Pascal-front and shifted side-copy machinery (`NarrowCopy`) from the merged
A194443 proof (`proofs/oeis-a194443.R1.H1.lean`) to the identical `step narrowActive` automaton of
`OMA.S_oeis_a194697`, and then proves by mutual parity induction that no same-stage diagonal crossings ever occur in
`structureAt n` (so every active offer comes from a freshly born tip), and tracks step-by-step
edge and fresh-frontier equivalence between `structureAt (2*h + n)` shifted by `(-h, -h)` and
`C h n` for all `0 ≤ n ≤ 2*h`.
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


/-! ## Zero same-stage crossings and fresh-tip parity -/

def FreshParity (n : ℕ) : Prop :=
  1 ≤ n → ∀ v u : Point,
    neighbors (structureAt (n - 1)) v = ∅ →
    neighbors (structureAt n) v = {u} →
    (Odd n → DStep u v) ∧ (Even n → AStep u v) ∧
    (v.1 + v.2) % 2 = (((n / 2) % 2 : ℕ) : ℤ)

def NoSameCross (n : ℕ) : Prop :=
  addedEdges (structureAt n) = freeCandidates (structureAt n)

private lemma fresh_of_free_prev {m : ℕ} (hno : NoSameCross m) {a b w : Point}
    (haA : Active a) (hw : neighbors (structureAt (m + 1)) a = {w}) (hturn : Turn w a b)
    (hfab : mkEdge a b ∈ freeCandidates (structureAt (m + 1))) :
    neighbors (structureAt m) a = ∅ := by
  by_contra hne
  obtain ⟨w', hw'⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hsub : neighbors (structureAt m) a ⊆ {w} := by
    rw [← hw]; intro z hz; exact nbr_le (by omega) hz
  have hweq : w' = w := Finset.mem_singleton.mp (hsub hw')
  rw [hweq] at hw'
  have hw_m : neighbors (structureAt m) a = {w} :=
    Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hw')
  have hfm : mkEdge a b ∈ freeCandidates (structureAt m) := by
    rw [free_pair]
    have hfp' := (free_pair _ _ _).mp hfab
    refine ⟨(raw_pair a b).mpr (.inl ⟨haA, w, hw_m, hturn⟩),
      fun hm => hfp'.2.1 (stage_mono (by omega) hm),
      fun ⟨hd', hc'⟩ => hfp'.2.2 ⟨hd', stage_mono (by omega) hc'⟩⟩
  have hadd_m : mkEdge a b ∈ addedEdges (structureAt m) := by
    rw [hno]; exact hfm
  cases m with
  | zero =>
    have : w ∈ neighbors (structureAt 0) a := by rw [hw_m]; simp
    simp [nbr_iff, structureAt] at this
  | succ m' =>
    have hin : mkEdge a b ∈ structureAt (m' + 2) := by
      rw [stage_union (by omega), Finset.mem_union]
      exact .inr hadd_m
    exact ((free_pair _ _ _).mp hfab).2.1 hin

lemma parity_and_no_cross : ∀ n : ℕ, FreshParity n ∧ NoSameCross n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hfp : FreshParity n := by
      intro hn v u hprev hnow
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hprev
      cases m with
      | zero =>
        have hmem : mkEdge v u ∈ structureAt 1 := (mem_iff (good_at 1)).mpr (by rw [hnow]; simp)
        have hsing : mkEdge v u = mkEdge (0, 0) (1, 1) := Finset.mem_singleton.mp hmem
        rcases edge_eq hsing with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨fun _ => by unfold DStep; omega, fun he => by exfalso; exact Nat.not_even_one he, ?_⟩
          norm_num
        · refine ⟨fun _ => by unfold DStep; omega, fun he => by exfalso; exact Nat.not_even_one he, ?_⟩
          norm_num
      | succ m =>
        have hmem : mkEdge v u ∈ structureAt (m + 2) := (mem_iff (good_at _)).mpr (by rw [hnow]; simp)
        rw [stage_union (by omega), Finset.mem_union] at hmem
        rcases hmem with hold | hnew
        · have hv := (mem_iff (good_at _)).mp hold
          rw [hprev] at hv
          exact (Finset.notMem_empty _ hv).elim
        · have hfree := ((added_pair _ _ _).mp hnew).1
          have hraw := ((free_pair _ _ _).mp hfree).1
          rcases (raw_pair v u).mp hraw with hprop | hprop
          · obtain ⟨_, w, hw, _⟩ := hprop
            have hmw : w ∈ neighbors (structureAt (m + 1)) v := by rw [hw]; simp
            rw [hprev] at hmw
            exact (Finset.notMem_empty _ hmw).elim
          · obtain ⟨huA, w, hw, hturn⟩ := hprop
            have huprev : neighbors (structureAt m) u = ∅ :=
              fresh_of_free_prev (ih m (by omega)).2 huA hw hturn (by rwa [edge_swap])
            have hfp_prev := (ih (m + 1) (by omega)).1 (by omega) u w huprev hw
            refine ⟨?_, ?_, ?_⟩
            · intro hodd
              have hev : Even (m + 1) := by
                rcases Nat.even_or_odd (m + 1) with he | ho
                · exact he
                · exfalso; obtain ⟨r, hr⟩ := ho; obtain ⟨s, hs⟩ := hodd; omega
              exact axial_turn (hfp_prev.2.1 hev) hturn
            · intro hev
              have hodd : Odd (m + 1) := by
                rcases Nat.even_or_odd (m + 1) with he | ho
                · exfalso; obtain ⟨r, hr⟩ := he; obtain ⟨s, hs⟩ := hev; omega
                · exact ho
              exact diagonal_turn (hfp_prev.1 hodd) hturn
            · rcases Nat.even_or_odd (m + 1) with he | ho
              · have hd := axial_turn (hfp_prev.2.1 he) hturn
                unfold DStep at hd
                obtain ⟨r, hr⟩ := he
                have hpar := hfp_prev.2.2
                have hd1 : (m + 1) / 2 = r := by omega
                have hd2 : (m + 1 + 1) / 2 = r := by omega
                rw [hd1] at hpar; rw [hd2]
                omega
              · have ha := diagonal_turn (hfp_prev.1 ho) hturn
                unfold AStep at ha
                obtain ⟨r, hr⟩ := ho
                have hpar := hfp_prev.2.2
                have hd1 : (m + 1) / 2 = r := by omega
                have hd2 : (m + 1 + 1) / 2 = r + 1 := by omega
                rw [hd1] at hpar; rw [hd2]
                omega
    refine ⟨hfp, ?_⟩
    unfold NoSameCross
    ext e
    constructor
    · intro he
      exact (Finset.mem_filter.mp he).1
    · intro he
      have hgood : e = mkEdge e.1 e.2 := by
        obtain ⟨u, v, rfl, _⟩ := raw_iff.mp (Finset.mem_filter.mp he).1
        exact good_mk u v
      rw [hgood] at he ⊢
      rw [added_pair]
      refine ⟨he, ?_⟩
      rintro ⟨hd, hc⟩
      have hside : ∀ a b : Point, Proposes (structureAt n) a b →
          mkEdge a b ∈ freeCandidates (structureAt n) → Diag a b →
          Even n ∧ DStep a b ∧ (a.1 + a.2) % 2 = (((n / 2) % 2 : ℕ) : ℤ) := by
        intro a b ⟨haA, w, hw, hturn⟩ hfab hdab
        cases n with
        | zero =>
          have : w ∈ neighbors (structureAt 0) a := by rw [hw]; simp
          simp [nbr_iff, structureAt] at this
        | succ m =>
          have haprev := fresh_of_free_prev (ih m (by omega)).2 haA hw hturn hfab
          have hpar := hfp (by omega) a w haprev hw
          have hev : Even (m + 1) := by
            rcases Nat.even_or_odd (m + 1) with he' | ho'
            · exact he'
            · exfalso
              have has := diagonal_turn (hpar.1 ho') hturn
              unfold AStep at has; unfold Diag at hdab; omega
          exact ⟨hev, axial_turn (hpar.2.1 hev) hturn, hpar.2.2⟩
      have hfree_diag : ∀ p q : Point,
          mkEdge p q ∈ freeCandidates (structureAt n) → Diag p q →
          DStep p q ∧ (p.1 + p.2) % 2 = (((n / 2) % 2 : ℕ) : ℤ) := by
        intro p q hfe hdpq
        have hraw := ((free_pair _ _ _).mp hfe).1
        rcases (raw_pair p q).mp hraw with hp | hp
        · have hr := hside p q hp hfe hdpq
          exact ⟨hr.2.1, hr.2.2⟩
        · have hr := hside q p hp (by rwa [edge_swap]) ⟨Ne.symm hdpq.1, Ne.symm hdpq.2⟩
          have hds : DStep p q := by unfold DStep at hr ⊢; omega
          exact ⟨hds, by unfold DStep at hds; have := hr.2.2; omega⟩
      have h1 := hfree_diag e.1 e.2 he hd
      have h2 := hfree_diag (Across e.1 e.2) (Across e.2 e.1) hc (diag_reverse hd)
      have hds := h1.1
      unfold DStep at hds
      have ha1 := h1.2
      have ha2 := h2.2
      simp only [Across] at ha2
      omega

lemma added_eq_free (n : ℕ) : addedEdges (structureAt n) = freeCandidates (structureAt n) :=
  (parity_and_no_cross n).2

lemma fresh_of_offer {n : ℕ} (hn : 1 ≤ n) {v w : Point} (ho : Offer n v w) :
    neighbors (structureAt (n - 1)) v = ∅ := by
  obtain ⟨ha, u, hu, hturn, hnot, hncross⟩ := ho
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hfm : mkEdge v w ∈ freeCandidates (structureAt (m + 1)) := by
    rw [free_pair]
    exact ⟨(raw_pair v w).mpr (.inl ⟨ha, u, hu, hturn⟩), hnot, hncross⟩
  exact fresh_of_free_prev (added_eq_free m) ha hu hturn hfm

/-! ## Room geometry and step-by-step transfer for `oeis-a194697.R1.H1.R1.H2` -/

def sh (b : ℤ) (p : Point) : Point := (p.1 + b, p.2 + b)

def M (b : ℤ) (p : Point) : Prop :=
  b < p.1 + p.2 ∧ 2 * p.2 - p.1 < 2 * b ∧ 2 * p.1 - p.2 < 2 * b

def MidEdge (b : ℤ) (p q : Point) : Prop := M b p ∨ M b q

def roomL (h : ℕ) (i : ℕ) : Point := (i, (h : ℤ) + ((i : ℤ) + 1) / 2)

def roomPair (p q : Point) : Finset Edge := {mkEdge p q, mkEdge p.swap q.swap}

def roomRoof (h : ℕ) : Finset Edge :=
  (Finset.range (2 * h)).biUnion fun i => roomPair (roomL h i) (roomL h (i + 1))

def roomBack (h : ℕ) : Finset Edge :=
  (Finset.range h).biUnion fun i =>
    let p : Point := (i, (h : ℤ) - 1 - i)
    {mkEdge p (p + (1, 0)), mkEdge p (p + (0, 1))}

def roomV (S : Finset Edge) : Finset Point := S.biUnion fun e => {e.1, e.2}

def roomOk (S : Finset Edge) (e : Edge) : Prop := isDiag e = false ∨ oppDiag e ∉ S

instance (S : Finset Edge) (e : Edge) : Decidable (roomOk S e) := by
  unfold roomOk; infer_instance

def roomJets (h n : ℕ) : Finset Edge :=
  let p := roomL h n
  if 2 ≤ n ∧ n < 2 * h ∧ n % 2 = 0 then roomPair p (p + (1, -1)) else ∅

def roomRaw (h n : ℕ) (z : Finset Edge × Finset Edge) : Finset Edge :=
  z.2.biUnion (fun e => (branchDirs (e.1 - e.2)).toFinset.image fun d => mkEdge e.1 (e.1 + d)) ∪
    (roomJets h n).image (fun e => mkEdge e.1 e.2)

def roomF (h n : ℕ) (z : Finset Edge × Finset Edge) : Finset Edge :=
  (roomRaw h n z).filter fun e => e ∉ z.1 ∧ roomOk z.1 e

def roomS (h n : ℕ) (z : Finset Edge × Finset Edge) : Finset Edge :=
  (roomF h n z).filter (roomOk (roomF h n z))

def roomStep (h n : ℕ) (z : Finset Edge × Finset Edge) : Finset Edge × Finset Edge :=
  let s := roomS h n z
  let P := (roomV s \ roomV z.1).filter fun p => (neighbors s p).card = 1
  (z.1 ∪ s, P.biUnion fun p => (neighbors s p).image fun u => (p, u))

def roomC (h : ℕ) : ℕ → Finset Edge × Finset Edge :=
  Nat.rec (motive := fun _ => Finset Edge × Finset Edge)
    (roomBack h ∪ roomRoof h, ∅) (roomStep h)

lemma roomOk_iff (S : Finset Edge) (p q : Point) :
    roomOk S (mkEdge p q) ↔ ¬ (Diag p q ∧ mkEdge (Across p q) (Across q p) ∈ S) := by
  unfold roomOk
  rw [← diagonal_pair p q, ← opposite_pair p q]
  cases isDiag (mkEdge p q) <;> simp

lemma sh_inj (b : ℤ) : Function.Injective (sh b) := by
  intro p q h
  simp only [sh, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

lemma sh_surj (b : ℤ) (p : Point) : ∃ q : Point, sh b q = p :=
  ⟨(p.1 - b, p.2 - b), by ext <;> simp [sh]⟩

lemma sh_turn (b : ℤ) (u v w : Point) :
    Turn (sh b u) (sh b v) (sh b w) ↔ Turn u v w := by
  simp only [Turn, sh, Prod.mk.injEq]
  constructor
  · rintro ⟨d, hd, h1, h2⟩
    refine ⟨d, ?_, by ext <;> dsimp <;> omega⟩
    have heq : (v.1 + b - (u.1 + b), v.2 + b - (u.2 + b)) = (v.1 - u.1, v.2 - u.2) := by
      simp only [Prod.mk.injEq]; omega
    rwa [heq] at hd
  · rintro ⟨d, hd, rfl⟩
    refine ⟨d, ?_, by omega, by omega⟩
    have heq : (v.1 + b - (u.1 + b), v.2 + b - (u.2 + b)) = (v.1 - u.1, v.2 - u.2) := by
      simp only [Prod.mk.injEq]; omega
    rwa [heq]

lemma sh_across (b : ℤ) (p q : Point) : Across (sh b p) (sh b q) = sh b (Across p q) := rfl

lemma sh_diag (b : ℤ) (p q : Point) : Diag (sh b p) (sh b q) ↔ Diag p q := by
  simp [Diag, sh]

lemma sh_liftP (h : ℕ) (p : Point) :
    sh h p = liftP h (p.1, p.2 - (h : ℤ)) := by
  ext
  · simp only [sh, liftP]
  · simp only [sh, liftP]; omega

lemma M_active {b : ℤ} (_hb : 1 ≤ b) {p : Point} (hp : M b p) : Active (sh b p) := by
  unfold M at hp
  simp only [Active, sh, Ne, Prod.mk.injEq]
  omega

lemma mem_roomV_iff {S : Finset Edge} (_hS : Good S) (p : Point) :
    p ∈ roomV S ↔ (neighbors S p).Nonempty := by
  constructor
  · intro hp
    obtain ⟨e, he, hpe⟩ := Finset.mem_biUnion.mp hp
    rw [Finset.mem_insert, Finset.mem_singleton] at hpe
    rcases hpe with rfl | rfl
    · exact ⟨e.2, nbr_iff.mpr (.inl he)⟩
    · exact ⟨e.1, nbr_iff.mpr (.inr he)⟩
  · rintro ⟨u, hu⟩
    rcases nbr_iff.mp hu with he | he
    · exact Finset.mem_biUnion.mpr ⟨(p, u), he, by simp⟩
    · exact Finset.mem_biUnion.mpr ⟨(u, p), he, by simp⟩

lemma back_good (h : ℕ) : Good (roomBack h) := by
  intro e he
  obtain ⟨i, _, he'⟩ := Finset.mem_biUnion.mp he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he'
  rcases he' with rfl | rfl <;> exact good_mk _ _

lemma roof_good (h : ℕ) : Good (roomRoof h) := by
  intro e he
  obtain ⟨i, _, he'⟩ := Finset.mem_biUnion.mp he
  simp only [roomPair, Finset.mem_insert, Finset.mem_singleton] at he'
  rcases he' with rfl | rfl <;> exact good_mk _ _

lemma roomRaw_good (h n : ℕ) (z : Finset Edge × Finset Edge) : Good (roomRaw h n z) := by
  intro e he
  rcases Finset.mem_union.mp he with h1 | h2
  · obtain ⟨_, _, h1'⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1'
    exact good_mk _ _
  · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
    exact good_mk _ _

lemma roomJets_image (h n : ℕ) :
    (roomJets h n).image (fun e => mkEdge e.1 e.2) = roomJets h n := by
  ext e
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨e', he', rfl⟩
    unfold roomJets at he'
    split_ifs at he' with hc
    · simp only [roomPair, Finset.mem_insert, Finset.mem_singleton] at he'
      rcases he' with rfl | rfl
      · rw [← good_mk]; simp [roomJets, hc, roomPair]
      · rw [← good_mk]; simp [roomJets, hc, roomPair]
    · exact (Finset.notMem_empty _ he').elim
  · intro he
    refine ⟨e, he, ?_⟩
    unfold roomJets at he
    split_ifs at he with hc
    · simp only [roomPair, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> exact (good_mk _ _).symm
    · exact (Finset.notMem_empty _ he).elim

lemma roomBack_not_M (h : ℕ) {p q : Point} (he : mkEdge p q ∈ roomBack h) :
    ¬ MidEdge h p q := by
  obtain ⟨i, hi, he'⟩ := Finset.mem_biUnion.mp he
  rw [Finset.mem_range] at hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at he'
  rintro (hm | hm) <;> (unfold M at hm; rcases he' with h1 | h1 <;>
    (rcases edge_eq h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hm <;> omega))

lemma roomRoof_not_M (h : ℕ) {p q : Point} (he : mkEdge p q ∈ roomRoof h) :
    ¬ MidEdge h p q := by
  obtain ⟨i, hi, he'⟩ := Finset.mem_biUnion.mp he
  rw [Finset.mem_range] at hi
  simp only [roomPair, Finset.mem_insert, Finset.mem_singleton] at he'
  rintro (hm | hm) <;> (unfold M at hm; rcases he' with h1 | h1 <;>
    (rcases edge_eq h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
     simp only [roomL, Prod.swap] at hm <;> omega))

lemma mem_roomV_back_of_bounds {h : ℕ} (hh : 1 ≤ h) {q : Point}
    (hlo : (h : ℤ) - 1 ≤ q.1 + q.2) (hhi : q.1 + q.2 ≤ h)
    (h0 : 0 ≤ q.1) (h1 : q.1 ≤ h) (h2 : 0 ≤ q.2) (_h3 : q.2 ≤ h) :
    q ∈ roomV (roomBack h) := by
  by_cases hsum : q.1 + q.2 = (h : ℤ) - 1
  · let i : ℕ := q.1.toNat
    have hi : i < h := by omega
    have hq : q = ((i : ℤ), (h : ℤ) - 1 - i) := by ext <;> simp only [i] <;> omega
    refine Finset.mem_biUnion.mpr ⟨mkEdge q (q + (1, 0)), ?_, ?_⟩
    · refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
      rw [← hq]; simp
    · rcases edgeCases q (q + (1, 0)) with he | he <;> rw [he] <;> simp
  · have hsum' : q.1 + q.2 = h := by omega
    by_cases hq0 : q.1 = 0
    · let p0 : Point := ((0 : ℕ), (h : ℤ) - 1 - (0 : ℕ))
      have hq : q = p0 + (0, 1) := by ext <;> dsimp [p0] <;> omega
      refine Finset.mem_biUnion.mpr ⟨mkEdge p0 q, ?_, ?_⟩
      · refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        rw [hq]; simp [p0]
      · rcases edgeCases p0 q with he | he <;> rw [he] <;> simp
    · let i : ℕ := (q.1 - 1).toNat
      have hi : i < h := by omega
      let pi : Point := ((i : ℤ), (h : ℤ) - 1 - i)
      have hq : q = pi + (1, 0) := by ext <;> dsimp [pi, i] <;> omega
      refine Finset.mem_biUnion.mpr ⟨mkEdge pi q, ?_, ?_⟩
      · refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
        rw [hq]; simp [pi]
      · rcases edgeCases pi q with he | he <;> rw [he] <;> simp

lemma mem_roomV_roof_L (h i : ℕ) (hi : i ≤ 2 * h) (hh : 1 ≤ h) :
    roomL h i ∈ roomV (roomRoof h) := by
  by_cases hlt : i < 2 * h
  · refine Finset.mem_biUnion.mpr ⟨mkEdge (roomL h i) (roomL h (i + 1)), ?_, ?_⟩
    · refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hlt, ?_⟩
      simp [roomPair]
    · rcases edgeCases (roomL h i) (roomL h (i + 1)) with he | he <;> rw [he] <;> simp
  · have hie : i = 2 * h := by omega
    subst hie
    refine Finset.mem_biUnion.mpr ⟨mkEdge (roomL h (2 * h - 1)) (roomL h (2 * h)), ?_, ?_⟩
    · refine Finset.mem_biUnion.mpr ⟨2 * h - 1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [show 2 * h - 1 + 1 = 2 * h by omega]; simp [roomPair]
    · rcases edgeCases (roomL h (2 * h - 1)) (roomL h (2 * h)) with he | he <;> rw [he] <;> simp

lemma mem_roomV_roof_L_swap (h i : ℕ) (hi : i ≤ 2 * h) (hh : 1 ≤ h) :
    (roomL h i).swap ∈ roomV (roomRoof h) := by
  by_cases hlt : i < 2 * h
  · refine Finset.mem_biUnion.mpr ⟨mkEdge (roomL h i).swap (roomL h (i + 1)).swap, ?_, ?_⟩
    · refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hlt, ?_⟩
      simp [roomPair]
    · rcases edgeCases (roomL h i).swap (roomL h (i + 1)).swap with he | he <;> rw [he] <;> simp
  · have hie : i = 2 * h := by omega
    subst hie
    refine Finset.mem_biUnion.mpr ⟨mkEdge (roomL h (2 * h - 1)).swap (roomL h (2 * h)).swap, ?_, ?_⟩
    · refine Finset.mem_biUnion.mpr ⟨2 * h - 1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [show 2 * h - 1 + 1 = 2 * h by omega]; simp [roomPair]
    · rcases edgeCases (roomL h (2 * h - 1)).swap (roomL h (2 * h)).swap with he | he <;>
        rw [he] <;> simp

lemma step_exit_M {h : ℕ} (hh : 1 ≤ h) {p q : Point} (hp : M h p) (hq : ¬ M h q)
    (hstep : -1 ≤ q.1 - p.1 ∧ q.1 - p.1 ≤ 1 ∧ -1 ≤ q.2 - p.2 ∧ q.2 - p.2 ≤ 1) :
    q ∈ roomV (roomBack h ∪ roomRoof h) ∨
      (Diag p q ∧ mkEdge (Across p q) (Across q p) ∈ roomRoof h) := by
  unfold M at hp hq
  by_cases hlow : q.1 + q.2 ≤ h
  · left
    have hmem : q ∈ roomV (roomBack h) :=
      mem_roomV_back_of_bounds hh (by omega) hlow (by omega) (by omega) (by omega) (by omega)
    obtain ⟨e, he, hqe⟩ := Finset.mem_biUnion.mp hmem
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_union_left _ he, hqe⟩
  · by_cases hup : 2 * (h : ℤ) ≤ 2 * q.2 - q.1
    · have hq0 : 0 ≤ q.1 := by omega
      have hqhi : q.1 ≤ 2 * (h : ℤ) := by omega
      let i : ℕ := q.1.toNat
      have hi : i ≤ 2 * h := by omega
      by_cases hon : q = roomL h i
      · left
        rw [hon]
        obtain ⟨e, he, hqe⟩ := Finset.mem_biUnion.mp (mem_roomV_roof_L h i hi hh)
        exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_union_right _ he, hqe⟩
      · right
        have hdiag : Diag p q := by
          unfold Diag
          by_contra hnd
          have heq : q = roomL h i := by
            ext <;> simp only [roomL, i] <;> omega
          exact hon heq
        refine ⟨hdiag, ?_⟩
        have h2m : q.1 % 2 = 0 ∧ q.2 = (h : ℤ) + q.1 / 2 + 1 ∧ p.1 = q.1 + 1 ∧ p.2 = q.2 - 1 := by
          have : q ≠ roomL h i := hon
          simp only [roomL, i, Ne, Prod.ext_iff] at this
          omega
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
        have hL1 : Across q p = roomL h i := by
          ext <;> simp only [Across, roomL, i] <;> omega
        have hL2 : Across p q = roomL h (i + 1) := by
          ext <;> simp only [Across, roomL, i] <;> omega
        rw [edge_swap, hL1, hL2]
        simp [roomPair]
    · have hrt : 2 * (h : ℤ) ≤ 2 * q.1 - q.2 := by omega
      have hq0 : 0 ≤ q.2 := by omega
      have hqhi : q.2 ≤ 2 * (h : ℤ) := by omega
      let i : ℕ := q.2.toNat
      have hi : i ≤ 2 * h := by omega
      by_cases hon : q = (roomL h i).swap
      · left
        rw [hon]
        obtain ⟨e, he, hqe⟩ := Finset.mem_biUnion.mp (mem_roomV_roof_L_swap h i hi hh)
        exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_union_right _ he, hqe⟩
      · right
        have hdiag : Diag p q := by
          unfold Diag
          by_contra hnd
          have heq : q = (roomL h i).swap := by
            ext <;> simp only [roomL, Prod.swap, i] <;> omega
          exact hon heq
        refine ⟨hdiag, ?_⟩
        have h2m : q.2 % 2 = 0 ∧ q.1 = (h : ℤ) + q.2 / 2 + 1 ∧ p.2 = q.2 + 1 ∧ p.1 = q.1 - 1 := by
          have : q ≠ (roomL h i).swap := hon
          simp only [roomL, Prod.swap, i, Ne, Prod.ext_iff] at this
          omega
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
        have hL1 : Across p q = (roomL h i).swap := by
          ext <;> simp only [Across, roomL, Prod.swap, i] <;> omega
        have hL2 : Across q p = (roomL h (i + 1)).swap := by
          ext <;> simp only [Across, roomL, Prod.swap, i] <;> omega
        rw [hL1, hL2]
        simp [roomPair]

private lemma oppDiag_boundary_dir {h : ℕ} (hh : 2 ≤ h) {p q : Point}
    (hq1 : q.1 = p.1 + 1) (hq2 : q.2 = p.2 + 1 ∨ q.2 = p.2 - 1)
    (hmid : MidEdge h p q) (hnot : ¬ MidEdge h (Across p q) (Across q p)) :
    ((Across p q).1 + (Across p q).2 = h ∧ (Across q p).1 + (Across q p).2 = h) ∨
    (∃ m : ℕ, m < h ∧
      (mkEdge (Across p q) (Across q p) = mkEdge (roomL h (2 * m)) (roomL h (2 * m + 1)) ∨
       mkEdge (Across p q) (Across q p) = mkEdge (roomL h (2 * m)).swap (roomL h (2 * m + 1)).swap)) ∨
    mkEdge (Across p q) (Across q p) = mkEdge (2 * (h : ℤ) - 2, 2 * (h : ℤ) - 1) (2 * (h : ℤ) - 1, 2 * (h : ℤ) - 2) ∨
    mkEdge (Across p q) (Across q p) = mkEdge (2 * (h : ℤ) - 1, 2 * (h : ℤ)) (2 * (h : ℤ), 2 * (h : ℤ) - 1) := by
  unfold MidEdge M at hmid hnot
  push Not at hnot
  have ha := hnot.1
  have hc := hnot.2
  simp only [Across] at ha hc ⊢
  rcases hq2 with hq2 | hq2
  · by_cases hback : p.1 + q.2 = h ∧ q.1 + p.2 = h
    · exact .inl hback
    · right; right
      by_cases he1 : p.1 = 2 * (h : ℤ) - 2
      · left
        have h1 : (p.1, q.2) = (2 * (h : ℤ) - 2, 2 * (h : ℤ) - 1) := by ext <;> omega
        have h2 : (q.1, p.2) = (2 * (h : ℤ) - 1, 2 * (h : ℤ) - 2) := by ext <;> omega
        rw [h1, h2]
      · right
        have h1 : (p.1, q.2) = (2 * (h : ℤ) - 1, 2 * (h : ℤ)) := by ext <;> omega
        have h2 : (q.1, p.2) = (2 * (h : ℤ), 2 * (h : ℤ) - 1) := by ext <;> omega
        rw [h1, h2]
  · by_cases htop : 2 * (h : ℤ) ≤ 2 * q.2 - p.1 ∧ 2 * (h : ℤ) ≤ 2 * p.2 - q.1
    · right; left
      have hp0 : 0 ≤ p.1 := by omega
      have hpe : p.1 % 2 = 0 := by omega
      have hplt : p.1 < 2 * (h : ℤ) := by omega
      let m : ℕ := (p.1 / 2).toNat
      refine ⟨m, by omega, .inl ?_⟩
      have h1 : (p.1, q.2) = roomL h (2 * m) := by ext <;> simp only [roomL, m] <;> omega
      have h2 : (q.1, p.2) = roomL h (2 * m + 1) := by ext <;> simp only [roomL, m] <;> omega
      rw [h1, h2]
    · right; left
      have hrt : 2 * (h : ℤ) ≤ 2 * p.1 - q.2 ∧ 2 * (h : ℤ) ≤ 2 * q.1 - p.2 := by omega
      have hq0 : 0 ≤ q.2 := by omega
      have hqe : q.2 % 2 = 0 := by omega
      have hqlt : q.2 < 2 * (h : ℤ) := by omega
      let m : ℕ := (q.2 / 2).toNat
      refine ⟨m, by omega, .inr ?_⟩
      have h1 : (p.1, q.2) = (roomL h (2 * m)).swap := by
        ext <;> simp only [roomL, Prod.swap, m] <;> omega
      have h2 : (q.1, p.2) = (roomL h (2 * m + 1)).swap := by
        ext <;> simp only [roomL, Prod.swap, m] <;> omega
      rw [h1, h2]

lemma oppDiag_boundary {h : ℕ} (hh : 2 ≤ h) {p q : Point}
    (hds : DStep p q) (hmid : MidEdge h p q)
    (hnot : ¬ MidEdge h (Across p q) (Across q p)) :
    ((Across p q).1 + (Across p q).2 = h ∧ (Across q p).1 + (Across q p).2 = h) ∨
    (∃ m : ℕ, m < h ∧
      (mkEdge (Across p q) (Across q p) = mkEdge (roomL h (2 * m)) (roomL h (2 * m + 1)) ∨
       mkEdge (Across p q) (Across q p) = mkEdge (roomL h (2 * m)).swap (roomL h (2 * m + 1)).swap)) ∨
    mkEdge (Across p q) (Across q p) = mkEdge (2 * (h : ℤ) - 2, 2 * (h : ℤ) - 1) (2 * (h : ℤ) - 1, 2 * (h : ℤ) - 2) ∨
    mkEdge (Across p q) (Across q p) = mkEdge (2 * (h : ℤ) - 1, 2 * (h : ℤ)) (2 * (h : ℤ), 2 * (h : ℤ) - 1) := by
  rcases hds.1 with hq1 | hq1
  · exact oppDiag_boundary_dir hh hq1 hds.2 hmid hnot
  · have hres := oppDiag_boundary_dir hh (p := q) (q := p) (by omega)
      (by rcases hds.2 with h2 | h2 <;> omega)
      (by unfold MidEdge at hmid ⊢; tauto)
      (by unfold MidEdge at hnot ⊢; tauto)
    rw [edge_swap (Across p q) (Across q p)]
    simpa [and_comm] using hres

lemma roof_diag_in_S {k m n : ℕ} (hm : m < 2^k) (hmn : 2 * m + 1 ≤ n) :
    let h : ℕ := 2^k
    mkEdge (sh h (roomL h (2 * m))) (sh h (roomL h (2 * m + 1))) ∈ structureAt (2 * h + n) ∧
    mkEdge (sh h (roomL h (2 * m)).swap) (sh h (roomL h (2 * m + 1)).swap) ∈ structureAt (2 * h + n) := by
  intro h
  have h1 : sh h (roomL h (2 * m)) = front (h + m) m := by
    ext <;> simp only [sh, roomL, front] <;> omega
  have h2 : sh h (roomL h (2 * m + 1)) = apex (h + m) m := by
    ext <;> simp only [sh, roomL, apex] <;> omega
  have he : mkEdge (sh h (roomL h (2 * m))) (sh h (roomL h (2 * m + 1))) ∈ structureAt (2 * h + n) := by
    rw [h1, h2]
    exact stage_mono (show 2 * (h + m) + 1 ≤ 2 * h + n by omega) (hot_edge (dyadic_row k m hm))
  refine ⟨he, ?_⟩
  have hsw := (mirror_at (2 * h + n) _ _).mp he
  have hs1 : (sh h (roomL h (2 * m))).swap = sh h (roomL h (2 * m)).swap := rfl
  have hs2 : (sh h (roomL h (2 * m + 1))).swap = sh h (roomL h (2 * m + 1)).swap := rfl
  rwa [hs1, hs2] at hsw

lemma no_back_diag_in_S (k : ℕ)
    (h2h : ∀ p q, Offer (2 * 2^k) p q →
      p = (((2^k : ℕ) : ℤ), 2 * ((2^k : ℕ) : ℤ)) ∨ p = (2 * ((2^k : ℕ) : ℤ), ((2^k : ℕ) : ℤ)))
    (n : ℕ) {a c : Point} (ha : a.1 + a.2 = (2^k : ℕ)) (hc : c.1 + c.2 = (2^k : ℕ))
    (ha0 : 0 ≤ a.1 ∧ 0 ≤ a.2) (hc0 : 0 ≤ c.1 ∧ 0 ≤ c.2)
    (hd : Diag a c) :
    mkEdge (sh (2^k : ℕ) a) (sh (2^k : ℕ) c) ∉ structureAt (2 * 2^k + n) := by
  let h : ℕ := 2^k
  let b : ℤ := h
  have hh : 1 ≤ h := Nat.one_le_pow k 2 (by decide)
  induction n with
  | zero =>
    intro hm
    have hn : sh b c ∈ neighbors (structureAt (2 * h)) (sh b a) := (nbr_mk hm).1
    have hfi := front_in (t := h) (show (sh b a).1 + (sh b a).2 = 3 * (h : ℤ) by simp only [sh, b]; omega) hn
    simp only [sh] at hfi
    unfold Diag at hd
    omega
  | succ n ih =>
    intro hm
    rw [show 2 * 2^k + (n + 1) = 2 * h + n + 1 by omega, stage_union (by omega), Finset.mem_union] at hm
    rcases hm with hold | hnew
    · exact ih hold
    · have hfree := ((added_pair _ _ _).mp hnew).1
      have hraw := ((free_pair _ _ _).mp hfree).1
      have hside : ∀ u v : Point, u.1 + u.2 = b → v.1 + v.2 = b →
          0 ≤ u.1 ∧ 0 ≤ u.2 → 0 ≤ v.1 ∧ 0 ≤ v.2 → Diag u v →
          Proposes (structureAt (2 * h + n)) (sh b u) (sh b v) →
          mkEdge (sh b u) (sh b v) ∈ freeCandidates (structureAt (2 * h + n)) → False := by
        intro u v hu hv hu0 hv0 hduv ⟨huA, w, hw, hturn⟩ hfe
        have hne : (neighbors (structureAt (2 * h)) (sh b u)).Nonempty :=
          no_new_low_active k h2h n (sh b u) huA (by simp only [sh, b, h]; omega) ⟨w, by rw [hw]; simp⟩
        obtain ⟨w', hw'⟩ := hne
        have hsub : neighbors (structureAt (2 * h)) (sh b u) ⊆ {w} := by
          rw [← hw]; intro z hz; exact nbr_le (by omega) hz
        have heq : w' = w := Finset.mem_singleton.mp (hsub hw')
        rw [heq] at hw'
        have hw2 : neighbors (structureAt (2 * h)) (sh b u) = {w} :=
          Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hw')
        have hfe' := (free_pair _ _ _).mp hfe
        have hoff : Offer (2 * h) (sh b u) (sh b v) :=
          ⟨huA, w, hw2, hturn, fun m => hfe'.2.1 (stage_mono (by omega) m),
            fun ⟨d', m⟩ => hfe'.2.2 ⟨d', stage_mono (by omega) m⟩⟩
        rcases h2h (sh b u) (sh b v) hoff with hsu | hsu
        · have hw_eq : w = (b, 2 * b - 1) := by
            have h1 : neighbors (structureAt (2 * h)) (b, 2 * b) = {(b, 2 * b - 1)} :=
              (extreme_left_nbrs k).1
            rw [← hsu, hw2, Finset.singleton_inj] at h1
            exact h1
          subst hw_eq
          obtain ⟨d, hdb, hdv⟩ := hturn
          rw [hsu] at hdb hdv
          have hdir : (((b, 2 * b) : Point).1 - (b, 2 * b - 1).1,
              ((b, 2 * b) : Point).2 - (b, 2 * b - 1).2) = (0, 1) := by
            simp only [Prod.mk.injEq]; omega
          change d ∈ branchDirs (((b, 2 * b) : Point).1 - (b, 2 * b - 1).1,
              ((b, 2 * b) : Point).2 - (b, 2 * b - 1).2) at hdb
          rw [hdir] at hdb
          simp only [branchDirs, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hdb
          rcases hdb with rfl | rfl <;> (simp only [sh, b, h, Prod.mk.injEq] at hsu hdv; omega)
        · have hw_eq : w = (2 * b - 1, b) := by
            have h1 : neighbors (structureAt (2 * h)) (2 * b, b) = {(2 * b - 1, b)} :=
              (extreme_right_nbrs k).1
            rw [← hsu, hw2, Finset.singleton_inj] at h1
            exact h1
          subst hw_eq
          obtain ⟨d, hdb, hdv⟩ := hturn
          rw [hsu] at hdb hdv
          have hdir : (((2 * b, b) : Point).1 - (2 * b - 1, b).1,
              ((2 * b, b) : Point).2 - (2 * b - 1, b).2) = (1, 0) := by
            simp only [Prod.mk.injEq]; omega
          change d ∈ branchDirs (((2 * b, b) : Point).1 - (2 * b - 1, b).1,
              ((2 * b, b) : Point).2 - (2 * b - 1, b).2) at hdb
          rw [hdir] at hdb
          simp only [branchDirs, one_ne_zero, ite_false, ite_true, List.mem_cons,
            List.not_mem_nil, or_false] at hdb
          rcases hdb with rfl | rfl <;> (simp only [sh, b, h, Prod.mk.injEq] at hsu hdv; omega)
      rcases (raw_pair _ _).mp hraw with hp | hp
      · exact hside a c ha hc ha0 hc0 hd hp hfree
      · exact hside c a hc ha hc0 ha0 ⟨Ne.symm hd.1, Ne.symm hd.2⟩ hp (by rwa [edge_swap])

lemma no_top_corner_in_S {k n : ℕ} (hk : 1 ≤ k) (hn : n < 2 * 2^k) :
    let h : ℕ := 2^k
    mkEdge (sh h (2 * (h : ℤ) - 1, 2 * (h : ℤ))) (sh h (2 * (h : ℤ), 2 * (h : ℤ) - 1)) ∉
      structureAt (2 * h + n) := by
  intro h hm
  have hh : 2 ≤ h := by
    have : 2^1 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    simpa using this
  have h1 : sh h (2 * (h : ℤ) - 1, 2 * (h : ℤ)) = apex (2 * h - 1) (h - 1) := by
    ext <;> simp only [sh, apex] <;> omega
  have hmem : sh h (2 * (h : ℤ), 2 * (h : ℤ) - 1) ∈
      neighbors (structureAt (2 * h + n)) (apex (2 * h - 1) (h - 1)) := by
    rw [← h1]; exact (nbr_mk hm).1
  have hpb := point_bound hmem
  have hne : n = 2 * h - 1 := by simp only [apex] at hpb; omega
  subst hne
  have hhot : Hot (2 * h - 1) ((h : ℤ) - 1) := by
    have ht := dyadic_row k (h - 1) (by omega)
    rw [show h + (h - 1) = 2 * h - 1 by omega, show ((h - 1 : ℕ) : ℤ) = (h : ℤ) - 1 by omega] at ht
    exact ht
  have hap := apex_neighbors hhot
  rw [show 2 * h + (2 * h - 1) = 2 * (2 * h - 1) + 1 by omega, hap, Finset.mem_singleton] at hmem
  have := congrArg Prod.fst hmem
  simp only [sh, front] at this
  omega

lemma last_jet_in_S_iff {k n : ℕ} (hk : 1 ≤ k) (_hn : n ≤ 2 * 2^k) :
    let h : ℕ := 2^k
    mkEdge (sh h (2 * (h : ℤ) - 2, 2 * (h : ℤ) - 1)) (sh h (2 * (h : ℤ) - 1, 2 * (h : ℤ) - 2)) ∈
      structureAt (2 * h + n) ↔ 2 * h - 1 ≤ n := by
  intro h
  have hh : 2 ≤ h := by
    have : 2^1 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    simpa using this
  constructor
  · intro hm
    by_contra hlt
    have hle : n ≤ 2 * h - 2 := by omega
    have hm' : mkEdge (sh h (2 * (h : ℤ) - 2, 2 * (h : ℤ) - 1))
        (sh h (2 * (h : ℤ) - 1, 2 * (h : ℤ) - 2)) ∈ structureAt (2 * (2 * h - 1)) :=
      stage_mono (show 2 * h + n ≤ 2 * (2 * h - 1) by omega) hm
    have hn1 := (nbr_mk hm').1
    have hfi := front_in (t := 2 * h - 1)
      (show (sh h (2 * (h : ℤ) - 2, 2 * (h : ℤ) - 1)).1 +
        (sh h (2 * (h : ℤ) - 2, 2 * (h : ℤ) - 1)).2 = 3 * ((2 * h - 1 : ℕ) : ℤ) by
          simp only [sh]; omega) hn1
    simp only [sh] at hfi
    omega
  · intro hge
    have hew := emit_west (dyadic_row k) (h - 1) (by omega) (by omega)
    have h1 : liftP h (2 * ((h - 1 : ℕ) : ℤ), ((h - 1 : ℕ) : ℤ)) =
        sh h (2 * (h : ℤ) - 2, 2 * (h : ℤ) - 1) := by
      ext <;> simp only [liftP, sh] <;> omega
    have h2 : liftP h (2 * ((h - 1 : ℕ) : ℤ) + 1, ((h - 1 : ℕ) : ℤ) - 1) =
        sh h (2 * (h : ℤ) - 1, 2 * (h : ℤ) - 2) := by
      ext <;> simp only [liftP, sh] <;> omega
    rw [h1, h2] at hew
    exact stage_mono (show 2 * h + 2 * (h - 1) + 1 ≤ 2 * h + n by omega) hew

def RoomInv (k n : ℕ) : Prop :=
  let h : ℕ := 2^k
  let b : ℤ := h
  let z := roomC h n
  let Sn := structureAt (2 * h + n)
  Good z.1 ∧
  (roomBack h ∪ roomRoof h) ⊆ z.1 ∧
  (∀ e ∈ z.1, e ∈ roomBack h ∪ roomRoof h ∨ MidEdge b e.1 e.2 ∨
    e = mkEdge (2 * b - 2, 2 * b - 1) (2 * b - 1, 2 * b - 2)) ∧
  (∀ p q : Point, MidEdge b p q → (mkEdge (sh b p) (sh b q) ∈ Sn ↔ mkEdge p q ∈ z.1)) ∧
  (mkEdge (2 * b - 2, 2 * b - 1) (2 * b - 1, 2 * b - 2) ∈ z.1 ↔ 2 * h - 1 ≤ n) ∧
  (∀ e ∈ z.2, M b e.1 ∧ neighbors Sn (sh b e.1) = {sh b e.2}) ∧
  (∀ p v : Point, M b p → neighbors Sn (sh b p) = {sh b v} →
    neighbors (structureAt (2 * h + n - 1)) (sh b p) = ∅ → (p, v) ∈ z.2)

private lemma room_jet_in_S {k n : ℕ} (hk : 1 ≤ k) {e : Edge} (he : e ∈ roomJets (2^k) n) :
    let h : ℕ := 2^k
    let b : ℤ := h
    let Sn := structureAt (2 * h + n)
    mkEdge (sh b e.1) (sh b e.2) ∈ addedEdges Sn ∧ mkEdge (sh b e.1) (sh b e.2) ∈ freeCandidates Sn := by
  intro h b Sn
  have hh : 2 ≤ h := by
    have : 2^1 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    simpa using this
  unfold roomJets at he
  split_ifs at he with hc
  · obtain ⟨hc1, hc2, hc3⟩ := hc
    let t : ℕ := n / 2
    have hnt : n = 2 * t := by omega
    have ht1 : 0 < t := by omega
    have ht2 : t < h := by omega
    have hew := emit_west (dyadic_row k) t ht1 ht2
    have hL1 : sh b (roomL h n) = liftP h (2 * (t : ℤ), (t : ℤ)) := by
      ext <;> simp only [sh, roomL, liftP, b] <;> omega
    have hL2 : sh b (roomL h n + (1, -1)) = liftP h (2 * (t : ℤ) + 1, (t : ℤ) - 1) := by
      ext <;> simp only [sh, roomL, liftP, b, Prod.fst_add, Prod.snd_add] <;> omega
    have hnot_prev : mkEdge (sh b (roomL h n)) (sh b (roomL h n + (1, -1))) ∉ Sn := by
      intro hprev
      have hfi := front_in (t := h + t)
        (show (sh b (roomL h n)).1 + (sh b (roomL h n)).2 = 3 * ((h + t : ℕ) : ℤ) by
          simp only [sh, roomL, b]; omega)
        (by rw [show 2 * (h + t) = 2 * h + n by omega]; exact (nbr_mk hprev).1)
      simp only [sh, roomL, Prod.fst_add, Prod.snd_add] at hfi
      omega
    have hin_add : mkEdge (sh b (roomL h n)) (sh b (roomL h n + (1, -1))) ∈ addedEdges Sn := by
      have hin' : mkEdge (sh b (roomL h n)) (sh b (roomL h n + (1, -1))) ∈ structureAt (2 * h + n + 1) := by
        rw [hL1, hL2, hnt]; exact hew
      rw [stage_union (by omega), Finset.mem_union] at hin'
      exact hin'.resolve_left hnot_prev
    simp only [roomPair, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · rcases edgeCases (roomL h n) (roomL h n + (1, -1)) with hmk | hmk <;> rw [hmk]
      · exact ⟨hin_add, by rw [← added_eq_free]; exact hin_add⟩
      · rw [edge_swap]; exact ⟨hin_add, by rw [← added_eq_free]; exact hin_add⟩
    · have hin_sw : mkEdge (sh b (roomL h n).swap) (sh b (roomL h n + (1, -1)).swap) ∈ addedEdges Sn :=
        (mirror_added (mirror_at (2 * h + n)) _ _).mp hin_add
      rcases edgeCases (roomL h n).swap (roomL h n + (1, -1)).swap with hmk | hmk <;> rw [hmk]
      · exact ⟨hin_sw, by rw [← added_eq_free]; exact hin_sw⟩
      · rw [edge_swap]; exact ⟨hin_sw, by rw [← added_eq_free]; exact hin_sw⟩
  · exact (Finset.notMem_empty _ he).elim

private lemma room_opp_eq {k n : ℕ} (hk : 1 ≤ k) (hlt : n < 2 * 2^k)
    (h2h : ∀ p q, Offer (2 * 2^k) p q →
      p = (((2^k : ℕ) : ℤ), 2 * ((2^k : ℕ) : ℤ)) ∨ p = (2 * ((2^k : ℕ) : ℤ), ((2^k : ℕ) : ℤ)))
    (hinv : RoomInv k n) {p q : Point} (hds : DStep p q) (hmid : MidEdge (2^k : ℕ) p q)
    (hex : ∃ w, w ∈ neighbors (structureAt (2 * 2^k + n)) (sh (2^k : ℕ) p) ∨
      w ∈ neighbors (structureAt (2 * 2^k + n)) (sh (2^k : ℕ) q)) :
    let h : ℕ := 2^k
    let b : ℤ := h
    mkEdge (sh b (Across p q)) (sh b (Across q p)) ∈ structureAt (2 * h + n) ↔
      mkEdge (Across p q) (Across q p) ∈ (roomC h n).1 := by
  intro h b
  have hh : 2 ≤ h := by
    have : 2^1 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    simpa using this
  obtain ⟨_, hbr, hclas, hedges, hlast, _, _⟩ := hinv
  obtain ⟨w, hw⟩ := hex
  by_cases hmac : MidEdge b (Across p q) (Across q p)
  · exact hedges (Across p q) (Across q p) hmac
  · rcases oppDiag_boundary hh hds hmid hmac with
      ⟨ha1, hc1⟩ | ⟨m, hm, hrf | hrf⟩ | hlj | htc
    · have ha0 : 0 ≤ (Across p q).1 ∧ 0 ≤ (Across p q).2 := by
        unfold MidEdge M at hmid; unfold DStep at hds; simp only [Across] at ha1 hc1 ⊢; omega
      have hc0 : 0 ≤ (Across q p).1 ∧ 0 ≤ (Across q p).2 := by
        unfold MidEdge M at hmid; unfold DStep at hds; simp only [Across] at ha1 hc1 ⊢; omega
      have hnotS := no_back_diag_in_S k h2h n ha1 hc1 ha0 hc0
        (diag_reverse (by unfold DStep at hds; unfold Diag; omega))
      have hnotC : mkEdge (Across p q) (Across q p) ∉ (roomC h n).1 := by
        intro hmC
        simp only [Across] at ha1 hc1
        rcases hclas _ hmC with hbr' | hmid' | hlj'
        · rcases Finset.mem_union.mp hbr' with hbk | hrf'
          · obtain ⟨i, _, h1'⟩ := Finset.mem_biUnion.mp hbk
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1'
            rcases h1' with he | he <;>
              (rcases edge_eq he with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
               simp only [Across, Prod.mk.injEq] at e1 e2 <;>
               unfold DStep at hds <;> omega)
          · obtain ⟨i, _, h2'⟩ := Finset.mem_biUnion.mp hrf'
            simp only [roomPair, Finset.mem_insert, Finset.mem_singleton] at h2'
            rcases h2' with he | he <;>
              (rcases edge_eq he with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
               simp only [Across, roomL, Prod.swap, Prod.mk.injEq] at e1 e2 <;> omega)
        · rcases edgeCases (Across p q) (Across q p) with hmk | hmk
          · rw [hmk] at hmid'; exact hmac hmid'
          · rw [hmk] at hmid'; exact hmac (by unfold MidEdge at hmid' ⊢; tauto)
        · rcases edge_eq hlj' with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
            simp only [Across, Prod.mk.injEq] at e1 e2 <;> omega
      exact iff_of_false hnotS hnotC
    · have hpb : 2 * ((sh b p).1 + (sh b p).2) ≤ 3 * ((2 * h + n : ℕ) : ℤ) + 1 ∨
          2 * ((sh b q).1 + (sh b q).2) ≤ 3 * ((2 * h + n : ℕ) : ℤ) + 1 := by
        rcases hw with hw | hw
        · exact .inl (point_bound hw)
        · exact .inr (point_bound hw)
      have hmn : 2 * m + 1 ≤ n := by
        rcases edge_eq hrf with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
          (simp only [Across, roomL, Prod.mk.injEq] at e1 e2;
           unfold DStep at hds; simp only [sh, b] at hpb; omega)
      have hinS : mkEdge (sh b (Across p q)) (sh b (Across q p)) ∈ structureAt (2 * h + n) := by
        have hrm := (roof_diag_in_S hm hmn).1
        rcases edge_eq hrf with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2]; exact hrm
        · rw [edge_swap, e2, e1]; exact hrm
      have hinC : mkEdge (Across p q) (Across q p) ∈ (roomC h n).1 := by
        apply hbr
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨2 * m, Finset.mem_range.mpr (by omega), ?_⟩)
        rw [hrf]; simp [roomPair, h]
      exact iff_of_true hinS hinC
    · have hpb : 2 * ((sh b p).1 + (sh b p).2) ≤ 3 * ((2 * h + n : ℕ) : ℤ) + 1 ∨
          2 * ((sh b q).1 + (sh b q).2) ≤ 3 * ((2 * h + n : ℕ) : ℤ) + 1 := by
        rcases hw with hw | hw
        · exact .inl (point_bound hw)
        · exact .inr (point_bound hw)
      have hmn : 2 * m + 1 ≤ n := by
        rcases edge_eq hrf with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
          (simp only [Across, roomL, Prod.swap, Prod.mk.injEq] at e1 e2;
           unfold DStep at hds; simp only [sh, b] at hpb; omega)
      have hinS : mkEdge (sh b (Across p q)) (sh b (Across q p)) ∈ structureAt (2 * h + n) := by
        have hrm := (roof_diag_in_S hm hmn).2
        rcases edge_eq hrf with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2]; exact hrm
        · rw [edge_swap, e2, e1]; exact hrm
      have hinC : mkEdge (Across p q) (Across q p) ∈ (roomC h n).1 := by
        apply hbr
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨2 * m, Finset.mem_range.mpr (by omega), ?_⟩)
        rw [hrf]; simp [roomPair, h]
      exact iff_of_true hinS hinC
    · have hSiff := last_jet_in_S_iff hk (show n ≤ 2 * h by omega)
      rw [hlj]
      rcases edge_eq hlj with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]; exact hSiff.trans hlast.symm
      · rw [edge_swap, e2, e1]; exact hSiff.trans hlast.symm
    · have hnotS : mkEdge (sh b (Across p q)) (sh b (Across q p)) ∉ structureAt (2 * h + n) := by
        have htc' := no_top_corner_in_S hk hlt
        rcases edge_eq htc with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2]; exact htc'
        · rw [edge_swap, e2, e1]; exact htc'
      have hnotC : mkEdge (Across p q) (Across q p) ∉ (roomC h n).1 := by
        intro hmC
        rw [htc] at hmC
        rcases hclas _ hmC with hbr' | hmid' | hlj'
        · rcases Finset.mem_union.mp hbr' with hbk | hrf'
          · obtain ⟨i, _, h1'⟩ := Finset.mem_biUnion.mp hbk
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1'
            rcases h1' with he | he <;>
              (rcases edge_eq he with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
               simp only [Prod.mk.injEq] at e1 e2 <;> omega)
          · obtain ⟨i, hi, h2'⟩ := Finset.mem_biUnion.mp hrf'
            rw [Finset.mem_range] at hi
            simp only [roomPair, Finset.mem_insert, Finset.mem_singleton] at h2'
            rcases h2' with he | he <;>
              (rcases edge_eq he with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
               simp only [roomL, Prod.swap, Prod.mk.injEq] at e1 e2 <;> omega)
        · rcases edgeCases (2 * b - 1, 2 * b) (2 * b, 2 * b - 1) with hmk | hmk <;>
            (rw [hmk] at hmid'; simp only [MidEdge, M, b] at hmid'; omega)
        · rcases edge_eq hlj' with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
            simp only [Prod.mk.injEq] at e1 e2 <;> omega
      exact iff_of_false hnotS hnotC

private lemma room_F_to_free {k n : ℕ} (hk : 1 ≤ k) (hlt : n < 2 * 2^k)
    (h2h : ∀ p q, Offer (2 * 2^k) p q →
      p = (((2^k : ℕ) : ℤ), 2 * ((2^k : ℕ) : ℤ)) ∨ p = (2 * ((2^k : ℕ) : ℤ), ((2^k : ℕ) : ℤ)))
    (hinv : RoomInv k n) {e : Edge} (he : e ∈ roomF (2^k) n (roomC (2^k) n)) :
    mkEdge (sh (2^k : ℕ) e.1) (sh (2^k : ℕ) e.2) ∈ freeCandidates (structureAt (2 * 2^k + n)) := by
  let h : ℕ := 2^k
  let b : ℤ := h
  have hh : 2 ≤ h := by
    have : 2^1 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    simpa using this
  have ⟨_, _, _, hedges, _, hfront_out, _⟩ := hinv
  obtain ⟨hraw, hnotC, hokC⟩ := Finset.mem_filter.mp he
  rw [roomRaw, roomJets_image, Finset.mem_union] at hraw
  rcases hraw with hfromZ | hfromJ
  · obtain ⟨e0, he0, h1⟩ := Finset.mem_biUnion.mp hfromZ
    obtain ⟨d, hd, hde⟩ := Finset.mem_image.mp h1
    obtain ⟨hM1, hnbr1⟩ := hfront_out e0 he0
    have hact : Active (sh b e0.1) := M_active (by omega) hM1
    have hturn : Turn (sh b e0.2) (sh b e0.1) (sh b (e0.1 + d)) := by
      rw [sh_turn]
      exact ⟨d, List.mem_toFinset.mp hd, by ext <;> simp⟩
    have hmid : MidEdge b e0.1 (e0.1 + d) := .inl hM1
    have hprop : Proposes (structureAt (2 * h + n)) (sh b e0.1) (sh b (e0.1 + d)) :=
      ⟨hact, sh b e0.2, hnbr1, hturn⟩
    have hfree_e : mkEdge (sh b e0.1) (sh b (e0.1 + d)) ∈ freeCandidates (structureAt (2 * h + n)) := by
      rw [free_pair]
      refine ⟨(raw_pair _ _).mpr (.inl hprop), ?_, ?_⟩
      · rw [hedges _ _ hmid]; rwa [hde]
      · rintro ⟨hdS, hcS⟩
        have hdC : Diag e0.1 (e0.1 + d) := (sh_diag b _ _).mp hdS
        have hdsC : DStep e0.1 (e0.1 + d) := by
          rcases tip_time hact.1 (2 * h + n) hnbr1 with ⟨hds', _⟩ | ⟨has', _⟩
          · exfalso
            have has := diagonal_turn hds' hturn
            unfold AStep at has; unfold Diag at hdS; omega
          · have hds := axial_turn has' hturn
            unfold DStep at hds ⊢; simp only [sh] at hds; omega
        rw [sh_across, sh_across] at hcS
        have hcC := (room_opp_eq hk hlt h2h hinv hdsC hmid
          ⟨sh (2^k : ℕ) e0.2, .inl (by rw [hnbr1]; simp)⟩).mp hcS
        rw [← hde, roomOk_iff] at hokC
        exact hokC ⟨hdC, hcC⟩
    have hpair : mkEdge (sh b e.1) (sh b e.2) = mkEdge (sh b e0.1) (sh b (e0.1 + d)) := by
      rw [← hde]
      rcases edgeCases e0.1 (e0.1 + d) with hmk | hmk
      · rw [hmk]
      · rw [hmk]; exact edge_swap _ _
    rwa [hpair]
  · exact (room_jet_in_S hk hfromJ).2

private lemma room_S_eq_F {k n : ℕ} (hk : 1 ≤ k) (hlt : n < 2 * 2^k)
    (h2h : ∀ p q, Offer (2 * 2^k) p q →
      p = (((2^k : ℕ) : ℤ), 2 * ((2^k : ℕ) : ℤ)) ∨ p = (2 * ((2^k : ℕ) : ℤ), ((2^k : ℕ) : ℤ)))
    (hinv : RoomInv k n) :
    roomS (2^k) n (roomC (2^k) n) = roomF (2^k) n (roomC (2^k) n) := by
  let h : ℕ := 2^k
  let b : ℤ := h
  ext e
  unfold roomS
  rw [Finset.mem_filter]
  refine ⟨fun h => h.1, fun he => ⟨he, ?_⟩⟩
  have hge := roomRaw_good h n (roomC h n) e (Finset.mem_filter.mp he).1
  rw [hge, roomOk_iff]
  rintro ⟨hd, hc⟩
  have hf1 := room_F_to_free hk hlt h2h hinv he
  have hf2 := room_F_to_free hk hlt h2h hinv hc
  have hpair2 : mkEdge (sh b (mkEdge (Across e.1 e.2) (Across e.2 e.1)).1)
      (sh b (mkEdge (Across e.1 e.2) (Across e.2 e.1)).2) =
      mkEdge (Across (sh b e.1) (sh b e.2)) (Across (sh b e.2) (sh b e.1)) := by
    rcases edgeCases (Across e.1 e.2) (Across e.2 e.1) with hmk | hmk <;> rw [hmk]
    · rfl
    · exact edge_swap _ _
  rw [hpair2] at hf2
  have hin_add : mkEdge (sh b e.1) (sh b e.2) ∈ addedEdges (structureAt (2 * h + n)) := by
    rw [added_eq_free]; exact hf1
  exact ((added_pair _ _ _).mp hin_add).2 ⟨(sh_diag b _ _).mpr hd, hf2⟩

private lemma room_jet_side {k n : ℕ} (hk : 1 ≤ k) (hlt : n < 2 * 2^k) {x y : Point}
    (hMy : M (2^k : ℕ) y) (hxup : 2 * ((2^k : ℕ) : ℤ) ≤ 2 * x.2 - x.1)
    (hxgt : ((2^k : ℕ) : ℤ) < x.1 + x.2)
    (hox : Offer (2 * 2^k + n) (sh (2^k : ℕ) x) (sh (2^k : ℕ) y))
    (hfx : mkEdge (sh (2^k : ℕ) x) (sh (2^k : ℕ) y) ∈ freeCandidates (structureAt (2 * 2^k + n))) :
    2 ≤ n ∧ n < 2 * 2^k ∧ n % 2 = 0 ∧ x = roomL (2^k) n ∧ y = roomL (2^k) n + (1, -1) := by
  let h : ℕ := 2^k
  let b : ℤ := h
  have hh : 2 ≤ h := by
    have : 2^1 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    simpa using this
  obtain ⟨hxA, u, hu, htx, _, _⟩ := hox
  let x0 : Point := (x.1, x.2 - b)
  let y0 : Point := (y.1, y.2 - b)
  have hlx : liftP h x0 = sh b x := (sh_liftP h x).symm
  have hly : liftP h y0 = sh b y := (sh_liftP h y).symm
  have hslx : sl x0 ≤ 0 := by simp only [sl, x0, b]; omega
  have hsly : 0 < sl y0 := by unfold M at hMy; simp only [sl, y0, b]; omega
  have hwall : -1 ≤ sl x0 := by
    by_contra hlt2
    have hin_next : mkEdge (liftP h x0) (liftP h y0) ∈ structureAt (2 * h + (n + 1)) := by
      rw [hlx, hly, show 2 * h + (n + 1) = 2 * h + n + 1 by omega,
        stage_union (by omega), Finset.mem_union, added_eq_free]
      exact .inr hfx
    exact separated (dyadic_row k) (show n + 1 ≤ 2 * h by omega)
      (show sl x0 ≤ -2 by omega) hsly hin_next
  have hxy : x0.2 ≤ 2 * x0.1 := by
    unfold Active at hxA; simp only [sh, x0, b] at hxA ⊢; omega
  rcases is_wall hwall hslx hxy with ⟨t, hx0t⟩ | ⟨t, hx0t⟩
  · have ht0 : t ≠ 0 := by
      rintro rfl
      have : x = (0, b) := by ext <;> simp only [x0, Prod.mk.injEq] at hx0t <;> omega
      rw [this] at hxgt; simp only [b, h] at hxgt; omega
    have hn0 : 0 < n := by
      by_contra hn0'
      have hn_eq : n = 0 := by omega
      subst hn_eq
      have := point_bound (show u ∈ neighbors (structureAt (2 * h + 0)) (sh b x) by rw [hu]; simp)
      simp only [sh, b] at this; omega
    obtain ⟨u0, hu0⟩ := lift_surj h u
    have htip : Tip (2 * h + n) (liftP h (2 * (t : ℤ), (t : ℤ))) (liftP h u0) := by
      rw [← hx0t, hlx, hu0]; exact ⟨hxA, hu⟩
    obtain ⟨hnt, rfl⟩ := (lifted_front_tip (dyadic_row k) hn0 hlt).mp htip
    have ht_lt : t < h := by omega
    have htx0 : Turn (2 * (t : ℤ) - 1, (t : ℤ)) (2 * (t : ℤ), (t : ℤ)) y0 := by
      refine (turn_shift h (2 * (t : ℤ) - 1, (t : ℤ)) (2 * (t : ℤ), (t : ℤ)) y0).mp ?_
      rw [← hx0t, hlx, hly, hu0]
      exact htx
    obtain ⟨d, hd, hdy⟩ := htx0
    have hdir : ((2 * (t : ℤ) - (2 * (t : ℤ) - 1)), ((t : ℤ) - (t : ℤ))) = (1, 0) := by
      simp only [Prod.mk.injEq]; omega
    change d ∈ branchDirs ((2 * (t : ℤ) - (2 * (t : ℤ) - 1)), ((t : ℤ) - (t : ℤ))) at hd
    rw [hdir] at hd
    simp only [branchDirs, one_ne_zero, ite_false, ite_true, List.mem_cons,
      List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp only [sl] at hsly; rw [hdy] at hsly; dsimp at hsly; omega
    · refine ⟨by omega, hlt, by omega, ?_, ?_⟩
      · ext <;> simp only [roomL, x0, Prod.mk.injEq, b] at hx0t ⊢ <;> omega
      · ext <;> simp only [roomL, y0, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, b] at hdy ⊢ <;> omega
  · exfalso
    obtain ⟨u0, hu0⟩ := lift_surj h u
    have htip : Tip (2 * h + n) (liftP h (2 * (t : ℤ) + 1, (t : ℤ) + 1)) (liftP h u0) := by
      rw [← hx0t, hlx, hu0]; exact ⟨hxA, hu⟩
    obtain ⟨_, rfl⟩ := (lifted_apex_tip (dyadic_row k) hlt).mp htip
    have htx0 : Turn (2 * (t : ℤ), (t : ℤ)) (2 * (t : ℤ) + 1, (t : ℤ) + 1) y0 := by
      refine (turn_shift h (2 * (t : ℤ), (t : ℤ)) (2 * (t : ℤ) + 1, (t : ℤ) + 1) y0).mp ?_
      rw [← hx0t, hlx, hly, hu0]
      exact htx
    obtain ⟨d, hd, hdy⟩ := htx0
    have hdir : (((2 * (t : ℤ) + 1) - 2 * (t : ℤ)), (((t : ℤ) + 1) - (t : ℤ))) = (1, 1) := by
      simp only [Prod.mk.injEq]; omega
    change d ∈ branchDirs (((2 * (t : ℤ) + 1) - 2 * (t : ℤ)), (((t : ℤ) + 1) - (t : ℤ))) at hd
    rw [hdir] at hd
    simp only [branchDirs, one_ne_zero, ite_false, List.mem_cons,
      List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> (simp only [sl] at hsly; rw [hdy] at hsly; dsimp at hsly; omega)

private lemma room_free_to_F {k n : ℕ} (hk : 1 ≤ k) (hlt : n < 2 * 2^k)
    (h2h : ∀ p q, Offer (2 * 2^k) p q →
      p = (((2^k : ℕ) : ℤ), 2 * ((2^k : ℕ) : ℤ)) ∨ p = (2 * ((2^k : ℕ) : ℤ), ((2^k : ℕ) : ℤ)))
    (hinv : RoomInv k n) {p q : Point} (hmid : MidEdge (2^k : ℕ) p q)
    (hfe : mkEdge (sh (2^k : ℕ) p) (sh (2^k : ℕ) q) ∈ freeCandidates (structureAt (2 * 2^k + n))) :
    mkEdge p q ∈ roomF (2^k) n (roomC (2^k) n) := by
  let h : ℕ := 2^k
  let b : ℤ := h
  have hh : 2 ≤ h := by
    have : 2^1 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    simpa using this
  have ⟨_, _, _, hedges, _, _, hfront_in⟩ := hinv
  have hrawS := ((free_pair _ _ _).mp hfe).1
  have hside : ∀ a c : Point, MidEdge b a c →
      Proposes (structureAt (2 * h + n)) (sh b a) (sh b c) →
      mkEdge (sh b a) (sh b c) ∈ freeCandidates (structureAt (2 * h + n)) →
      mkEdge a c ∈ roomF h n (roomC h n) := by
    intro a c hmid' hprop hfac
    have hfac' := (free_pair _ _ _).mp hfac
    obtain ⟨haA, w, hw, hturn⟩ := hprop
    have hoff : Offer (2 * h + n) (sh b a) (sh b c) :=
      ⟨haA, w, hw, hturn, hfac'.2.1, hfac'.2.2⟩
    have hnotC : mkEdge a c ∉ (roomC h n).1 := by
      rw [← hedges a c hmid']; exact hfac'.2.1
    have hokC : roomOk (roomC h n).1 (mkEdge a c) := by
      rw [roomOk_iff]
      rintro ⟨hdC, hcC⟩
      have hdsC : DStep a c := by
        rcases tip_time haA.1 (2 * h + n) hw with ⟨hds', _⟩ | ⟨has', _⟩
        · exfalso; have has := diagonal_turn hds' hturn
          unfold AStep at has; unfold Diag at hdC; simp only [sh] at has; omega
        · have hds := axial_turn has' hturn
          unfold DStep at hds ⊢; simp only [sh] at hds; omega
      have hcS := (room_opp_eq hk hlt h2h hinv hdsC hmid' ⟨w, .inl (by rw [hw]; simp)⟩).mpr hcC
      exact hfac'.2.2 ⟨(sh_diag b _ _).mpr hdC, by rw [← sh_across, ← sh_across] at hcS; exact hcS⟩
    refine Finset.mem_filter.mpr ⟨?_, hnotC, hokC⟩
    rw [roomRaw, roomJets_image, Finset.mem_union]
    by_cases hMa : M b a
    · left
      obtain ⟨v, rfl⟩ := sh_surj b w
      have hfresh := fresh_of_offer (by omega) hoff
      have hmemZ := hfront_in a v hMa hw hfresh
      refine Finset.mem_biUnion.mpr ⟨(a, v), hmemZ, ?_⟩
      obtain ⟨d, hd, hdv⟩ := (sh_turn b v a c).mp hturn
      refine Finset.mem_image.mpr ⟨d, List.mem_toFinset.mpr hd, ?_⟩
      have hceq : c = a + d := by ext <;> simp [hdv]
      rw [← hceq]
    · right
      have hMc : M b c := hmid'.resolve_left hMa
      by_cases hlow : (sh b a).1 + (sh b a).2 ≤ 3 * b
      · exfalso
        have hne := no_new_low_active k h2h n (sh b a) haA hlow ⟨w, by rw [hw]; simp⟩
        obtain ⟨w', hw'⟩ := hne
        have hsub : neighbors (structureAt (2 * h)) (sh b a) ⊆ {w} := by
          rw [← hw]; intro x hx; exact nbr_le (by omega) hx
        have heq : w' = w := Finset.mem_singleton.mp (hsub hw')
        rw [heq] at hw'
        have hw2 : neighbors (structureAt (2 * h)) (sh b a) = {w} :=
          Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hw')
        have hoff2 : Offer (2 * h) (sh b a) (sh b c) :=
          ⟨haA, w, hw2, hturn, fun m => hfac'.2.1 (stage_mono (by omega) m),
            fun ⟨d', m⟩ => hfac'.2.2 ⟨d', stage_mono (by omega) m⟩⟩
        rcases h2h (sh b a) (sh b c) hoff2 with hsa | hsa
        · have hw_eq : w = (b, 2 * b - 1) := by
            have h1 : neighbors (structureAt (2 * h)) (b, 2 * b) = {(b, 2 * b - 1)} :=
              (extreme_left_nbrs k).1
            rw [← hsa, hw2, Finset.singleton_inj] at h1; exact h1
          subst hw_eq
          obtain ⟨d, hdb, hdv⟩ := hturn
          rw [hsa] at hdb hdv
          have hdir : (((b, 2 * b) : Point).1 - (b, 2 * b - 1).1,
              ((b, 2 * b) : Point).2 - (b, 2 * b - 1).2) = (0, 1) := by
            simp only [Prod.mk.injEq]; omega
          change d ∈ branchDirs (((b, 2 * b) : Point).1 - (b, 2 * b - 1).1,
              ((b, 2 * b) : Point).2 - (b, 2 * b - 1).2) at hdb
          rw [hdir] at hdb
          simp only [branchDirs, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hdb
          rcases hdb with rfl | rfl <;>
            (unfold M at hMc; simp only [sh, Prod.mk.injEq] at hsa hdv; omega)
        · have hw_eq : w = (2 * b - 1, b) := by
            have h1 : neighbors (structureAt (2 * h)) (2 * b, b) = {(2 * b - 1, b)} :=
              (extreme_right_nbrs k).1
            rw [← hsa, hw2, Finset.singleton_inj] at h1; exact h1
          subst hw_eq
          obtain ⟨d, hdb, hdv⟩ := hturn
          rw [hsa] at hdb hdv
          have hdir : (((2 * b, b) : Point).1 - (2 * b - 1, b).1,
              ((2 * b, b) : Point).2 - (2 * b - 1, b).2) = (1, 0) := by
            simp only [Prod.mk.injEq]; omega
          change d ∈ branchDirs (((2 * b, b) : Point).1 - (2 * b - 1, b).1,
              ((2 * b, b) : Point).2 - (2 * b - 1, b).2) at hdb
          rw [hdir] at hdb
          simp only [branchDirs, one_ne_zero, ite_false, ite_true, List.mem_cons,
            List.not_mem_nil, or_false] at hdb
          rcases hdb with rfl | rfl <;>
            (unfold M at hMc; simp only [sh, Prod.mk.injEq] at hsa hdv; omega)
      · have hagt : b < a.1 + a.2 := by simp only [sh, b] at hlow; omega
        by_cases haup : 2 * b ≤ 2 * a.2 - a.1
        · obtain ⟨c1, c2, c3, hae, hce⟩ := room_jet_side hk hlt hMc haup hagt hoff hfac
          rw [roomJets, if_pos ⟨c1, c2, c3⟩, hae, hce]
          simp [roomPair, h]
        · have hart : 2 * b ≤ 2 * a.1 - a.2 := by unfold M at hMa; omega
          have hMcsw : M ((2^k : ℕ) : ℤ) c.swap := by unfold M at hMc ⊢; simp only [Prod.swap, b, h] at hMc ⊢; omega
          have hsw_f : mkEdge (sh (2^k : ℕ) a.swap) (sh (2^k : ℕ) c.swap) ∈
              freeCandidates (structureAt (2 * 2^k + n)) :=
            (mirror_free (mirror_at (2 * 2^k + n)) (sh (2^k : ℕ) a) (sh (2^k : ℕ) c)).mp hfac
          have hsw_o : Offer (2 * 2^k + n) (sh (2^k : ℕ) a.swap) (sh (2^k : ℕ) c.swap) :=
            offer_mirror hoff
          obtain ⟨c1, c2, c3, hae, hce⟩ := room_jet_side hk hlt hMcsw
            (by simpa [Prod.swap, b, h] using hart)
            (by simp only [Prod.swap, b, h] at hagt ⊢; omega)
            hsw_o hsw_f
          rw [roomJets, if_pos ⟨c1, c2, c3⟩]
          have ha' : a = (roomL h n).swap := by rw [← Prod.swap_swap a, hae]
          have hc' : c = (roomL h n + (1, -1)).swap := by rw [← Prod.swap_swap c, hce]
          rw [ha', hc']
          simp [roomPair, h]
  rcases (raw_pair _ _).mp hrawS with hp | hp
  · exact hside p q hmid hp hfe
  · rw [edge_swap]; exact hside q p (by unfold MidEdge at hmid ⊢; tauto) hp (by rwa [edge_swap])

private lemma room_sync_step {k n : ℕ} (hk : 1 ≤ k) (hle : n + 1 ≤ 2 * 2^k)
    (h2h : ∀ p q, Offer (2 * 2^k) p q →
      p = (((2^k : ℕ) : ℤ), 2 * ((2^k : ℕ) : ℤ)) ∨ p = (2 * ((2^k : ℕ) : ℤ), ((2^k : ℕ) : ℤ)))
    (hinv : RoomInv k n) : RoomInv k (n + 1) := by
  let h : ℕ := 2^k
  let b : ℤ := h
  have hh : 2 ≤ h := by
    have : 2^1 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    simpa using this
  have hlt : n < 2 * h := by omega
  have ⟨hgood, hbr, hclas, hedges, hlast, hfront_out, _⟩ := hinv
  let z := roomC h n
  let Sn := structureAt (2 * h + n)
  have hS_eq_F : roomS h n z = roomF h n z := room_S_eq_F hk hlt h2h hinv
  have hstep_eq : roomC h (n + 1) = roomStep h n z := rfl
  have hSn1 : structureAt (2 * h + (n + 1)) = Sn ∪ addedEdges Sn := by
    rw [show 2 * h + (n + 1) = 2 * h + n + 1 by omega, stage_union (by omega)]
  have hF_mid_iff : ∀ p q : Point, MidEdge b p q →
      (mkEdge (sh b p) (sh b q) ∈ addedEdges Sn ↔ mkEdge p q ∈ roomS h n z) := by
    intro p q hmid
    rw [added_eq_free, hS_eq_F]
    constructor
    · exact room_free_to_F hk hlt h2h hinv hmid
    · intro hF
      have h1 := room_F_to_free hk hlt h2h hinv hF
      rcases edgeCases p q with hmk | hmk <;> rw [hmk] at h1
      · exact h1
      · rwa [edge_swap] at h1
  have hlast_new : mkEdge (2 * b - 2, 2 * b - 1) (2 * b - 1, 2 * b - 2) ∈ roomS h n z ↔
      n = 2 * h - 2 := by
    rw [hS_eq_F]
    constructor
    · intro hF
      have hfr := room_F_to_free hk hlt h2h hinv hF
      have hpair : mkEdge (sh b (mkEdge (2 * b - 2, 2 * b - 1) (2 * b - 1, 2 * b - 2)).1)
          (sh b (mkEdge (2 * b - 2, 2 * b - 1) (2 * b - 1, 2 * b - 2)).2) =
          mkEdge (sh b (2 * b - 2, 2 * b - 1)) (sh b (2 * b - 1, 2 * b - 2)) := by
        rcases edgeCases (2 * b - 2, 2 * b - 1) (2 * b - 1, 2 * b - 2) with hmk | hmk
        · rw [hmk]
        · rw [hmk]; exact edge_swap _ _
      rw [hpair] at hfr
      have hnot_n := ((free_pair _ _ _).mp hfr).2.1
      have hin_n1 : mkEdge (sh b (2 * b - 2, 2 * b - 1)) (sh b (2 * b - 1, 2 * b - 2)) ∈
          structureAt (2 * h + (n + 1)) := by
        rw [hSn1, Finset.mem_union, added_eq_free]; exact .inr hfr
      have h1 := (last_jet_in_S_iff hk (show n ≤ 2 * h by omega)).not.mp hnot_n
      have h2 := (last_jet_in_S_iff hk hle).mp hin_n1
      omega
    · intro hneq
      subst hneq
      refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
      · rw [roomRaw, roomJets_image, Finset.mem_union]
        right
        rw [roomJets, if_pos ⟨by omega, by omega, by omega⟩]
        have hL1 : roomL h (2 * h - 2) = (2 * b - 2, 2 * b - 1) := by
          ext <;> simp only [roomL, b] <;> omega
        have hL2 : roomL h (2 * h - 2) + (1, -1) = (2 * b - 1, 2 * b - 2) := by
          ext <;> simp only [roomL, Prod.fst_add, Prod.snd_add, b] <;> omega
        rw [hL2, hL1]; simp [roomPair]
      · rw [hlast]; omega
      · rw [roomOk_iff]
        rintro ⟨_, hcC⟩
        have hmid_opp : MidEdge b (Across (2 * b - 2, 2 * b - 1) (2 * b - 1, 2 * b - 2))
            (Across (2 * b - 1, 2 * b - 2) (2 * b - 2, 2 * b - 1)) := by
          left; unfold M; simp only [Across, b]; omega
        have hcS := (hedges _ _ hmid_opp).mpr hcC
        have hpb := point_bound (nbr_mk hcS).2
        simp only [Across, sh, b] at hpb
        omega
  have hS_good : Good (roomS h n z) := fun e he =>
    roomRaw_good h n z e (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
  have hS_clas : ∀ e ∈ roomS h n z,
      MidEdge b e.1 e.2 ∨ e = mkEdge (2 * b - 2, 2 * b - 1) (2 * b - 1, 2 * b - 2) := by
    intro e he
    rw [hS_eq_F] at he
    have hraw := (Finset.mem_filter.mp he).1
    rw [roomRaw, roomJets_image, Finset.mem_union] at hraw
    rcases hraw with hZ | hJ
    · obtain ⟨e0, he0, h1⟩ := Finset.mem_biUnion.mp hZ
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp h1
      left
      have hM1 := (hfront_out e0 he0).1
      rcases edgeCases e0.1 (e0.1 + d) with hmk | hmk <;> rw [hmk]
      · exact .inl hM1
      · exact .inr hM1
    · unfold roomJets at hJ
      split_ifs at hJ with hc
      · simp only [roomPair, Finset.mem_insert, Finset.mem_singleton] at hJ
        by_cases hlast_n : n = 2 * h - 2
        · right
          subst hlast_n
          have hL1 : roomL h (2 * h - 2) = (2 * b - 2, 2 * b - 1) := by
            ext <;> simp only [roomL, b] <;> omega
          have hL2 : roomL h (2 * h - 2) + (1, -1) = (2 * b - 1, 2 * b - 2) := by
            ext <;> simp only [roomL, Prod.fst_add, Prod.snd_add, b] <;> omega
          rcases hJ with rfl | rfl
          · rw [hL2, hL1]
          · rw [hL2, hL1, edge_swap]; rfl
        · left
          have hM2 : M b (roomL h n + (1, -1)) := by
            unfold M roomL; dsimp [b]; omega
          rcases hJ with rfl | rfl
          · rcases edgeCases (roomL h n) (roomL h n + (1, -1)) with hmk | hmk <;> rw [hmk]
            · exact .inr hM2
            · exact .inl hM2
          · have hM2sw : M b (roomL h n + (1, -1)).swap := by
              unfold M at hM2 ⊢; simp only [Prod.swap]; omega
            rcases edgeCases (roomL h n).swap (roomL h n + (1, -1)).swap with hmk | hmk <;> rw [hmk]
            · exact .inr hM2sw
            · exact .inl hM2sw
      · exact (Finset.notMem_empty _ hJ).elim
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · exact hgood e h1
    · exact hS_good e h2
  · exact hbr.trans Finset.subset_union_left
  · intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · exact hclas e h1
    · rcases hS_clas e h2 with hm | hl
      · exact .inr (.inl hm)
      · exact .inr (.inr hl)
  · intro p q hmid
    rw [hSn1, Finset.mem_union, hstep_eq, roomStep, Finset.mem_union,
      hedges p q hmid, hF_mid_iff p q hmid]
  · change mkEdge (2 * b - 2, 2 * b - 1) (2 * b - 1, 2 * b - 2) ∈ z.1 ∪ roomS h n z ↔ _
    rw [Finset.mem_union, hlast, hlast_new]
    omega
  · intro e he
    change e ∈ ((roomV (roomS h n z) \ roomV z.1).filter
      (fun p => (neighbors (roomS h n z) p).card = 1)).biUnion
        (fun p => (neighbors (roomS h n z) p).image fun u => (p, u)) at he
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp he
    obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hpdiff, hcard⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hpnotVz⟩ := Finset.mem_sdiff.mp hpdiff
    have hMp : M b p := by
      by_contra hnotM
      have he_mem : mkEdge p u ∈ roomS h n z := (mem_iff hS_good).mpr huS
      have hFe : mkEdge p u ∈ roomF h n z := by rwa [← hS_eq_F]
      have hok := (Finset.mem_filter.mp hFe).2.2
      rcases hS_clas _ he_mem with hmid | hlj
      · have hMu : M b u := by
          rcases edgeCases p u with hmk | hmk <;> rw [hmk] at hmid
          · exact hmid.resolve_left hnotM
          · exact hmid.resolve_right hnotM
        have hstep_b : -1 ≤ p.1 - u.1 ∧ p.1 - u.1 ≤ 1 ∧ -1 ≤ p.2 - u.2 ∧ p.2 - u.2 ≤ 1 := by
          have hfr := room_F_to_free hk hlt h2h hinv hFe
          have hin_n1 : mkEdge (sh b p) (sh b u) ∈ structureAt (2 * h + n + 1) := by
            rw [stage_union (by omega), Finset.mem_union, added_eq_free]
            right
            rcases edgeCases p u with hmk | hmk <;> rw [hmk] at hfr
            · exact hfr
            · rwa [edge_swap] at hfr
          have hub := unit_bound hin_n1
          simp only [sh] at hub; omega
        rcases step_exit_M (by omega) hMu hnotM hstep_b with hVbr | ⟨hd, hrf⟩
        · apply hpnotVz
          obtain ⟨e', he', hpe'⟩ := Finset.mem_biUnion.mp hVbr
          exact Finset.mem_biUnion.mpr ⟨e', hbr he', hpe'⟩
        · rw [roomOk_iff] at hok
          exact hok ⟨⟨Ne.symm hd.1, Ne.symm hd.2⟩, by rw [edge_swap]; exact hbr (Finset.mem_union_right _ hrf)⟩
      · apply hpnotVz
        rcases edge_eq hlj with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · have hL1 : (2 * b - 2, 2 * b - 1) = roomL h (2 * h - 2) := by
            ext <;> simp only [roomL, b] <;> omega
          rw [hL1]
          obtain ⟨e', he', hpe'⟩ := Finset.mem_biUnion.mp (mem_roomV_roof_L h (2 * h - 2) (by omega) (by omega))
          exact Finset.mem_biUnion.mpr ⟨e', hbr (Finset.mem_union_right _ he'), hpe'⟩
        · have hL2 : (2 * b - 1, 2 * b - 2) = (roomL h (2 * h - 2)).swap := by
            ext <;> simp only [roomL, Prod.swap, b] <;> omega
          rw [hL2]
          obtain ⟨e', he', hpe'⟩ := Finset.mem_biUnion.mp (mem_roomV_roof_L_swap h (2 * h - 2) (by omega) (by omega))
          exact Finset.mem_biUnion.mpr ⟨e', hbr (Finset.mem_union_right _ he'), hpe'⟩
    refine ⟨hMp, ?_⟩
    obtain ⟨u0, hu0⟩ := Finset.card_eq_one.mp hcard
    have hu_eq : u = u0 := Finset.mem_singleton.mp (hu0 ▸ huS)
    rw [← hu_eq] at hu0
    ext w
    obtain ⟨w0, rfl⟩ := sh_surj b w
    rw [Finset.mem_singleton, (sh_inj b).eq_iff, ← mem_iff (good_at _), hSn1, Finset.mem_union]
    constructor
    · rintro (hold | hnew)
      · exfalso
        apply hpnotVz
        rw [mem_roomV_iff hgood]
        exact ⟨w0, (mem_iff hgood).mp ((hedges p w0 (.inl hMp)).mp hold)⟩
      · have hwS : w0 ∈ neighbors (roomS h n z) p :=
          (mem_iff hS_good).mp ((hF_mid_iff p w0 (.inl hMp)).mp hnew)
        rw [hu0, Finset.mem_singleton] at hwS
        exact hwS
    · rintro rfl
      right
      exact (hF_mid_iff p w0 (.inl hMp)).mpr ((mem_iff hS_good).mpr huS)
  · intro p v hMp hnbr hprev
    rw [show 2 * 2^k + (n + 1) - 1 = 2 * h + n by omega] at hprev
    change (p, v) ∈ ((roomV (roomS h n z) \ roomV z.1).filter
      (fun x => (neighbors (roomS h n z) x).card = 1)).biUnion
        (fun x => (neighbors (roomS h n z) x).image fun u => (x, u))
    have hnb_S : neighbors (roomS h n z) p = {v} := by
      ext w
      rw [Finset.mem_singleton, ← mem_iff hS_good, ← hF_mid_iff p w (.inl hMp)]
      constructor
      · intro hnew
        have hin : sh b w ∈ neighbors (structureAt (2 * h + (n + 1))) (sh b p) := by
          rw [← mem_iff (good_at _), hSn1, Finset.mem_union]
          exact .inr hnew
        rw [hnbr, Finset.mem_singleton] at hin
        exact sh_inj b hin
      · rintro rfl
        have hin : mkEdge (sh b p) (sh b w) ∈ structureAt (2 * h + (n + 1)) :=
          (mem_iff (good_at _)).mpr (by
            show sh (2^k : ℕ) w ∈ neighbors (structureAt (2 * 2^k + (n + 1))) (sh (2^k : ℕ) p)
            rw [hnbr]; simp)
        rw [hSn1, Finset.mem_union] at hin
        refine hin.resolve_left fun hold => ?_
        have h1 : sh b w ∈ neighbors Sn (sh b p) := (mem_iff (good_at _)).mp hold
        rw [hprev] at h1
        exact (Finset.notMem_empty _ h1).elim
    have hp_not_Vz : p ∉ roomV z.1 := by
      rw [mem_roomV_iff hgood]
      rintro ⟨w, hw⟩
      have hin : sh b w ∈ neighbors Sn (sh b p) :=
        (mem_iff (good_at _)).mp ((hedges p w (.inl hMp)).mpr ((mem_iff hgood).mpr hw))
      rw [hprev] at hin
      exact (Finset.notMem_empty _ hin).elim
    have hp_Vs : p ∈ roomV (roomS h n z) := by
      rw [mem_roomV_iff hS_good, hnb_S]; exact ⟨v, by simp⟩
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hp_Vs, hp_not_Vz⟩, by rw [hnb_S]; simp⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨v, by rw [hnb_S]; simp, rfl⟩

lemma room_sync (k : ℕ) (hk : 1 ≤ k)
    (h2h : ∀ p q, Offer (2 * 2^k) p q →
      p = (((2^k : ℕ) : ℤ), 2 * ((2^k : ℕ) : ℤ)) ∨ p = (2 * ((2^k : ℕ) : ℤ), ((2^k : ℕ) : ℤ))) :
    ∀ n : ℕ, n ≤ 2 * 2^k → RoomInv k n := by
  let h : ℕ := 2^k
  let b : ℤ := h
  have hh : 2 ≤ h := by
    have : 2^1 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    simpa using this
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨?_, Finset.Subset.rfl, fun e he => .inl he, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with h1 | h2
      · exact back_good h e h1
      · exact roof_good h e h2
    · intro p q hmid
      constructor
      · intro hm
        exfalso
        rcases hmid with hp | hq
        · have := point_bound (nbr_mk hm).1
          unfold M at hp; simp only [sh] at this; omega
        · have := point_bound (nbr_mk hm).2
          unfold M at hq; simp only [sh] at this; omega
      · intro hm
        exfalso
        rcases Finset.mem_union.mp hm with h1 | h2
        · exact roomBack_not_M h h1 hmid
        · exact roomRoof_not_M h h2 hmid
    · constructor
      · intro hm
        exfalso
        rcases Finset.mem_union.mp hm with h1 | h2
        · obtain ⟨i, hi, h1'⟩ := Finset.mem_biUnion.mp h1
          rw [Finset.mem_range] at hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1'
          rcases h1' with he | he <;>
            (rcases edge_eq he with ⟨ha, hc⟩ | ⟨ha, hc⟩ <;>
             simp only [Prod.mk.injEq] at ha hc <;> omega)
        · obtain ⟨i, hi, h2'⟩ := Finset.mem_biUnion.mp h2
          rw [Finset.mem_range] at hi
          simp only [roomPair, Finset.mem_insert, Finset.mem_singleton] at h2'
          rcases h2' with he | he <;>
            (rcases edge_eq he with ⟨ha, hc⟩ | ⟨ha, hc⟩ <;>
             simp only [roomL, Prod.swap, Prod.mk.injEq] at ha hc <;> omega)
      · omega
    · intro e he; exact (Finset.notMem_empty _ he).elim
    · intro p v hp hnbr _
      exfalso
      have := point_bound (show sh (2^k : ℕ) v ∈ neighbors (structureAt (2 * h + 0)) (sh (2^k : ℕ) p) by rw [hnbr]; simp)
      unfold M at hp; simp only [sh] at this; omega
  | succ n ih =>
    intro hle
    exact room_sync_step hk hle h2h (ih (by omega))

end NarrowCopy

private lemma k0_middle_vacuous :
    ∀ p q : Point,
      (narrowActive p = true ∧ ∃ u,
        neighbors ((OMA.S_oeis_a194697.step narrowActive)^[4 * 2^0 - 1] narrowSeed) p = {u} ∧
        (q.1 - p.1, q.2 - p.2) ∈ branchDirs (p.1 - u.1, p.2 - u.2) ∧
        mkEdge p q ∉ (OMA.S_oeis_a194697.step narrowActive)^[4 * 2^0 - 1] narrowSeed ∧
        ¬ (isDiag (mkEdge p q) = true ∧
          oppDiag (mkEdge p q) ∈ (OMA.S_oeis_a194697.step narrowActive)^[4 * 2^0 - 1] narrowSeed)) →
      3 * ((2^0 : ℕ) : ℤ) < p.1 + p.2 →
      2 * p.2 - p.1 < 3 * ((2^0 : ℕ) : ℤ) →
      2 * p.1 - p.2 < 3 * ((2^0 : ℕ) : ℤ) → False := by
  intro p q ⟨_, u, hu, _, _, _⟩ h1 h2 h3
  have hp : p = (2, 2) := by
    ext <;> omega
  subst hp
  have hcard : (neighbors ((OMA.S_oeis_a194697.step narrowActive)^[4 * 2^0 - 1] narrowSeed) (2, 2)).card = 0 := by
    decide
  rw [hu] at hcard
  simp at hcard

theorem OMA.solution : OMA.R_oeis_a194697_R1_H1_R1.H2 := by
  intro k
  dsimp only
  by_cases hk0 : k = 0
  · subst hk0
    intro _ p q hf h1 h2 h3
    exact (k0_middle_vacuous p q hf h1 h2 h3).elim
  · have hk : 1 ≤ k := by omega
    let h : ℕ := 2^k
    let b : ℤ := h
    have hh1 : 1 ≤ 2 * h := by have := Nat.one_le_pow k 2 (by decide); omega
    have hh2 : 1 ≤ 4 * h := by omega
    intro h2h_raw p q hf_raw h1 h2 h3
    have h2h : ∀ x y, NarrowCopy.Offer (2 * 2^k) x y →
        x = (((2^k : ℕ) : ℤ), 2 * ((2^k : ℕ) : ℤ)) ∨
        x = (2 * ((2^k : ℕ) : ℤ), ((2^k : ℕ) : ℤ)) := by
      intro x y ho
      exact h2h_raw x y ((NarrowCopy.offer_iff_f hh1 x y).mp ho)
    have hf : NarrowCopy.Offer (4 * h) p q := (NarrowCopy.offer_iff_f hh2 p q).mpr hf_raw
    have hfresh := NarrowCopy.fresh_of_offer hh2 hf
    obtain ⟨_, u, hu, _, _, _⟩ := hf
    let p0 : Point := (p.1 - b, p.2 - b)
    let u0 : Point := (u.1 - b, u.2 - b)
    have hp0 : NarrowCopy.sh b p0 = p := by ext <;> simp only [NarrowCopy.sh, p0] <;> omega
    have hu0 : NarrowCopy.sh b u0 = u := by ext <;> simp only [NarrowCopy.sh, u0] <;> omega
    have hMp0 : NarrowCopy.M b p0 := by
      unfold NarrowCopy.M; simp only [p0, b, h]; omega
    have hinv := NarrowCopy.room_sync k hk h2h (2 * h) le_rfl
    have hmem := hinv.2.2.2.2.2.2 p0 u0 hMp0
      (by rw [hp0, hu0, show 2 * h + 2 * h = 4 * h by omega]; exact hu)
      (by rw [hp0, show 2 * h + 2 * h - 1 = 4 * h - 1 by omega]; exact hfresh)
    exact ⟨u0, hmem⟩
