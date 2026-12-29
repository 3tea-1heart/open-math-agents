import OMAReductions.R_positional_nash_reachability_games_R2_H1_R1

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Developed with Codex for the binary reduction proposed by @bigdegenenergy.
-- Original statement by @nlhoahiep, reduction R2 by @PythonProgrammer77.

/-!
Each vertex is replaced by a line of m positions, one for each candidate
successor. We may leave the line for a legal successor at its index.
The extra move at the last index gives a total binary game.

For the intersection hypothesis, a nonempty viable set in the binary
game contains entries forming a nonempty viable set in the old game.
For the closed-region hypothesis we go the other way, lifting initial
parts of lines far enough to take an old move within a viable set.

A positional profile selects a definite finite scan and exit at each
entry. Projecting those exits preserves hits. For an avoidance certificate
we keep the entries alone. All moves of a deviator in the old game can
be taken after a finite scan controlled entirely by the same player.
-/

namespace BinaryReach
open OMA.S_positional_nash_reachability_games Function

variable {m k : ℕ}

abbrev Node (m : ℕ) := Fin (m * m)

def node (v j : Fin m) : Node m := finProdFinEquiv (v,j)
def src (z : Node m) : Fin m := (finProdFinEquiv.symm z : Fin m × Fin m).1
def idx (z : Node m) : Fin m := (finProdFinEquiv.symm z : Fin m × Fin m).2
def entry (v : Fin m) : Node m := node v ⟨0, Nat.zero_lt_of_lt v.isLt⟩

@[simp] theorem src_node (v j : Fin m) : src (node v j) = v := by simp [src,node]
@[simp] theorem idx_node (v j : Fin m) : idx (node v j) = j := by simp [idx,node]
@[simp] theorem src_entry (v : Fin m) : src (entry v) = v := by simp [entry]
@[simp] theorem idx_entry (v : Fin m) : (idx (entry v)).val = 0 := by simp [entry]
@[simp] theorem rebuild (z : Node m) : node (src z) (idx z) = z := by
  exact (finProdFinEquiv (m := m) (n := m)).apply_symm_apply z

variable (G : Game m k)

/-- Scan the possible successors. At the last position the default move
is a legal exit. Every actual successor can be taken at its own index. -/
noncomputable def next (z : Node m) : Node m :=
  if h : (idx z).val + 1 < m then node (src z) ⟨_,h⟩
  else entry (G.hasSucc (src z)).choose

def edge (z t : Node m) : Prop :=
  t = next G z ∨ G.E (src z) (idx z) ∧ t = entry (idx z)

def binary : Game (m*m) k where
  E := edge G
  hasSucc z := ⟨next G z,.inl rfl⟩
  owner z := G.owner (src z)
  target i := {z | src z ∈ G.target i}
  start := entry G.start

theorem advance (z : Node m) (h : (idx z).val + 1 < m) :
    edge G z (node (src z) ⟨_,h⟩) :=
  .inl (by rw [next,dif_pos h])

theorem exit (v w : Fin m) (h : G.E v w) : edge G (node v w) (entry w) :=
  .inr (by simp [h])

theorem split_edge {z t : Node m} (h : edge G z t) :
    (src t = src z ∧ (idx z).val < (idx t).val) ∨
    (∃ w, G.E (src z) w ∧ t = entry w) := by
  rcases h with rfl|⟨e,eq⟩
  · unfold next
    split
    · exact .inl (by simp)
    exact .inr ⟨_,(G.hasSucc _).choose_spec,rfl⟩
  exact .inr ⟨_,e,eq⟩

theorem all_nodes (S : Set (Node m)) (v : Fin m) (base : entry v ∈ S)
    (step : ∀ z ∈ S, src z = v → ∀ t, edge G z t → t ∈ S) (j : Fin m) :
    node v j ∈ S := by
  obtain ⟨j,hj⟩ := j
  induction j with
  | zero => exact base
  | succ j ih =>
    have h : j < m := Nat.lt_of_succ_lt hj
    have more : (idx (node v ⟨j,h⟩)).val + 1 < m := by simpa using hj
    have e := advance G _ more
    simp only [src_node,idx_node] at e
    exact step _ (ih h) (src_node ..) _ e

theorem all_exits (S : Set (Node m)) (v : Fin m) (base : entry v ∈ S)
    (step : ∀ z ∈ S, src z = v → ∀ t, edge G z t → t ∈ S)
    (w : Fin m) (vw : G.E v w) : entry w ∈ S :=
  step _ (all_nodes G S v base step w) (src_node ..) _ (exit G _ _ vw)


def block (U : Set (Fin m)) : Set (Node m) := {z | src z ∈ U}
def bases (S : Set (Node m)) : Set (Fin m) := {v | entry v ∈ S}

theorem block_closed (U : Set (Fin m))
    (closed : ∀ v ∈ U, ∀ w, G.E v w → w ∈ U) :
    ∀ z ∈ block U, ∀ t, edge G z t → t ∈ block U := by
  intro z hz t e
  change src t ∈ U
  rcases split_edge G e with ⟨eq,_⟩|⟨w,vw,rfl⟩
  · rw [eq]
    exact hz
  rw [src_entry]
  exact closed _ hz _ vw

theorem block_min (U : Set (Fin m))
    (least : ∀ T : Set (Fin m), G.start ∈ T →
      (∀ v ∈ T, ∀ w, G.E v w → w ∈ T) → U ⊆ T)
    (S : Set (Node m)) (base : entry G.start ∈ S)
    (closed : ∀ z ∈ S, ∀ t, edge G z t → t ∈ S) : block U ⊆ S := by
  have sub := least (bases S) base
    (fun v hv => all_exits G S v hv (fun z hz _ => closed z hz))
  intro z hz
  have h := all_nodes G S (src z) (sub hz) (fun t ht _ => closed t ht) (idx z)
  rwa [rebuild] at h

theorem base_viable (U : Set (Fin m)) (S : Set (Node m)) (sub : S ⊆ block U)
    (ne : S.Nonempty) (vi : ∀ z ∈ S, ∃ t ∈ S, edge G z t) :
    bases S ⊆ U ∧ (bases S).Nonempty ∧ ∀ v ∈ bases S, ∃ w ∈ bases S, G.E v w := by
  have aux : ∀ z ∈ S, ∃ w ∈ bases S, G.E (src z) w := by
    intro z hz
    let A := {t ∈ S | src t = src z}
    obtain ⟨t,⟨ht,eq⟩,top⟩ := Set.exists_max_image A (fun v => (idx v).val)
      (Set.toFinite _) ⟨z,hz,rfl⟩
    obtain ⟨u,hu,e⟩ := vi _ ht
    rcases split_edge G e with ⟨same,lt⟩|⟨w,tw,rfl⟩
    · exact (not_lt.mpr (top u ⟨hu,same.trans eq⟩) lt).elim
    exact ⟨w,hu,eq ▸ tw⟩
  refine ⟨?_,?_,?_⟩
  · intro v hv
    have h : src (entry v) ∈ U := sub hv
    rwa [src_entry] at h
  · obtain ⟨z,hz⟩ := ne
    obtain ⟨w,hw,_⟩ := aux _ hz
    exact ⟨_,hw⟩
  · intro v hv
    simpa using aux (entry v) hv

def prefixes (A : Set (Fin m)) : Set (Node m) :=
  {z | src z ∈ A ∧ ∃ w ∈ A, G.E (src z) w ∧ (idx z).val ≤ w.val}

theorem prefix_start {A : Set (Fin m)} (vi : ∀ v ∈ A, ∃ w ∈ A, G.E v w)
    {v : Fin m} (hv : v ∈ A) : entry v ∈ prefixes G A := by
  obtain ⟨w,hw,e⟩ := vi v hv
  exact ⟨by simpa using hv,w,hw,by simpa using e,by simp⟩

theorem prefix_viable {A : Set (Fin m)} (vi : ∀ v ∈ A, ∃ w ∈ A, G.E v w) :
    ∀ z ∈ prefixes G A, ∃ t ∈ prefixes G A, edge G z t := by
  rintro z ⟨hz,w,hw,e,le⟩
  rcases eq_or_lt_of_le le with eq|lt
  · have same : idx z = w := Fin.ext eq
    exact ⟨_,prefix_start G vi hw,.inr (by rw [same]; exact ⟨e,rfl⟩)⟩
  have h : (idx z).val + 1 < m := lt_of_le_of_lt lt w.isLt
  refine ⟨_,⟨?_,w,hw,?_,?_⟩,advance G z h⟩
  · rwa [src_node]
  · rwa [src_node]
  · rwa [idx_node]


theorem block_avoid (U : Set (Fin m))
    (old : ∀ T : Set _, T ⊆ U → (∀ v ∈ T, ∀ w, G.E v w → w ∈ T) →
      ∀ h ∈ T, ∃ A : Set _, A ⊆ T ∧ A.Nonempty ∧ h ∉ A ∧ ∀ v ∈ A, ∃ w ∈ A, G.E v w)
    (S : Set (Node m)) (sub : S ⊆ block U) (closed : ∀ z ∈ S, ∀ t, edge G z t → t ∈ S)
    (z : Node m) (hz : z ∈ S) :
    ∃ A : Set _, A ⊆ S ∧ A.Nonempty ∧ z ∉ A ∧ ∀ v ∈ A, ∃ w ∈ A, edge G v w := by
  have vi : ∀ t ∈ S, ∃ u ∈ S, edge G t u :=
    fun t ht => ⟨_,closed t ht (next G t) (.inl rfl),.inl rfl⟩
  obtain ⟨bs,⟨u,hu⟩,_⟩ := base_viable G U S sub ⟨z,hz⟩ vi
  obtain ⟨h,hh⟩ : ∃ h ∈ bases S, src z ∈ bases S → h = src z := by
    by_cases yes : src z ∈ bases S
    · exact ⟨_,yes,fun _ => rfl⟩
    exact ⟨u,hu,fun hz' => (yes hz').elim⟩
  obtain ⟨A,asub,⟨v,hv⟩,avoid,avi⟩ :=
    old (bases S) bs (fun v hv => all_exits G S v hv (fun t ht _ => closed t ht)) h hh.1
  refine ⟨prefixes G A,?_,⟨_,prefix_start G avi hv⟩,?_,prefix_viable G avi⟩
  · intro t ht
    have e := all_nodes G S (src t) (asub ht.1) (fun w hw _ => closed w hw) (idx t)
    rwa [rebuild] at e
  intro bad
  exact avoid ((hh.2 (asub bad.1)).symm ▸ bad.1)

theorem block_intersect (U : Set (Fin m))
    (old : ¬ ∃ A B : Set _, A ⊆ U ∧ B ⊆ U ∧ A.Nonempty ∧ B.Nonempty ∧
      Disjoint A B ∧ (∀ v ∈ A, ∃ w ∈ A, G.E v w) ∧ (∀ v ∈ B, ∃ w ∈ B, G.E v w)) :
    ¬ ∃ A B : Set _, A ⊆ block U ∧ B ⊆ block U ∧ A.Nonempty ∧ B.Nonempty ∧
      Disjoint A B ∧ (∀ v ∈ A, ∃ w ∈ A, edge G v w) ∧
      (∀ v ∈ B, ∃ w ∈ B, edge G v w) := by
  rintro ⟨A,B,sa,sb,na,nb,d,va,vb⟩
  obtain ⟨as',an,av⟩ := base_viable G U A sa na va
  obtain ⟨bs',bn,bv⟩ := base_viable G U B sb nb vb
  exact old ⟨_,_,as',bs',an,bn,d.preimage entry,av,bv⟩


/-- A full scan is finite, with constant source until a legal exit. -/
theorem segment (σ : Node m → Node m) (leg : ∀ z, edge G z (σ z)) (z : Node m) :
    ∃ w, G.E (src z) w ∧ ∃ n : ℕ, 0 < n ∧ σ^[n] z = entry w ∧
      ∀ j < n, src (σ^[j] z) = src z := by
  induction z using (measure (fun t : Node m => m - (idx t).val)).wf.induction with
  | h z ih =>
    rcases split_edge G (leg z) with ⟨eq,lt⟩|⟨w,e,ex⟩
    · have smaller : m - (idx (σ z)).val < m - (idx z).val := by omega
      obtain ⟨w,e,n,pos,out,pre⟩ := ih (σ z) smaller
      refine ⟨w,eq ▸ e,n+1,Nat.succ_pos _,?_,?_⟩
      · rwa [iterate_succ_apply]
      intro j jn
      cases j with
      | zero => rfl
      | succ j =>
        rw [iterate_succ_apply]
        exact (pre j (Nat.lt_of_succ_lt_succ jn)).trans eq
    refine ⟨w,e,1,by decide,ex,?_⟩
    intro j hj
    have : j = 0 := by omega
    subst j
    rfl

theorem project (σ : Node m → Node m) (leg : ∀ z, edge G z (σ z)) :
    ∃ τ : Fin m → Fin m, (∀ v, G.E v (τ v)) ∧ ∀ v, ∃ n : ℕ, 0 < n ∧
      σ^[n] (entry v) = entry (τ v) ∧ ∀ j < n, src (σ^[j] (entry v)) = v := by
  have h (v : Fin m) := segment G σ leg (entry v)
  simp only [src_entry] at h
  choose τ e t using h
  exact ⟨τ,e,t⟩

theorem projects_hits (σ : Node m → Node m) (τ : Fin m → Fin m)
    (trace : ∀ v, ∃ n : ℕ, 0 < n ∧ σ^[n] (entry v) = entry (τ v) ∧
      ∀ j < n, src (σ^[j] (entry v)) = v) (t : ℕ) (v : Fin m) :
    ∃ r : ℕ, τ^[r] v = src (σ^[t] (entry v)) := by
  induction t using Nat.strong_induction_on generalizing v with
  | h t ih =>
    obtain ⟨n,pos,out,pre⟩ := trace v
    by_cases h : t < n
    · exact ⟨0,(pre t h).symm⟩
    obtain ⟨r,eq⟩ := ih (t-n) (by omega) (τ v)
    refine ⟨r+1,?_⟩
    rw [iterate_succ_apply,eq,← out,← iterate_add_apply,Nat.sub_add_cancel (le_of_not_gt h)]

theorem pull
    (h : ∃ σ, (∀ v, (binary G).E v (σ v)) ∧ ∀ i,
      Wins (binary G) i (play (binary G) σ) ∨
        ∃ C : Set _, (binary G).start ∈ C ∧ ∀ v ∈ C, v ∉ (binary G).target i ∧
          σ v ∈ C ∧ ((binary G).owner v = i → ∀ w, (binary G).E v w → w ∈ C)) :
    ∃ τ, (∀ v, G.E v (τ v)) ∧ ∀ i, Wins G i (play G τ) ∨
        ∃ C : Set _, G.start ∈ C ∧ ∀ v ∈ C, v ∉ G.target i ∧
          τ v ∈ C ∧ (G.owner v = i → ∀ w, G.E v w → w ∈ C) := by
  obtain ⟨σ,leg,hσ⟩ := h
  obtain ⟨τ,e,trace⟩ := project G σ leg
  refine ⟨τ,e,?_⟩
  intro i
  rcases hσ i with ⟨t,hit⟩|⟨C,hc,safe⟩
  · obtain ⟨r,hr⟩ := projects_hits σ τ trace t G.start
    exact .inl ⟨r,show τ^[r] G.start ∈ G.target i from hr.symm ▸
      (show src (σ^[t] (entry G.start)) ∈ G.target i from hit)⟩
  right
  refine ⟨bases C,hc,?_⟩
  intro v hv
  refine ⟨?_,?_,?_⟩
  · have z : src (entry v) ∉ G.target i := (safe _ hv).1
    rwa [src_entry] at z
  · obtain ⟨n,hp,out,seg⟩ := trace v
    change entry (τ v) ∈ C
    rw [← out]
    clear out hp seg
    induction n with
    | zero => exact hv
    | succ n ih =>
      rw [iterate_succ_apply']
      exact (safe _ ih).2.1
  intro act
  apply all_exits G C v hv
  intro z hz ez
  exact (safe _ hz).2.2 (show G.owner (src z) = i by rw [ez,act])

end BinaryReach

open BinaryReach

/-- A binary game satisfying all five structural requirements with a map
back on positional equilibrium certificates. -/
theorem OMA.solution : OMA.R_positional_nash_reachability_games_R2_H1_R1.H1 := by
  intro m k G U hs hc hm hh hd
  refine ⟨m*m,binary G,block U,?_,block_closed G U hc,block_min G U hm,
    block_avoid G U hh,block_intersect G U hd,?_,pull G⟩
  · change src (entry G.start) ∈ U
    rwa [src_entry]
  intro v
  refine ⟨BinaryReach.next G v,entry (idx v),?_⟩
  rintro w (e|⟨_,e⟩)
  · exact .inl e
  exact .inr e

