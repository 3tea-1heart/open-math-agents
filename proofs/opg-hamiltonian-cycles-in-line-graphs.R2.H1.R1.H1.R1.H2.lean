import OMAReductions.R_opg_hamiltonian_cycles_in_line_graphs_R2_H1_R1_H1_R1

-- Step opg-hamiltonian-cycles-in-line-graphs.R2.H1.R1.H1.R1.H2: hypothesis H2 of reduction opg-hamiltonian-cycles-in-line-graphs.R2.H1.R1.H1.R1
-- Credit: @CainMinami

namespace OMA.P_opg_hamiltonian_cycles_in_line_graphs_R2_H1_R1_H1_R1_H2

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L19-L21 (via LTS Wiki)
/-- Deleting fewer than `k` vertices leaves the induced graph preconnected. -/
def Survives (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ T : Set V, T.ncard < k → (G.induce Tᶜ).Preconnected

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L23-L29 (via LTS Wiki)
lemma walk_propagate {W : Type*} {H : SimpleGraph W} {P : W → Prop}
    {x y : W} (p : H.Walk x y)
    (step : ∀ u v, H.Adj u v → P u → P v) (hx : P x) : P y := by
  induction p with
  | nil => exact hx
  | cons h _ ih => exact ih (step _ _ h hx)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L31-L34 (via LTS Wiki)
/-- Attachments of an exterior connected component `C` to `S`. -/
def Attachments (G : SimpleGraph V) (S : Set V)
    (C : (G.induce Sᶜ).ConnectedComponent) : Set V :=
  {v | v ∈ S ∧ ∃ x : ↥(Sᶜ : Set V), x ∈ C.supp ∧ G.Adj v x}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L36-L70 (via LTS Wiki)
lemma card_attachments_or_full {k : ℕ} (hk : Survives G k)
    (S : Set V) (C : (G.induce Sᶜ).ConnectedComponent) :
    k ≤ (Attachments G S C).ncard ∨ S ⊆ Attachments G S C := by
  classical
  by_contra hbad
  rw [not_or, not_le] at hbad
  obtain ⟨hlt, hnotSub⟩ := hbad
  obtain ⟨v, hvS, hvnot⟩ := Set.not_subset.mp hnotSub
  let A := Attachments G S C
  obtain ⟨x, hx⟩ := C.nonempty_supp
  have hxnot : x.val ∉ A := by
    rintro ⟨hxS, _⟩
    exact x.property hxS
  let P : ↥(Aᶜ : Set V) → Prop := fun y =>
    ∃ hy : y.val ∈ Sᶜ, (⟨y.val, hy⟩ : ↥(Sᶜ : Set V)) ∈ C.supp
  have hstep : ∀ y z : ↥(Aᶜ : Set V),
      (G.induce Aᶜ).Adj y z → P y → P z := by
    intro y z hyz hyP
    change G.Adj y.val z.val at hyz
    obtain ⟨hyS, hyC⟩ := hyP
    have hzS : z.val ∈ Sᶜ := by
      intro hzS'
      apply z.property
      refine ⟨hzS', ⟨y.val, hyS⟩, hyC, ?_⟩
      exact hyz.symm
    have hzC : (⟨z.val, hzS⟩ : ↥(Sᶜ : Set V)) ∈ C.supp := by
      have hadj : (G.induce Sᶜ).Adj (⟨y.val, hyS⟩ : ↥(Sᶜ : Set V))
          (⟨z.val, hzS⟩ : ↥(Sᶜ : Set V)) := hyz
      exact (C.mem_supp_congr_adj hadj).mp hyC
    exact ⟨hzS, hzC⟩
  have hvnotA : v ∈ Aᶜ := hvnot
  obtain ⟨walk⟩ := hk A hlt ⟨x.val, hxnot⟩ ⟨v, hvnotA⟩
  have hprop := walk_propagate walk hstep ⟨x.property, hx⟩
  obtain ⟨hvS', _⟩ := hprop
  exact hvS' hvS

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L72-L110 (via LTS Wiki)
/-- Two distinct attachments have a simple exterior ear between them. -/
lemma ear_of_attachments {S : Set V} (C : (G.induce Sᶜ).ConnectedComponent)
    {a b : V} (ha : a ∈ Attachments G S C) (hb : b ∈ Attachments G S C) (hab : a ≠ b) :
    ∃ ear : G.Walk a b, ear.IsPath ∧ 1 < ear.length ∧
      ∀ x ∈ ear.support, x ∈ S → x = a ∨ x = b := by
  obtain ⟨aS, x, hx, hax⟩ := ha
  obtain ⟨bS, y, hy, hby⟩ := hb
  have hreach : (G.induce Sᶜ).Reachable x y :=
    ConnectedComponent.exact ((C.mem_supp_iff x).mp hx |>.trans ((C.mem_supp_iff y).mp hy).symm)
  obtain ⟨t, ht⟩ := hreach.exists_isPath
  let f := Embedding.induce (G := G) Sᶜ
  let s : G.Walk x.val y.val := t.map f.toHom
  have hs : s.IsPath :=
    (Walk.isPath_map_iff_of_injective (f := f.toHom) (p := t) f.injective).mpr ht
  have hout : ∀ v : V, v ∈ s.support → v ∉ S := by
    intro v hv
    rw [show s.support = t.support.map f from Walk.support_map _ _] at hv
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    exact u.property
  let ear := (Walk.cons hax s).concat hby.symm
  refine ⟨ear, ?_, ?_, ?_⟩
  · apply (Walk.concat_isPath_iff _).mpr
    refine ⟨(Walk.cons_isPath_iff _ _).mpr ⟨hs, ?_⟩, ?_⟩
    · intro h
      exact hout a h aS
    · intro h
      rcases List.mem_cons.mp h with h' | h'
      · exact hab.symm h'
      · exact hout b h' bS
  · dsimp only [ear]
    rw [Walk.length_concat, Walk.length_cons]
    omega
  · intro z hz hzS
    dsimp only [ear] at hz
    rw [Walk.support_concat, Walk.support_cons] at hz
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with (rfl | hz) | rfl
    · exact Or.inl rfl
    · exact (hout z hz hzS).elim
    · exact Or.inr rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L112-L116 (via LTS Wiki)
lemma start_not_mem_tail {W : Type*} {H : SimpleGraph W} {u v : W}
    {t : H.Walk u v} (ht : t.IsPath) : u ∉ t.support.tail := by
  have h := ht.support_nodup
  rw [← t.cons_tail_support, List.nodup_cons] at h
  exact h.1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L118-L134 (via LTS Wiki)
lemma cycle_edge_ear_extends {a a' : V} (aa : G.Adj a a') (p : G.Walk a' a)
    (hc : (Walk.cons aa p).IsCycle)
    {ear : G.Walk a a'} (he : ear.IsPath) (hl : 1 < ear.length)
    (hout : ∀ x ∈ ear.support, x ∈ p.support → x = a ∨ x = a') :
    ∃ c : G.Walk a' a', c.IsCycle ∧
      (Walk.cons aa p).length < c.length := by
  have hp := ((Walk.cons_isCycle_iff _ _).mp hc).1
  refine ⟨p.append ear, hp.isCycle_append he ?_ (Or.inr hl), ?_⟩
  · intro x hx hy
    have hx' := List.mem_of_mem_tail hx
    have hy' := List.mem_of_mem_tail hy
    rcases hout x hy' hx' with rfl | rfl
    · exact start_not_mem_tail he hy
    · exact start_not_mem_tail hp hx
  · simp [Walk.length_append]
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L136-L164 (via LTS Wiki)
lemma cycle_chord_ear_extends {a a' b b' : V}
    (aa : G.Adj a a') (bb : G.Adj b b')
    (p : G.Walk a' b) (q : G.Walk b' a)
    (hc : (Walk.cons aa (p.append (Walk.cons bb q))).IsCycle)
    {ear : G.Walk a b} (he : ear.IsPath) (hl : 1 < ear.length)
    (hout : ∀ x ∈ ear.support, x ∈ p.support ∨ x ∈ q.support → x = a ∨ x = b)
    (chord : G.Adj a' b') :
    ∃ c : G.Walk b b, c.IsCycle ∧
      (Walk.cons aa (p.append (Walk.cons bb q))).length < c.length := by
  let r := p.reverse.append (Walk.cons chord q)
  have hold : (p.support ++ q.support).Nodup := by
    have h := ((Walk.cons_isCycle_iff _ _).mp hc).1.support_nodup
    simpa [Walk.support_append] using h
  obtain ⟨hp, hq, hd⟩ := List.nodup_append'.mp hold
  have rs : r.support = p.support.reverse ++ q.support := by
    simp [r, Walk.support_append]
  have hr : r.IsPath := by
    rw [Walk.isPath_def, rs, List.nodup_append']
    exact ⟨by simpa using hp, hq, fun x hx hy => hd (by simpa using hx) hy⟩
  refine ⟨r.append ear, hr.isCycle_append he ?_ (Or.inr hl), ?_⟩
  · intro x hx hy
    have hx' := List.mem_of_mem_tail hx
    have hy' := List.mem_of_mem_tail hy
    rw [rs] at hx'
    have both : x ∈ p.support ∨ x ∈ q.support := by simpa using hx'
    rcases hout x hy' both with rfl | rfl
    · exact start_not_mem_tail he hy
    · exact start_not_mem_tail hr hx
  · simp [r, Walk.length_append, Walk.length_cons]
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L166-L178 (via LTS Wiki)
lemma root_at_first {a b : V} (c : G.Walk a a) (hc : c.IsCycle)
    (ab : G.Adj a b) (hd : (⟨⟨a, b⟩, ab⟩ : G.Dart) ∈ c.darts) :
    ∃ tail : G.Walk b a, c = Walk.cons ab tail := by
  cases c with
  | nil => exact (Walk.not_isCycle_nil hc).elim
  | cons h t =>
    have H := hc.nodup_dropLast_support
    rw [← Walk.map_fst_darts] at H
    have heq := List.inj_on_of_nodup_map H List.mem_cons_self hd rfl
    have hsnd := congrArg (fun D : G.Dart => D.snd) heq
    subst_vars
    exact ⟨_, rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L180-L198 (via LTS Wiki)
lemma cycle_split_darts [DecidableEq V] {v : V} (w : G.Walk v v) (hc : w.IsCycle)
    (d e : G.Dart) (hd : d ∈ w.darts) (he : e ∈ w.darts) (hne : d.fst ≠ e.fst) :
    ∃ (p : G.Walk d.snd e.fst) (q : G.Walk e.snd d.fst),
      w.rotate d.fst (w.dart_fst_mem_support_of_mem_darts hd) =
        Walk.cons d.adj (p.append (Walk.cons e.adj q)) := by
  let s := w.rotate d.fst (w.dart_fst_mem_support_of_mem_darts hd)
  have hmem : ∀ x : G.Dart, x ∈ s.darts ↔ x ∈ w.darts :=
    fun x => (w.rotate_darts _ _).mem_iff
  obtain ⟨t, ht⟩ := root_at_first s (hc.rotate _) d.adj ((hmem d).mpr hd)
  have he' : e ∈ (Walk.cons d.adj t).darts := by
    rw [← ht]; exact (hmem e).mpr he
  rw [Walk.darts_cons, List.mem_cons] at he'
  rcases he' with h | h
  · exact absurd (congrArg (fun D : G.Dart => D.fst) h).symm hne
  obtain ⟨p, q, hpq⟩ := (Walk.isSubwalk_toWalk_adj_iff_mem_darts t).mpr h
  refine ⟨p, q, ?_⟩
  change s = _
  rw [ht, hpq, ← Walk.append_assoc]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L200-L204 (via LTS Wiki)
lemma exists_cons_of_isCycle {v : V} (w : G.Walk v v) (hc : w.IsCycle) :
    ∃ (b : V) (aa : G.Adj v b) (p : G.Walk b v), w = Walk.cons aa p := by
  cases w with
  | nil => exact (Walk.not_isCycle_nil hc).elim
  | cons aa p => exact ⟨_, aa, p, rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L206-L226 (via LTS Wiki)
lemma longest_cycle_attachment_bound {k : ℕ} (hk : Survives G k) {v : V}
    (w : G.Walk v v) (hc : w.IsCycle)
    (hmax : ∀ (z : V) (u : G.Walk z z), u.IsCycle → u.length ≤ w.length)
    (C : (G.induce {x | x ∈ w.support}ᶜ).ConnectedComponent) :
    k ≤ (Attachments G {x | x ∈ w.support} C).ncard := by
  let S : Set V := {x | x ∈ w.support}
  rcases card_attachments_or_full hk S C with h | hfull
  · exact h
  obtain ⟨b, aa, p, rfl⟩ := exists_cons_of_isCycle w hc
  have ha : v ∈ Attachments G S C :=
    hfull (show v ∈ S from (Walk.cons aa p).start_mem_support)
  have hb : b ∈ Attachments G S C :=
    hfull (show b ∈ S from List.mem_cons_of_mem _ p.start_mem_support)
  obtain ⟨ear, he, hl, hout⟩ := ear_of_attachments C ha hb aa.ne
  have hout' : ∀ x ∈ ear.support, x ∈ p.support → x = v ∨ x = b := by
    intro x hx hxp
    exact hout x hx (List.mem_cons_of_mem _ hxp)
  obtain ⟨c, hc', hlt⟩ := cycle_edge_ear_extends aa p hc he hl hout'
  exfalso
  exact (not_lt_of_ge (hmax b c hc')) hlt

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L228-L253 (via LTS Wiki)
lemma successor_not_attachment [DecidableEq V] {v : V}
    (w : G.Walk v v) (hc : w.IsCycle)
    (hmax : ∀ (z : V) (u : G.Walk z z), u.IsCycle → u.length ≤ w.length)
    (C : (G.induce {x | x ∈ w.support}ᶜ).ConnectedComponent)
    (d : G.Dart) (hd : d ∈ w.darts)
    (ha : d.fst ∈ Attachments G {x | x ∈ w.support} C) :
    d.snd ∉ Attachments G {x | x ∈ w.support} C := by
  intro hb
  let S : Set V := {x | x ∈ w.support}
  obtain ⟨ear, he, hl, hout⟩ := ear_of_attachments C ha hb d.adj.ne
  let s := w.rotate d.fst ha.1
  obtain ⟨p, hp⟩ := root_at_first s (hc.rotate _) d.adj ((w.rotate_darts _ _).mem_iff.mpr hd)
  have hc' : (Walk.cons d.adj p).IsCycle := hp ▸ hc.rotate _
  have hout' : ∀ x ∈ ear.support, x ∈ p.support → x = d.fst ∨ x = d.snd := by
    intro x hx hxp
    apply hout x hx
    apply (w.mem_support_rotate_iff d.fst ha.1).mp
    rw [show w.rotate d.fst ha.1 = Walk.cons d.adj p from hp]
    exact List.mem_cons_of_mem _ hxp
  obtain ⟨c, hc2, hlt⟩ := cycle_edge_ear_extends d.adj p hc' he hl hout'
  have hlen : (Walk.cons d.adj p).length = w.length := by
    rw [← hp]
    exact Walk.length_rotate _ _ _
  exact (not_lt_of_ge (hmax _ c hc2)) (hlen ▸ hlt)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L255-L280 (via LTS Wiki)
lemma successor_pair_nonadjacent [DecidableEq V] {v : V}
    (w : G.Walk v v) (hc : w.IsCycle)
    (hmax : ∀ (z : V) (u : G.Walk z z), u.IsCycle → u.length ≤ w.length)
    (C : (G.induce {x | x ∈ w.support}ᶜ).ConnectedComponent)
    (d e : G.Dart) (hd : d ∈ w.darts) (he : e ∈ w.darts)
    (ha : d.fst ∈ Attachments G {x | x ∈ w.support} C)
    (hb : e.fst ∈ Attachments G {x | x ∈ w.support} C)
    (hne : d.fst ≠ e.fst) : ¬ G.Adj d.snd e.snd := by
  intro chord
  let S : Set V := {x | x ∈ w.support}
  obtain ⟨p, q, hs⟩ := cycle_split_darts w hc d e hd he hne
  obtain ⟨ear, hep, hl, hout⟩ := ear_of_attachments C ha hb hne
  have hc' : (Walk.cons d.adj (p.append (Walk.cons e.adj q))).IsCycle := by
    rw [← hs]
    exact hc.rotate _
  have hout' : ∀ x ∈ ear.support, x ∈ p.support ∨ x ∈ q.support →
      x = d.fst ∨ x = e.fst := by
    intro x hx hxp
    apply hout x hx
    apply (w.mem_support_rotate_iff d.fst ha.1).mp
    rw [hs]
    simp [Walk.support_append]
    tauto
  obtain ⟨c, hc2, hlt⟩ :=
    cycle_chord_ear_extends d.adj e.adj p q hc' hep hl hout' chord
  have hlen : (Walk.cons d.adj (p.append (Walk.cons e.adj q))).length = w.length := by
    rw [← hs]
    exact Walk.length_rotate _ _ _
  exact (not_lt_of_ge (hmax _ c hc2)) (hlen ▸ hlt)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1.lean#L282-L347 (via LTS Wiki)
lemma exists_indepSet_of_external [Fintype V] [DecidableEq V] {k : ℕ} {v : V}
    (hk : Survives G k) (w : G.Walk v v) (hc : w.IsCycle)
    (hmax : ∀ (z : V) (u : G.Walk z z), u.IsCycle → u.length ≤ w.length)
    (C : (G.induce {x | x ∈ w.support}ᶜ).ConnectedComponent) :
    ∃ I : Finset V, k < I.card ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  classical
  let S : Set V := {x | x ∈ w.support}
  have starting (x : V) (hx : x ∈ w.support) : ∃ d ∈ w.darts, d.fst = x := by
    have h : x ∈ w.support.dropLast := by
      by_cases hv : x = v
      · rw [hv, ← w.support_dropLast hc.not_nil]
        exact w.dropLast.start_mem_support
      · rw [← w.map_fst_darts_append, List.mem_append, List.mem_singleton] at hx
        rw [← w.map_fst_darts]
        exact hx.resolve_right hv
    rw [← w.map_fst_darts, List.mem_map] at h
    exact h
  have dart_exists (a : Attachments G S C) := starting a.val a.property.1
  choose d hd hfst using dart_exists
  let f (x : Attachments G S C) := (d x).snd
  have hinj : Function.Injective f := by
    intro x y hxy
    have H := hc.support_nodup
    rw [← w.map_snd_darts] at H
    have eq := List.inj_on_of_nodup_map H (hd x) (hd y) hxy
    exact Subtype.ext ((hfst x).symm.trans (eq ▸ hfst y))
  let T := Finset.univ.image f
  obtain ⟨x, hx⟩ := C.nonempty_supp
  have inS (z : Attachments G S C) : f z ∈ w.support :=
    w.dart_snd_mem_support_of_mem_darts (hd z)
  have xT : x.val ∉ T := by
    intro hxT
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hxT
    exact x.property (hz ▸ inS z)
  have nonadj (z : Attachments G S C) : ¬ G.Adj x.val (f z) := by
    intro h
    have hA := z.property
    rw [← hfst z] at hA
    exact successor_not_attachment w hc hmax C (d z) (hd z) hA
      ⟨inS z, x, hx, h.symm⟩
  have pairwise (i j : Attachments G S C) (h : f i ≠ f j) : ¬ G.Adj (f i) (f j) := by
    apply successor_pair_nonadjacent w hc hmax C (d i) (d j) (hd i) (hd j)
    · rw [hfst i]; exact i.property
    · rw [hfst j]; exact j.property
    · rw [hfst i, hfst j]
      exact fun e => h (congrArg f (Subtype.ext e))
  refine ⟨insert x.val T, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem xT,
        show T.card = Fintype.card (Attachments G S C) from
          (Finset.card_image_of_injective _ hinj).trans Finset.card_univ]
    have count := longest_cycle_attachment_bound hk w hc hmax C
    change k ≤ (Attachments G S C).ncard at count
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at count
    omega
  · intro u hu v hv
    by_cases huv : u = v
    · subst huv
      exact fun h => G.ne_of_adj h rfl
    · rcases Finset.mem_insert.mp hu with rfl | hu <;>
        rcases Finset.mem_insert.mp hv with rfl | hv
      · exact (huv rfl).elim
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        exact nonadj j
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
        exact fun h => nonadj i h.symm
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        exact pairwise i j huv

lemma cycle_support_toFinset_card [Fintype V] [DecidableEq V] {v : V}
    (w : G.Walk v v) (hc : w.IsCycle) :
    w.support.toFinset.card = w.length := by
  have heq : w.support.toFinset = w.support.tail.toFinset := by
    ext u
    simp only [List.mem_toFinset]
    constructor
    · intro hu
      rw [w.mem_support_iff] at hu
      rcases hu with rfl | hu
      · exact w.end_mem_tail_support hc.not_nil
      · exact hu
    · exact fun hu => List.mem_of_mem_tail hu
  rw [heq, List.toFinset_card_of_nodup hc.support_nodup]
  have hlen : w.support.length = w.length + 1 := w.length_support
  have htail : w.support.tail.length = w.support.length - 1 := List.length_tail
  omega

lemma survives_of_isKConnected {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hconn : OMA.S_opg_hamiltonian_cycles_in_line_graphs.IsKConnected G k) :
    Survives G k := by
  classical
  intro T hT
  have hcard : T.toFinset.card < k := by
    rwa [← Set.ncard_coe_finset, Set.coe_toFinset]
  have hc := hconn.2 T.toFinset hcard
  rw [Set.coe_toFinset] at hc
  exact hc.preconnected

end OMA.P_opg_hamiltonian_cycles_in_line_graphs_R2_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_opg_hamiltonian_cycles_in_line_graphs_R2_H1_R1_H1_R1.H2 := by
  classical
  intro V _ _ G hconn x C hC _ hClt
  by_cases hExt : ∃ (y : V) (D : G.Walk y y), D.IsCycle ∧ C.length < D.length
  · obtain ⟨y, D, hD, hlt⟩ := hExt
    refine Or.inl ⟨y, D, hD, hlt, ?_⟩
    rw [← OMA.P_opg_hamiltonian_cycles_in_line_graphs_R2_H1_R1_H1_R1_H2.cycle_support_toFinset_card D hD]
    exact Finset.card_le_univ _
  · have hmax : ∀ (y : V) (D : G.Walk y y), D.IsCycle → D.length ≤ C.length :=
      fun y D hD => not_lt.mp fun hlt => hExt ⟨y, D, hD, hlt⟩
    have hcard : C.support.toFinset.card < (Finset.univ : Finset V).card := by
      rw [OMA.P_opg_hamiltonian_cycles_in_line_graphs_R2_H1_R1_H1_R1_H2.cycle_support_toFinset_card C hC,
          Finset.card_univ]
      exact hClt
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hv' : v ∉ C.support := by simpa using hv
    let K := (G.induce {y | y ∈ C.support}ᶜ).connectedComponentMk ⟨v, hv'⟩
    obtain ⟨I, hIcard, hIindep⟩ :=
      OMA.P_opg_hamiltonian_cycles_in_line_graphs_R2_H1_R1_H1_R1_H2.exists_indepSet_of_external
        (OMA.P_opg_hamiltonian_cycles_in_line_graphs_R2_H1_R1_H1_R1_H2.survives_of_isKConnected hconn)
        C hC hmax K
    exact Or.inr ⟨I, by omega, hIindep⟩
