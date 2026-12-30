import OMAStatements.S_arxiv_2502_18065
open OMA.S_arxiv_2502_18065

namespace Width

-- Proof guide. The game-to-merge implication is proved in from_strategy.
-- It uses large_flip and trace_step below, the partition conversion
-- merge_of_partition, and the argument starting at Far in the second
-- Width namespace. In particular it does not require the extra hypotheses
-- appearing in the intermediate reductions.
-- The merge-to-game implication is from_merge.

-- Merge to flip, adapted from the proof by bigdegenenergy.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/arxiv-2502.18065.R1.H1.lean#L18-L22 (via LTS Wiki)
lemma within_mono_radius {V : Type} {H : SimpleGraph V} {r₁ r₂ : ℕ} {v w : V}
    (h : r₁ ≤ r₂) (hw : Within H r₁ v w) : Within H r₂ v w := by
  rcases hw with ⟨p, hp⟩
  exact ⟨p, hp.trans h⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/arxiv-2502.18065.R1.H1.lean#L23-L29 (via LTS Wiki)
lemma walk_map_le {V : Type} {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂) :
    ∀ {v w : V} (p : H₁.Walk v w), ∃ q : H₂.Walk v w, q.length = p.length
  | _, _, .nil => ⟨.nil, rfl⟩
  | _, _, .cons h p =>
    let ⟨q, hq⟩ := walk_map_le hle p
    ⟨.cons (hle h) q, by simp [hq]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/arxiv-2502.18065.R1.H1.lean#L30-L35 (via LTS Wiki)
lemma within_mono_graph {V : Type} {H₁ H₂ : SimpleGraph V} {r : ℕ} {v w : V}
    (hle : H₁ ≤ H₂) (hw : Within H₁ r v w) : Within H₂ r v w := by
  rcases hw with ⟨p, hp⟩
  rcases walk_map_le hle p with ⟨q, hq⟩
  exact ⟨q, hq.le.trans hp⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/arxiv-2502.18065.R1.H1.lean#L36-L42 (via LTS Wiki)
lemma within_append_edge {V : Type} {H : SimpleGraph V} {r : ℕ} {v w u : V}
    (hw : Within H r v w) (hadj : H.Adj w u) : Within H (r + 1) v u := by
  rcases hw with ⟨p, hp⟩
  refine ⟨p.concat hadj, ?_⟩
  rw [SimpleGraph.Walk.length_concat]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/arxiv-2502.18065.R1.H1.lean#L43-L58 (via LTS Wiki)
lemma walk_lift_local {V : Type} {R_old R_new next : SimpleGraph V} {r : ℕ} {v : V}
    (hle : R_old ≤ R_new)
    (hloc : ∀ x y, Within R_new (2 * r) v x → next.Adj x y → R_old.Adj x y) :
    ∀ {a b : ℕ} {w u : V} (p : next.Walk w u),
      a + b ≤ 2 * r → Within R_new a v w → p.length ≤ b → Within R_old b w u
  | _, _, _, _, .nil, _, _, _ => ⟨.nil, Nat.zero_le _⟩
  | a, b, w, u, .cons hadj p, hab, hvw, hlen => by
    have hlen' : p.length + 1 ≤ b := hlen
    have hv_w2r : Within R_new (2 * r) v w := within_mono_radius (by omega) hvw
    have hold : R_old.Adj w _ := hloc _ _ hv_w2r hadj
    have hnew : R_new.Adj w _ := hle hold
    have hvw' : Within R_new (a + 1) v _ := within_append_edge hvw hnew
    rcases walk_lift_local hle hloc p (a := a + 1) (b := b - 1)
      (by omega) hvw' (by omega) with ⟨q, hq⟩
    exact ⟨.cons hold q, by simp; omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/arxiv-2502.18065.R1.H1.lean#L59-L66 (via LTS Wiki)
lemma within_lift_local {V : Type} {R_old R_new next : SimpleGraph V} {r : ℕ} {v w : V}
    (hle : R_old ≤ R_new)
    (hloc : ∀ x y, Within R_new (2 * r) v x → next.Adj x y → R_old.Adj x y)
    (hvw : Within R_new r v w) :
    ∀ u, Within next r w u → Within R_old r w u := by
  intro u ⟨p, hp⟩
  exact walk_lift_local hle hloc p (a := r) (b := r) (by omega) hvw hp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/arxiv-2502.18065.R1.H1.lean#L67-L79 (via LTS Wiki)
lemma exists_sym_defaultAdj {V : Type} {G R : SimpleGraph V} {P : V → V}
    (h : UniformUnresolved G R P) :
    ∃ symAdj : V → V → Bool,
      (∀ a b, symAdj a b = symAdj b a) ∧
      (∀ v w, v ≠ w → ¬ R.Adj v w → (G.Adj v w ↔ symAdj (P v) (P w) = true)) := by
  rcases h with ⟨d, hd⟩
  refine ⟨fun a b => d a b && d b a, fun a b => Bool.and_comm _ _, ?_⟩
  intro v w hne hnr
  have h1 := hd v w hne hnr
  have h2 := hd w v hne.symm (fun hr => hnr hr.symm)
  have hsym : G.Adj v w ↔ G.Adj w v := ⟨fun h => h.symm, fun h => h.symm⟩
  cases h1b : d (P v) (P w) <;> cases h2b : d (P w) (P v) <;> simp_all

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/arxiv-2502.18065.R1.H1.lean#L80-L89 (via LTS Wiki)
lemma uniformUnresolved_bot_of_injective {V : Type} [Nonempty V]
    {G : SimpleGraph V} {P : V → V} (hInj : Function.Injective P) :
    UniformUnresolved G ⊥ P := by
  classical
  let inv : V → V := Function.invFun P
  have hinv : ∀ v, inv (P v) = v := Function.leftInverse_invFun hInj
  refine ⟨fun a b => decide (G.Adj (inv a) (inv b)), ?_⟩
  intro v w _ _
  simp [hinv]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/arxiv-2502.18065.R1.H1.lean#L90-L100 (via LTS Wiki)
def flipGraph {V α : Type} (G : SimpleGraph V) (f : V → α) (flip : α → α → Bool)
    (hflip : ∀ a b, flip a b = flip b a) : SimpleGraph V where
  Adj v w := v ≠ w ∧ if flip (f v) (f w) then ¬ G.Adj v w else G.Adj v w
  symm := ⟨by
    intro v w ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rw [hflip (f w) (f v)]
    have hsym : G.Adj v w ↔ G.Adj w v := ⟨fun h => h.symm, fun h => h.symm⟩
    cases hf : flip (f v) (f w) <;> simp_all⟩
  loopless := ⟨fun v ⟨hne, _⟩ => hne rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/arxiv-2502.18065.R1.H1.lean#L101-L127 (via LTS Wiki)
lemma isFlip_flipGraph {V α : Type} [Nonempty V] [Fintype α]
    (G : SimpleGraph V) (f : V → α) (flip : α → α → Bool)
    (hflip : ∀ a b, flip a b = flip b a) {K : ℕ} (hcard : Fintype.card α ≤ K) :
    IsFlip G (flipGraph G f flip hflip) K := by
  classical
  let v₀ : V := Classical.arbitrary V
  let rep : α → V := fun a => if h : ∃ u : V, f u = a then Classical.choose h else v₀
  have hfrep : ∀ v : V, f (rep (f v)) = f v := by
    intro v
    have hex : ∃ u : V, f u = f v := ⟨v, rfl⟩
    dsimp only [rep]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  refine ⟨fun v => rep (f v), fun x y => flip (f x) (f y), ?_, ?_⟩
  · have hsub : Set.range (fun v => rep (f v)) ⊆ Set.range rep := by
      rintro _ ⟨v, rfl⟩
      exact ⟨f v, rfl⟩
    calc (Set.range (fun v => rep (f v))).ncard
        ≤ (Set.range rep).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (Set.univ : Set α).ncard := by
          rw [← Set.image_univ]
          exact Set.ncard_image_le (Set.toFinite _)
      _ = Fintype.card α := by simp
      _ ≤ K := hcard
  · intro v w hne
    simp [flipGraph, hne, hfrep]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/arxiv-2502.18065.R1.H1.lean#L128-L153 (via LTS Wiki)
lemma exists_initial_flip {V : Type} [Nonempty V] {G R_last : SimpleGraph V}
    {P_last : V → V} {k : ℕ}
    (hconst : ∀ v w, P_last v = P_last w)
    (hunif : UniformUnresolved G R_last P_last) :
    ∃ next : SimpleGraph V, IsFlip G next (k + 2 ^ k) ∧ next ≤ R_last := by
  rcases exists_sym_defaultAdj hunif with ⟨symAdj, hsym, hdef⟩
  let v₀ : V := Classical.arbitrary V
  let c : Bool := symAdj (P_last v₀) (P_last v₀)
  let flip : Unit → Unit → Bool := fun _ _ => c
  have hflip : ∀ a b, flip a b = flip b a := fun _ _ => rfl
  refine ⟨flipGraph G (fun _ => ()) flip hflip, ?_, ?_⟩
  · refine isFlip_flipGraph G (fun _ => ()) flip hflip ?_
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    simp
    omega
  · intro v w hadj
    by_contra hnr
    rcases hadj with ⟨hne, hcond⟩
    have hG := hdef v w hne hnr
    have hPv : P_last v = P_last v₀ := hconst v v₀
    have hPw : P_last w = P_last v₀ := hconst w v₀
    have hfc : flip () () = symAdj (P_last v) (P_last w) := by
      simp [flip, c, hPv, hPw]
    rw [hfc] at hcond
    cases hs : symAdj (P_last v) (P_last w) <;> simp_all

def Compatible {V : Type} (G : SimpleGraph V) (P : V → V) (H : SimpleGraph V) : Prop :=
  ∃ b : V → V → Bool, ∀ a c, a ≠ c →
    (H.Adj a c ↔ if b (P a) (P c) then ¬ G.Adj a c else G.Adj a c)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/arxiv-2502.18065.R1.H1.lean#L154-L203 (via LTS Wiki)
lemma exists_step_flip {V : Type} [Fintype V] [Nonempty V]
    {G R_old R_new : SimpleGraph V} {P_old : V → V} {r k : ℕ} (v : V)
    (hunif : UniformUnresolved G R_old P_old)
    (hwidth : (P_old '' {w | Within R_new (2 * r) v w}).ncard ≤ k) :
    ∃ next : SimpleGraph V,
      IsFlip G next (k + 2 ^ k) ∧ Compatible G P_old next ∧
      ∀ x y, Within R_new (2 * r) v x → next.Adj x y → R_old.Adj x y := by
  classical
  rcases exists_sym_defaultAdj hunif with ⟨symAdj, hsym, hdef⟩
  let Sset : Set V := P_old '' {w | Within R_new (2 * r) v w}
  let S : Finset V := Sset.toFinset
  have hScard : S.card ≤ k := by
    have hcoe : (S : Set V) = Sset := Set.coe_toFinset Sset
    rw [← Set.ncard_coe_finset S, hcoe]
    exact hwidth
  let α := S ⊕ (S → Bool)
  let f0 : V → α := fun x =>
    if hx : x ∈ S then
      Sum.inl ⟨x, hx⟩
    else
      Sum.inr (fun b => symAdj x b.1)
  let f := fun x => f0 (P_old x)
  let flip : α → α → Bool := fun a b =>
    match a, b with
    | Sum.inl x, Sum.inl y => symAdj x.1 y.1
    | Sum.inl x, Sum.inr g => g x
    | Sum.inr g, Sum.inl y => g y
    | Sum.inr _, Sum.inr _ => false
  have hflip : ∀ a b, flip a b = flip b a := by
    intro a b
    cases a <;> cases b <;> simp [flip, hsym]
  have hcard : Fintype.card α ≤ k + 2 ^ k := by
    have hα : Fintype.card α = S.card + 2 ^ S.card := by
      simp [α]
    rw [hα]
    exact Nat.add_le_add hScard (Nat.pow_le_pow_right (by norm_num) hScard)
  refine ⟨flipGraph G f flip hflip, isFlip_flipGraph G f flip hflip hcard,
    ⟨fun a b => flip (f0 a) (f0 b), fun _ _ hn => and_iff_right hn⟩, ?_⟩
  intro x y hxv hadj
  by_contra hnr
  rcases hadj with ⟨hne, hcond⟩
  have hG := hdef x y hne hnr
  have hxS : P_old x ∈ S := by
    simp only [S, Set.mem_toFinset, Sset]
    exact ⟨x, hxv, rfl⟩
  have hflip_eq : flip (f x) (f y) = symAdj (P_old x) (P_old y) := by
    by_cases hyS : P_old y ∈ S
    · simp [f, f0, flip, hxS, hyS]
    · simp [f, f0, flip, hxS, hyS, hsym]
  rw [hflip_eq] at hcond
  cases hs : symAdj (P_old x) (P_old y) <;> simp_all

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/arxiv-2502.18065.R1.H1.lean#L204-L249 (via LTS Wiki)
lemma descent_wins {V : Type} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {r k t : ℕ}
    (P : Fin (t + 1) → V → V) (R : Fin (t + 1) → SimpleGraph V)
    (hR0 : R 0 = ⊥)
    (hunif : ∀ i, UniformUnresolved G (R i) (P i))
    (hstep : ∀ i : Fin t,
      R i.castSucc ≤ R i.succ ∧
      ∀ v, (P i.castSucc '' {w | Within (R i.succ) (2 * r) v w}).ncard ≤ k) :
    ∀ (j : ℕ) (hj : j ≤ t), 1 ≤ j →
      ∀ (previous : SimpleGraph V) (v : V),
        (∀ w, Within previous r v w → Within (R ⟨j, Nat.lt_succ_of_le hj⟩) r v w) →
        WinsIn G r (k + 2 ^ k) j previous v := by
  intro j
  induction j with
  | zero =>
    intro _ h1
    omega
  | succ m ih =>
    intro hj _ previous v hinv
    let i : Fin t := ⟨m, Nat.lt_of_succ_le hj⟩
    have hcast : i.castSucc = ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ := rfl
    have hsucc : i.succ = ⟨m + 1, Nat.lt_succ_of_le hj⟩ := rfl
    rcases exists_step_flip (G := G) (R_old := R i.castSucc) (R_new := R i.succ)
        (P_old := P i.castSucc) v (hunif i.castSucc) ((hstep i).2 v) with
      ⟨next, hflip, _, hloc⟩
    refine ⟨next, hflip, ?_⟩
    intro w hvw
    have hvw_R : Within (R i.succ) r v w := by
      simpa [hsucc] using hinv w hvw
    cases m with
    | zero =>
      left
      intro z hadj
      have hvw2r : Within (R i.succ) (2 * r) v w := within_mono_radius (by omega) hvw_R
      have hbot : R i.castSucc = ⊥ := by
        have hi0 : i.castSucc = 0 := by ext; rfl
        rw [hi0, hR0]
      have h0 := hloc w z hvw2r hadj
      rw [hbot] at h0
      exact h0
    | succ m' =>
      right
      refine ih (Nat.le_of_succ_le hj) (Nat.succ_le_succ (Nat.zero_le m')) next w ?_
      have hlift := within_lift_local (hstep i).1 hloc hvw_R
      simpa [hcast] using hlift

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/arxiv-2502.18065.R1.H1.lean#L250-L300 (via LTS Wiki)
theorem from_merge : ∀ n (G : SimpleGraph (Fin (n + 1))) r k,
    HasMergeWidth G (2 * r) k → HasFlipWidth G r (k + 2 ^ k) := by
  intro n G r k hmw
  rcases hmw with ⟨t, P, R, hInj, hConst, hUnif, hStep⟩
  let V := Fin (n + 1)
  let R' : Fin (t + 1) → SimpleGraph V := fun j => if j = 0 then ⊥ else R j
  have hR'0 : R' 0 = ⊥ := by simp [R']
  have hR'succ : ∀ i : Fin t, R' i.succ = R i.succ := by
    intro i
    simp [R', Fin.succ_ne_zero]
  have hUnif' : ∀ j : Fin (t + 1), UniformUnresolved G (R' j) (P j) := by
    intro j
    by_cases hj : j = 0
    · subst hj
      simpa [R'] using uniformUnresolved_bot_of_injective (G := G) hInj
    · simpa [R', hj] using hUnif j
  have hStep' : ∀ i : Fin t,
      R' i.castSucc ≤ R' i.succ ∧
      ∀ v, (P i.castSucc '' {w | Within (R' i.succ) (2 * r) v w}).ncard ≤ k := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [hR'succ]
      by_cases hi : i.castSucc = 0
      · simp [R', hi]
      · simpa [R', hi] using (hStep i).1
    · intro v
      simpa [hR'succ] using (hStep i).2.2 v
  intro v₀
  refine ⟨t + 1, ?_⟩
  rcases exists_initial_flip (G := G) (R_last := R' (Fin.last t))
      (P_last := P (Fin.last t)) (k := k) hConst (hUnif' (Fin.last t)) with
    ⟨G₁, hflip₁, hle₁⟩
  refine ⟨G₁, hflip₁, ?_⟩
  intro w _
  cases t with
  | zero =>
    left
    intro z hadj
    have h0 := hle₁ hadj
    have hlast : Fin.last 0 = (0 : Fin 1) := rfl
    rw [hlast, hR'0] at h0
    exact h0
  | succ t' =>
    right
    refine descent_wins P R' hR'0 hUnif' hStep' (t' + 1) le_rfl (Nat.succ_le_succ (Nat.zero_le t'))
      G₁ w ?_
    intro u hu
    have hlast : (⟨t' + 1, Nat.lt_succ_of_le (le_refl (t' + 1))⟩ : Fin (t' + 2)) =
        Fin.last (t' + 1) := rfl
    rw [hlast]
    exact within_mono_graph hle₁ hu


variable {V : Type} {G H : SimpleGraph V} {r k : ℕ}

def ball (H : SimpleGraph V) (r : ℕ) (x : V) : Set V :=
  {y | Within H r x y}

lemma center_mem (H : SimpleGraph V) (r : ℕ) (x : V) : x ∈ ball H r x :=
  ⟨.nil, Nat.zero_le _⟩

lemma isolated_ball {x : V} (hx : ∀ z, ¬ H.Adj x z) : ball H r x = {x} := by
  apply Set.Subset.antisymm
  · rintro y ⟨p, _⟩
    cases p with
    | nil => rfl
    | cons h _ => exact (hx _ h).elim
  · simpa using center_mem H r x

lemma positive_width [Finite V] [Nonempty V] (h : HasFlipWidth G r k) : 0 < k := by
  let v := Classical.arbitrary V
  obtain ⟨t, ht⟩ := h v
  cases t with
  | zero => exact False.elim ht
  | succ t =>
    obtain ⟨_, ⟨p, _, hp, _⟩, _⟩ := ht
    exact lt_of_lt_of_le ((Set.ncard_pos (Set.toFinite _)).mpr (Set.range_nonempty p)) hp

lemma original_flip [Nonempty V] (G : SimpleGraph V) (hk : 1 ≤ k) : IsFlip G G k := by
  let v := Classical.arbitrary V
  refine ⟨fun _ => v, fun _ _ => false, ?_, ?_⟩
  · simpa using hk
  · simp

-- The last game position satisfying a monotone predicate on the possible moves.
theorem large_flip [Finite V] [Nonempty V] (h : HasFlipWidth G r k)
    (L : Set V → Prop) (hu : L Set.univ) (hm : ∀ A B, A ⊆ B → L A → L B)
    (hs : ∀ x, ¬ L {x}) :
    ∃ H, IsFlip G H k ∧ L {x | ¬ L (ball H r x)} := by
  by_cases h0 : ∃ x, L (ball G r x)
  · obtain ⟨x, hx⟩ := h0
    obtain ⟨t, ht⟩ := h x
    suffices ∀ (i : ℕ) (F : SimpleGraph V) (u : V), WinsIn G r k i F u →
        L (ball F r u) → ∃ H, IsFlip G H k ∧ L {y | ¬ L (ball H r y)} from
      this t G x ht hx
    intro i
    induction i with
    | zero => exact fun _ _ h0 => False.elim h0
    | succ i ih =>
      intro F u hw hu'
      obtain ⟨J, hJ, hnext⟩ := hw
      by_cases h1 : ∃ y ∈ ball F r u, L (ball J r y)
      · obtain ⟨y, hy, hly⟩ := h1
        rcases hnext y hy with hi | hi
        · rw [isolated_ball hi] at hly
          exact (hs y hly).elim
        · exact ih J y hi hly
      · exact ⟨J, hJ, hm _ _ (fun y hy hly => h1 ⟨y, hy, hly⟩) hu'⟩
  · exact ⟨G, original_flip G (positive_width h),
      hm _ _ (fun u _ hu' => h0 ⟨u, hu'⟩) hu⟩

lemma marked_flip [Finite V] [Nonempty V] (h : HasFlipWidth G r k)
    (S : Set V) {b : ℕ} (hb : 1 ≤ b) (hS : b < S.ncard) :
    ∃ H, IsFlip G H k ∧ b < (S ∩ {x | (S ∩ ball H r x).ncard ≤ b}).ncard := by
  let L := fun T : Set V => b < (S ∩ T).ncard
  have hu : L Set.univ := by simpa [L]
  have hm : ∀ A B, A ⊆ B → L A → L B := by
    intro A B hAB hA
    exact lt_of_lt_of_le hA (Set.ncard_le_ncard (Set.inter_subset_inter (Set.Subset.refl S) hAB))
  have hs : ∀ x, ¬ L {x} := by
    intro x
    exact not_lt_of_ge ((Set.ncard_le_ncard (Set.inter_subset_right (s := S)
      (t := {x}))).trans (by simpa))
  obtain ⟨H, hH, hL⟩ := large_flip h L hu hm hs
  exact ⟨H, hH, by simpa only [L, not_lt] using hL⟩

def diff (G : SimpleGraph V) (x y : V) : Set V :=
  {z | x ≠ z ∧ y ≠ z ∧ ¬ (G.Adj x z ↔ G.Adj y z)}

-- The two rows can disagree only on the two local neighborhoods in the flip.
theorem local_pair [Finite V] [Nonempty V] (h : HasFlipWidth G r k)
    (S : Set V) (hS : k < S.ncard) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ H, IsFlip G H k ∧
      (S ∩ ball H r x).ncard ≤ k ∧ (S ∩ ball H r y).ncard ≤ k ∧
      ∀ z ∈ diff G x y, H.Adj x z ∨ H.Adj y z := by
  obtain ⟨H, hH, hc⟩ := marked_flip h S (positive_width h) hS
  obtain ⟨P, f, hP, hf⟩ := hH
  obtain ⟨x, ⟨hx, hbx⟩, y, ⟨hy, hby⟩, hne, heq⟩ :=
    Set.exists_ne_map_eq_of_ncard_lt_of_maps_to (hP.trans_lt hc)
      (fun a _ => Set.mem_range_self (f := P) a)
  refine ⟨x, hx, y, hy, hne, H, ⟨P, f, hP, hf⟩, hbx, hby, ?_⟩
  rintro z ⟨hxz, hyz, hd⟩
  have h1 := hf x z hxz
  have h2 := hf y z hyz
  rw [heq] at h1
  cases hh : f (P y) (P z) <;> simp [hh] at h1 h2 <;> tauto

theorem near_twins [Finite V] [Nonempty V] (h : HasFlipWidth G r k) (hr : 1 ≤ r)
    (S : Set V) (hS : k < S.ncard) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ (S ∩ diff G x y).ncard + 2 ≤ 2 * k := by
  obtain ⟨x, hx, y, hy, hne, H, _, h1, h2, h3⟩ := local_pair h S hS
  refine ⟨x, hx, y, hy, hne, ?_⟩
  have sub : insert x (insert y (S ∩ diff G x y)) ⊆
      (S ∩ ball H r x) ∪ (S ∩ ball H r y) := by
    rintro z (rfl | rfl | ⟨hz, hz'⟩)
    · exact Or.inl ⟨hx, center_mem _ _ _⟩
    · exact Or.inr ⟨hy, center_mem _ _ _⟩
    rcases h3 z hz' with hxz | hyz
    · exact Or.inl ⟨hz, .intro (.cons hxz .nil) hr⟩
    · exact Or.inr ⟨hz, .intro (.cons hyz .nil) hr⟩
  have hn1 : x ∉ insert y (S ∩ diff G x y) := by simp [diff, hne]
  have hn2 : y ∉ S ∩ diff G x y := by simp [diff]
  have hc := (Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_insert_of_notMem hn1, Set.ncard_insert_of_notMem hn2] at hc
  omega

-- Test the strategy with the number of distinct colors in the current move set.
theorem color_pair [Finite V] [Nonempty V] (h : HasFlipWidth G r k)
    (P : V → V) (A : Set V) (hA : k < (P '' A).ncard) :
    ∃ x ∈ A, ∃ y ∈ A, P x ≠ P y ∧ ∃ H, IsFlip G H k ∧
      (P '' (A ∩ ball H r x)).ncard ≤ k ∧ (P '' (A ∩ ball H r y)).ncard ≤ k ∧
      (∃ Q, Q x = Q y ∧ (Set.range Q).ncard ≤ k ∧
        ∃ b : V → V → Bool, ∀ v w, v ≠ w →
          (H.Adj v w ↔ if b (Q v) (Q w) then ¬ G.Adj v w else G.Adj v w)) ∧
      ∀ z ∈ diff G x y, H.Adj x z ∨ H.Adj y z := by
  classical
  let L := fun T : Set V => k < (P '' (A ∩ T)).ncard
  have hu : L Set.univ := by simpa [L]
  have hm : ∀ B C, B ⊆ C → L B → L C := by
    intro B C hBC hB
    exact lt_of_lt_of_le hB (Set.ncard_le_ncard
      (Set.image_mono (Set.inter_subset_inter (Set.Subset.refl A) hBC)))
  have hs : ∀ x, ¬ L {x} := by
    intro x
    have hx : (P '' (A ∩ {x})).ncard ≤ 1 := by
      apply (Set.ncard_image_le (Set.toFinite _)).trans
      exact (Set.ncard_le_ncard Set.inter_subset_right).trans (by simp)
    exact not_lt_of_ge (hx.trans (positive_width h))
  obtain ⟨H, ⟨Q, b, hQ, hb⟩, hl⟩ := large_flip h L hu hm hs
  let U := A ∩ {x | ¬ L (ball H r x)}
  change k < (P '' U).ncard at hl
  have hxy : ∃ x ∈ U, ∃ y ∈ U, P x ≠ P y ∧ Q x = Q y := by
    by_contra! hneg
    let f := Function.invFunOn P U
    have hinv : ∀ z ∈ P '' U, f z ∈ U ∧ P (f z) = z := by
      rintro _ ⟨x, hx, rfl⟩
      exact Function.invFunOn_pos (f := P) (s := U) ⟨x, hx, rfl⟩
    obtain ⟨a, ha, c, hc, hac, heq⟩ :=
      Set.exists_ne_map_eq_of_ncard_lt_of_maps_to (hQ.trans_lt hl)
        (fun z _ => Set.mem_range_self (f := Q) (f z))
    exact hneg _ (hinv a ha).1 _ (hinv c hc).1
      (by rw [(hinv a ha).2, (hinv c hc).2]; exact hac) heq
  obtain ⟨x, ⟨hx, hx'⟩, y, ⟨hy, hy'⟩, hne, hxy'⟩ := hxy
  refine ⟨x, hx, y, hy, hne, H, ⟨Q, b, hQ, hb⟩, le_of_not_gt hx', le_of_not_gt hy', ⟨Q, hxy', hQ, b, hb⟩, ?_⟩
  rintro z ⟨hxz, hyz, hd⟩
  have h1 := hb x z hxz
  have h2 := hb y z hyz
  rw [hxy'] at h1
  cases hh : b (Q y) (Q z) <;> simp [hh] at h1 h2 <;> tauto

lemma within_trans {a b c : V} {s : ℕ} (hab : Within G r a b) (hbc : Within G s b c) :
    Within G (r+s) a c := by
  obtain ⟨p, hp⟩ := hab
  obtain ⟨q, hq⟩ := hbc
  exact ⟨p.append q, by simpa using Nat.add_le_add hp hq⟩

lemma within_symm {a b : V} (hab : Within G r a b) : Within G r b a := by
  obtain ⟨p, hp⟩ := hab
  exact ⟨p.reverse, by simpa⟩

theorem local_first_merge [Finite V] [Nonempty V] (h : HasFlipWidth G r k)
    (hr : 1 ≤ r) (hV : k < (Set.univ : Set V).ncard) :
    ∃ P : V → V, ¬ Function.Injective P ∧ ∃ R : SimpleGraph V,
      UniformUnresolved G R P ∧ ∀ v, (ball R r v).ncard ≤ 2 * k := by
  classical
  obtain ⟨x, _, y, _, hxy, hd⟩ := near_twins h hr Set.univ hV
  rw [Set.univ_inter] at hd
  let P : V → V := fun v => if v = x then y else v
  let S := insert x (insert y (diff G x y))
  have hc : S.ncard ≤ 2 * k := by
    have h1 : x ∉ insert y (diff G x y) := by simp [diff, hxy]
    have h2 : y ∉ diff G x y := by simp [diff]
    unfold S
    rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2]
    exact hd
  let R : SimpleGraph V :=
    { Adj := fun a b => a ≠ b ∧ a ∈ S ∧ b ∈ S
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have ht : ∀ z, z ∉ S → z ≠ x ∧ z ≠ y ∧ (G.Adj x z ↔ G.Adj y z) := by
    intro z hz
    simp [S, diff] at hz
    exact ⟨hz.1, hz.2.1, hz.2.2 (Ne.symm hz.1) (Ne.symm hz.2.1)⟩
  refine ⟨P, fun hi => hxy (hi (by simp [P])), R, ?_, ?_⟩
  · refine ⟨fun a b => decide (G.Adj a b), ?_⟩
    intro a b hab hn
    simp only [decide_eq_true_eq]
    by_cases ha : a = x
    · subst a
      have hb := ht b (fun hb => hn ⟨hab, Set.mem_insert _ _, hb⟩)
      simpa [P, hb.1] using hb.2.2
    by_cases hb : b = x
    · subst b
      have hh := ht a (fun h' => hn ⟨hab, h', Set.mem_insert _ _⟩)
      simp [P, ha]
      exact (G.adj_comm a x).trans (hh.2.2.trans (G.adj_comm y a))
    · simp [P, ha, hb]
  · intro v
    by_cases hv : v ∈ S
    · apply le_trans _ hc
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro w ⟨p, _⟩
      have reach : ∀ a b, R.Walk a b → a ∈ S → b ∈ S := by
        intro a b q
        induction q with
        | nil => exact id
        | cons e _ ih => exact fun _ => ih e.2.2
      exact reach v w p hv
    · have hi : ∀ z, ¬ R.Adj v z := fun z he => hv he.2.1
      rw [isolated_ball hi, Set.ncard_singleton]
      omega

-- A partition is used only through its equality relation on vertices.
def Finer (P Q : V → V) : Prop := ∀ a b, P a = P b → Q a = Q b

def closeIn (G : SimpleGraph V) (P : V → V) (r : ℕ) (v w : V) : Prop :=
  ∀ H : SimpleGraph V, Compatible G P H → Within H r v w

lemma Compatible.finer [Nonempty V] {P Q : V → V} (h : Compatible G Q H)
    (hp : Finer P Q) : Compatible G P H := by
  obtain ⟨b, hb⟩ := h
  let g := Function.invFun P
  have hg : ∀ x, Q (g (P x)) = Q x := fun x =>
    hp _ _ (Function.invFun_eq ⟨x, rfl⟩)
  refine ⟨fun a c => b (Q (g a)) (Q (g c)), ?_⟩
  intro x y hxy
  simp only [hg]
  exact hb x y hxy

def agreed (G : SimpleGraph V) (P : V → V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ closeIn G P 3 a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun H hH => within_symm (h.2 H hH)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma agreed_mono [Nonempty V] {P Q : V → V} (hp : Finer P Q) :
    agreed G P ≤ agreed G Q :=
  fun _ _ h => ⟨h.1, fun H hH => h.2 H (hH.finer hp)⟩

lemma agreed_dist {P : V → V} {x y : V} (h : Within (agreed G P) r x y) :
    closeIn G P (3 * r) x y := by
  intro H hh
  have aux : ∀ a b, ∀ p : (agreed G P).Walk a b, Within H (3 * p.length) a b := by
    intro a b p
    induction p with
    | nil => exact ⟨.nil, Nat.zero_le _⟩
    | cons e p ih =>
      exact within_mono_radius (by simp; omega) (within_trans (e.2 H hh) ih)
  obtain ⟨p, hp⟩ := h
  exact within_mono_radius (Nat.mul_le_mul_left 3 hp) (aux x y p)

lemma direct {u v : V} (h : G.Adj u v) : Within G 1 u v :=
  ⟨.cons h .nil, le_rfl⟩

lemma three {x a b y : V} (h1 : Within G 1 x a) (h2 : Within G 1 a b)
    (h3 : Within G 1 b y) : Within G 3 x y :=
  within_trans (within_trans h1 h2) h3

lemma stays (G : SimpleGraph V) (u : V) : Within G 1 u u := ⟨.nil, Nat.zero_le _⟩

-- If two pairs in one rectangle have opposite entries, and the rows and
-- columns agree on the two representatives, one of the pairs has a short path
-- in every compatible flip. Compare Drabik et al., arXiv:2602.23867, Lemma 5.2.
lemma far_pair {P : V → V} {x y : V} (hxy : x ≠ y) (h : ¬ (agreed G P).Adj x y) :
    ∃ H : SimpleGraph V, ¬ Within H 3 x y ∧
      ∀ a b, P a = P x → P b = P y → ¬ (G.Adj a b ↔ G.Adj x y) → Within H 1 a b := by
  have hn : ¬ closeIn G P 3 x y := fun hh => h ⟨hxy, hh⟩
  unfold closeIn at hn
  push Not at hn
  obtain ⟨H, ⟨f, hf⟩, hfar⟩ := hn
  refine ⟨H, hfar, ?_⟩
  intro a b ha hb hg
  by_cases hab : a = b
  · subst b
    exact stays _ _
  have hnxy : ¬ H.Adj x y := fun he => hfar (within_mono_radius (by decide) (direct he))
  apply direct
  rw [hf _ _ hab, ha, hb]
  rw [hf _ _ hxy] at hnxy
  cases ht : f (P x) (P y) <;> simp [ht] at hnxy ⊢ <;> tauto

lemma no_far_mismatch {P : V → V} {x y u v : V}
    (hxu : P u = P x) (hyv : P v = P y)
    (hxy : x ≠ y) (huv : u ≠ v)
    (h1 : ¬ (agreed G P).Adj x y) (h2 : ¬ (agreed G P).Adj u v)
    (hr : ∃ t, P t = P y ∧ (G.Adj x t ↔ G.Adj u t))
    (hc : ∃ s, P s = P x ∧ (G.Adj s y ↔ G.Adj s v))
    (hxyG : G.Adj x y) (huvG : ¬ G.Adj u v) : False := by
  obtain ⟨H, hf, h⟩ := far_pair hxy h1
  obtain ⟨K, kf, k'⟩ := far_pair huv h2
  have h0 : ∀ a b, P a = P x → P b = P y → ¬ G.Adj a b → Within H 1 a b :=
    fun a b ha hb hn => h a b ha hb (fun he => hn (he.mpr hxyG))
  have hOne : ∀ a b, P a = P x → P b = P y → G.Adj a b → Within K 1 a b :=
    fun a b ha hb he => k' a b (ha.trans hxu.symm) (hb.trans hyv.symm)
      (fun hh => huvG (hh.mp he))
  obtain ⟨t, ht, ht'⟩ := hr
  obtain ⟨s, hs, hs'⟩ := hc
  by_cases hxv : G.Adj x v
  · by_cases huy : G.Adj u y
    · exact kf (three (hOne _ _ hxu rfl huy) (within_symm (hOne _ _ rfl rfl hxyG))
        (hOne _ _ rfl hyv hxv))
    by_cases hxt : G.Adj x t
    · exact kf (three (hOne _ _ hxu ht (ht'.mp hxt)) (within_symm (hOne _ _ rfl ht hxt))
        (hOne _ _ rfl hyv hxv))
    · exact hf (three (h0 _ _ rfl ht hxt) (within_symm (h0 _ _ hxu ht (mt ht'.mpr hxt)))
        (h0 _ _ hxu rfl huy))
  · by_cases huy : G.Adj u y
    · by_cases hsy : G.Adj s y
      · exact kf (three (hOne _ _ hxu rfl huy) (within_symm (hOne _ _ hs rfl hsy))
          (hOne _ _ hs hyv (hs'.mp hsy)))
      · exact hf (three (h0 _ _ rfl hyv hxv) (within_symm (h0 _ _ hs hyv (mt hs'.mpr hsy)))
          (h0 _ _ hs rfl hsy))
    · exact hf (three (h0 _ _ rfl hyv hxv) (within_symm (h0 _ _ hxu hyv huvG))
        (h0 _ _ hxu rfl huy))

lemma internal_mismatch {P : V → V} {x y u v : V}
    (hxu : P u = P x) (hyv : P v = P y) (hsame : P x = P y)
    (hxy : x ≠ y) (huv : u ≠ v)
    (h1 : ¬ (agreed G P).Adj x y) (h2 : ¬ (agreed G P).Adj u v)
    (hxyG : G.Adj x y) (huvG : ¬ G.Adj u v) : False := by
  obtain ⟨H, hf, h⟩ := far_pair hxy h1
  obtain ⟨K, kf, k'⟩ := far_pair huv h2
  have hOne : ∀ a b, P a = P x → P b = P y → G.Adj a b → Within K 1 a b :=
    fun a b ha hb he => k' a b (ha.trans hxu.symm) (hb.trans hyv.symm)
      (fun hh => huvG (hh.mp he))
  have cover : ∀ a, P a = P x → Within K 1 a x ∨ Within K 1 a y := by
    intro a ha
    by_cases hax : G.Adj x a
    · exact Or.inl (within_symm (hOne x a rfl (ha.trans hsame) hax))
    by_cases hay : G.Adj a y
    · exact Or.inr (hOne a y ha rfl hay)
    have hxa := h x a rfl (ha.trans hsame) (fun e => hax (e.mpr hxyG))
    have hay' := h a y ha rfl (fun e => hay (e.mpr hxyG))
    exact (hf (three hxa (stays _ _) hay')).elim
  have hxy' := hOne x y rfl rfl hxyG
  apply kf
  rcases cover u hxu with hu | hu <;>
    rcases cover v (hyv.trans hsame.symm) with hv | hv
  · exact three hu (stays _ _) (within_symm hv)
  · exact three hu hxy' (within_symm hv)
  · exact three hu (within_symm hxy') (within_symm hv)
  · exact three hu (stays _ _) (within_symm hv)

open Set

noncomputable def code [Nonempty V] {α : Type} (f : V → α) (v : V) : V :=
  Function.invFun f (f v)

lemma code_eq [Nonempty V] {α : Type} {f : V → α} {x y : V} :
    code f x = code f y ↔ f x = f y := by
  constructor
  · intro he
    have a : f (code f x) = f x := Function.invFun_eq ⟨x, rfl⟩
    have b : f (code f y) = f y := Function.invFun_eq ⟨y, rfl⟩
    exact a.symm.trans ((congrArg f he).trans b)
  · exact fun h => congrArg (Function.invFun f) h

lemma count_by [Nonempty V] {α β : Type} [Finite β]
    (X : Set V) (f : V → α) (g : V → β) (S : Set β)
    (h : ∀ x ∈ X, g x ∈ S)
    (he : ∀ x ∈ X, ∀ y ∈ X, g x = g y → f x = f y) :
    (f '' X).ncard ≤ S.ncard := by
  let inv := Function.invFunOn g X
  have hsub : f '' X ⊆ (f ∘ inv) '' S := by
    rintro _ ⟨x, hx, rfl⟩
    have hi : inv (g x) ∈ X ∧ g (inv (g x)) = g x :=
      Function.invFunOn_pos ⟨x, hx, rfl⟩
    exact ⟨g x, h x hx, he _ hi.1 x hx hi.2⟩
  exact (ncard_le_ncard hsub ((toFinite _).image _)).trans (ncard_image_le (toFinite S))

def samples [LinearOrder V] (P : V → V) : Set V :=
  {z | ∀ y, P y = P z → z ≤ y}

lemma sample_exists [Finite V] [LinearOrder V] (P : V → V) (x : V) :
    ∃ s ∈ samples P, P s = P x := by
  obtain ⟨s, hs, hm⟩ :=
    Set.exists_min_image {z | P z = P x} id (Set.toFinite _) ⟨x, rfl⟩
  exact ⟨s, fun y hy => hm y (hy.trans hs), hs⟩

lemma samples_inj [LinearOrder V] (P : V → V) : Set.InjOn P (samples P) :=
  fun _ hx _ hy hxy => le_antisymm (hx _ hxy.symm) (hy _ hxy)

lemma samples_nested [LinearOrder V] {P Q : V → V} (h : Finer P Q) :
    samples Q ⊆ samples P := fun _ hz u hu => hz u (h _ _ hu)

noncomputable def refineBy [Nonempty V] [LinearOrder V] (G : SimpleGraph V) (P : V → V) :=
  code fun x => (P x, {z | z ∈ samples P ∧ P z ≠ P x ∧ G.Adj x z})

lemma refineBy_eq [Nonempty V] [LinearOrder V] {P : V → V} {x y : V} :
    refineBy G P x = refineBy G P y ↔
      P x = P y ∧ ∀ z ∈ samples P, P z ≠ P x → (G.Adj x z ↔ G.Adj y z) := by
  unfold refineBy
  rw [code_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨h, hs⟩
    refine ⟨h, fun z hz hne => ?_⟩
    have ht := Set.ext_iff.mp hs z
    exact ⟨fun he => (ht.mp ⟨hz, hne, he⟩).2.2,
      fun he => (ht.mpr ⟨hz, h ▸ hne, he⟩).2.2⟩
  · rintro ⟨h, hs⟩
    refine ⟨h, ?_⟩
    ext z
    simp only [Set.mem_ofPred_eq, ← h]
    exact and_congr_right fun hz => and_congr_right (hs z hz)

lemma refineBy_mono [Nonempty V] [LinearOrder V] {P Q : V → V} (h : Finer P Q) :
    Finer (refineBy G P) (refineBy G Q) := by
  intro a b hab
  obtain ⟨hp, ht⟩ := refineBy_eq.mp hab
  exact refineBy_eq.mpr ⟨h _ _ hp, fun s hs hd =>
    ht s (samples_nested h hs) (mt (h _ _) hd)⟩

lemma far_constant [Finite V] [Nonempty V] [LinearOrder V] {P : V → V} {x y u v : V}
    (hx : refineBy G P x = refineBy G P u) (hy : refineBy G P y = refineBy G P v)
    (hxy : x ≠ y) (huv : u ≠ v)
    (h1 : ¬ (agreed G P).Adj x y) (h2 : ¬ (agreed G P).Adj u v)
    (hg : G.Adj x y) : G.Adj u v := by
  by_contra hn
  obtain ⟨hx', hx''⟩ := refineBy_eq.mp hx
  obtain ⟨hy', hy''⟩ := refineBy_eq.mp hy
  by_cases he : P x = P y
  · exact internal_mismatch hx'.symm hy'.symm he hxy huv h1 h2 hg hn
  obtain ⟨s, hs, hps⟩ := sample_exists P x
  obtain ⟨t, ht, hpt⟩ := sample_exists P y
  have htt := hx'' t ht (fun e => he (e.symm.trans hpt))
  have hss := hy'' s hs (fun e => he (hps.symm.trans e))
  exact no_far_mismatch hx'.symm hy'.symm hxy huv h1 h2 ⟨t, hpt, htt⟩
    ⟨s, hps, (G.adj_comm _ _).trans (hss.trans (G.adj_comm _ _))⟩ hg hn

lemma uniform_agreed [Finite V] [Nonempty V] [LinearOrder V] (G : SimpleGraph V) (P : V → V) :
    UniformUnresolved G (agreed G P) (refineBy G P) := by
  classical
  let d := fun i j => ∃ u v, refineBy G P u = i ∧ refineBy G P v = j ∧
    u ≠ v ∧ ¬ (agreed G P).Adj u v ∧ G.Adj u v
  refine ⟨fun i j => decide (d i j), ?_⟩
  intro x y hxy hnr
  simp only [decide_eq_true_eq]
  exact ⟨fun hg => ⟨x, y, rfl, rfl, hxy, hnr, hg⟩,
    fun ⟨_, _, hu, hv, hne, hn, hg⟩ => far_constant hu hv hne hxy hn hnr hg⟩

def allBall (G : SimpleGraph V) (P : V → V) (r : ℕ) (v : V) :=
  {w | closeIn G P r v w}

lemma allBall_mono {P : V → V} {a : V} {s : ℕ} (h : r ≤ s) :
    allBall G P r a ⊆ allBall G P s a :=
  fun _ hx H hH => within_mono_radius h (hx H hH)

lemma separating_near {P Q : V → V} {a x y z : V} (hp : Finer P Q)
    (hx : x ∈ allBall G Q r a) (hy : y ∈ allBall G Q r a)
    (hxy : P x = P y) (hz : ¬ (G.Adj x z ↔ G.Adj y z)) :
    z ∈ allBall G Q (r+1) a := by
  by_cases h1 : x = z
  · exact h1 ▸ allBall_mono (Nat.le_succ r) hx
  by_cases h2 : y = z
  · exact h2 ▸ allBall_mono (Nat.le_succ r) hy
  intro H hH
  have hx' := hx H hH
  have hy' := hy H hH
  obtain ⟨b, hb⟩ := hH
  have hxa := hb x z h1
  have hya := hb y z h2
  rw [hp x y hxy] at hxa
  have ha : H.Adj x z ∨ H.Adj y z := by
    cases ht : b (Q y) (Q z) <;> simp [ht] at hxa hya <;> tauto
  exact ha.elim (within_append_edge hx') (within_append_edge hy')

-- A transversal refines the colors of a ball by at most one bit per visible part.
lemma count_refinement [Finite V] [Nonempty V] [LinearOrder V] {P Q : V → V}
    (hp : Finer P Q) (v : V) (hw : (P '' allBall G Q (3*r+1) v).ncard ≤ k) :
    (refineBy G P '' ball (agreed G Q) r v).ncard ≤ k * 2 ^ k := by
  let B := allBall G Q (3*r+1) v
  let S := samples P ∩ B
  have hs : S.ncard ≤ k := by
    have hi : Set.InjOn P S := (samples_inj P).mono inter_subset_left
    rw [← hi.ncard_image]
    exact (ncard_le_ncard (Set.image_mono (show S ⊆ B from inter_subset_right))).trans hw
  let f : V → V × Set V := fun x => (P x, {z | z ∈ S ∧ G.Adj x z})
  have hsub : ball (agreed G Q) r v ⊆ allBall G Q (3*r) v :=
    fun _ hx => agreed_dist hx
  apply le_trans (b := ((P '' B) ×ˢ (𝒫 S)).ncard)
  · apply count_by _ _ f
    · exact fun x hx => ⟨⟨x, allBall_mono (Nat.le_succ _) (hsub hx), rfl⟩, fun _ h => h.1⟩
    intro x hx y hy h
    have hP : P x = P y := congrArg Prod.fst h
    have hA : {z | z ∈ S ∧ G.Adj x z} = {z | z ∈ S ∧ G.Adj y z} := congrArg Prod.snd h
    refine refineBy_eq.mpr ⟨hP, ?_⟩
    intro z hz _
    by_contra hd
    have hz' : z ∈ S := ⟨hz, separating_near hp (hsub hx) (hsub hy) hP hd⟩
    exact hd (by simpa [hz'] using Set.ext_iff.mp hA z)
  · rw [Set.ncard_prod, Set.ncard_powerset]
    exact Nat.mul_le_mul hw (Nat.pow_le_pow_right (by decide) hs)

def PartitionBound (G : SimpleGraph V) (r k : ℕ) : Prop :=
  ∃ (t : ℕ) (P : Fin (t+1) → V → V),
    Function.Injective (P 0) ∧ (∀ v w, P (Fin.last t) v = P (Fin.last t) w) ∧
    ∀ i : Fin t, Finer (P i.castSucc) (P i.succ) ∧
      ∀ v, (P i.castSucc '' allBall G (P i.succ) r v).ncard ≤ k

-- Adapted from Drabik et al., arXiv:2602.23867, Theorem 5.1.
theorem merge_of_partition [Finite V] [Nonempty V] [LinearOrder V]
    (h : PartitionBound G (3*r+1) k) : HasMergeWidth G r (k * 2 ^ k) := by
  obtain ⟨t, P, hi, hc, hs⟩ := h
  refine ⟨t, fun j => refineBy G (P j), fun j => agreed G (P j), ?_, ?_,
    fun _ => uniform_agreed _ _, ?_⟩
  · exact fun _ _ he => hi (refineBy_eq.mp he).1
  · exact fun x y => refineBy_eq.mpr ⟨hc x y, fun z _ hn => (hn (hc z x)).elim⟩
  intro i
  obtain ⟨hp, hw⟩ := hs i
  exact ⟨agreed_mono hp, refineBy_mono hp, fun v => count_refinement hp v (hw v)⟩

section Marks

variable [Nonempty V]

noncomputable def entry (G : SimpleGraph V) (x z : V) : Bool × Bool := by
  classical
  exact (decide (x = z), decide (G.Adj x z))

omit [Nonempty V] in
lemma entry_eq {x y z : V} : entry G x z = entry G y z ↔
    ((x = z ↔ y = z) ∧ (G.Adj x z ↔ G.Adj y z)) := by
  classical
  simp [entry]

noncomputable def marks (G : SimpleGraph V) (A : Set V) : V → V :=
  code fun x (z : A) => entry G x z.1

lemma marks_eq {A : Set V} {x y : V} : marks G A x = marks G A y ↔
    ∀ z ∈ A, entry G x z = entry G y z := by
  unfold marks
  rw [code_eq]
  exact ⟨fun h z hz => congrFun h ⟨z, hz⟩, fun h => funext fun z => h z z.2⟩

lemma marks_finer {A B : Set V} (h : B ⊆ A) : Finer (marks G A) (marks G B) :=
  fun _ _ he => marks_eq.mpr fun z hz => (marks_eq.mp he) z (h hz)

lemma marks_inj : Function.Injective (marks G Set.univ) := by
  intro x y h
  exact (entry_eq.mp (marks_eq.mp h y trivial)).1.mpr rfl

lemma marks_empty (G : SimpleGraph V) (x y : V) : marks G ∅ x = marks G ∅ y :=
  marks_eq.mpr (by simp)

omit [Nonempty V] in
lemma entry_separates {P : V → V} {x y z : V} (h : Compatible G P H)
    (he : P x = P y) (hne : entry G x z ≠ entry G y z) :
    Within H 1 z x ∨ Within H 1 z y := by
  by_cases h1 : x = z
  · subst x
    exact Or.inl (stays _ _)
  by_cases h2 : y = z
  · subst y
    exact Or.inr (stays _ _)
  obtain ⟨b, hb⟩ := h
  have hxx := hb x z h1
  have hyy := hb y z h2
  rw [he] at hxx
  have hne' : ¬ (G.Adj x z ↔ G.Adj y z) := fun hg =>
    hne (entry_eq.mpr ⟨iff_of_false h1 h2, hg⟩)
  have hor : H.Adj x z ∨ H.Adj y z := by
    cases hf : b (P y) (P z) <;> simp [hf] at hxx hyy <;> tauto
  exact hor.imp (fun he' => direct he'.symm) (fun he' => direct he'.symm)

-- Inside a ball in a k-flip, only nearby marks distinguish vertices in
-- the same flip class. Other marks contribute no additional bits.
lemma marks_on_ball [Finite V] (h : IsFlip G H k) {A : Set V} {v : V}
    (hw : (A ∩ ball H (r+1) v).ncard ≤ k) :
    (marks G A '' ball H r v).ncard ≤ k * 4 ^ k := by
  classical
  obtain ⟨P, b, hP, hb⟩ := h
  let T := A ∩ ball H (r+1) v
  let f : V → V × (T → Bool × Bool) := fun x => (P x, fun z => entry G x z.1)
  have hcard : (Set.range P ×ˢ (Set.univ : Set (T → Bool × Bool))).ncard ≤ k * 4 ^ k := by
    let _ := Fintype.ofFinite T
    have hc : (univ : Set (T → Bool × Bool)).ncard = 4 ^ T.ncard := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun]
      have ht : Fintype.card T = T.ncard := by simp [Set.ncard]
      simp [ht]
    rw [ncard_prod, hc]
    exact Nat.mul_le_mul hP (Nat.pow_le_pow_right (by decide) hw)
  refine le_trans (count_by (ball H r v) (marks G A) f (Set.range P ×ˢ (Set.univ : Set (T → Bool × Bool))) (fun x _ => ⟨Set.mem_range_self x, trivial⟩) ?_) hcard
  intro x hx y hy hf
  have hxy : P x = P y := congrArg Prod.fst hf
  apply marks_eq.mpr
  intro z hz
  by_contra hne
  have hz' : z ∈ T := by
    refine ⟨hz, ?_⟩
    rcases entry_separates (G := G) (H := H) ⟨b, hb⟩ hxy hne with hxz | hyz
    · exact within_trans hx (within_symm hxz)
    · exact within_trans hy (within_symm hyz)
  exact hne (congrFun (congrArg Prod.snd hf) ⟨z, hz'⟩)

-- The flip need only be usable at the stage after the indicated marks vanish.
def Drop (G : SimpleGraph V) (d k : ℕ) (A B : Set V) : Prop :=
  B ⊆ A ∧ ∀ z ∈ A \ B, ∃ H : SimpleGraph V, IsFlip G H k ∧
    Compatible G (marks G B) H ∧ (A ∩ ball H d z).ncard ≤ k

def OrderBound (G : SimpleGraph V) (d k : ℕ) : Prop :=
  ∃ (t : ℕ) (A : Fin (t+1) → Set V), A 0 = Set.univ ∧ A (Fin.last t) = ∅ ∧
    ∀ i : Fin t, Drop G d k (A i.castSucc) (A i.succ)

lemma drop_count [Finite V] {A B : Set V} (h : Drop G (2*r+2) k A B)
    (v : V) (hc : (marks G B '' allBall G (marks G B) r v).ncard ≤ k * 4 ^ k + 1) :
    (marks G A '' allBall G (marks G B) r v).ncard ≤ k * 4 ^ k + 1 := by
  let X := allBall G (marks G B) r v
  by_cases ht : ∀ x ∈ X, ∀ y ∈ X, marks G B x = marks G B y → marks G A x = marks G A y
  · exact (count_by X (marks G A) (marks G B) (marks G B '' X)
      (fun x hx => ⟨x, hx, rfl⟩) ht).trans hc
  push Not at ht
  obtain ⟨x, hx, y, hy, he, hn⟩ := ht
  rw [Ne, marks_eq] at hn
  push Not at hn
  obtain ⟨z, hz, hne⟩ := hn
  have hz' : z ∈ A \ B := ⟨hz, fun hb => hne (marks_eq.mp he z hb)⟩
  obtain ⟨H, hf, hp, hw⟩ := h.2 z hz'
  have hvz : Within H (1+r) z v := by
    rcases entry_separates hp he hne with h1 | h1
    · exact within_trans h1 (within_symm (hx H hp))
    · exact within_trans h1 (within_symm (hy H hp))
  have sub : X ⊆ ball H (2*r+1) z := by
    intro w hW
    exact within_mono_radius (by omega) (within_trans hvz (hW H hp))
  exact (ncard_le_ncard (Set.image_mono sub)).trans
    ((marks_on_ball (r := 2*r+1) hf hw).trans (Nat.le_succ _))

lemma allBall_finer {P Q : V → V} (hp : Finer P Q) (v : V) :
    allBall G P r v ⊆ allBall G Q r v :=
  fun _ hw H hh => hw H (hh.finer hp)

theorem partition_of_order [Finite V] (h : OrderBound G (2*r+2) k) :
    PartitionBound G r (k * 4 ^ k + 1) := by
  obtain ⟨t, A, h0, hlast, hs⟩ := h
  have hc : ∀ i, ∀ v,
      (marks G (A i) '' allBall G (marks G (A i)) r v).ncard ≤ k * 4 ^ k + 1 := by
    intro i
    induction i using Fin.reverseInduction with
    | last =>
      intro v
      rw [hlast]
      have hsub : marks G ∅ '' allBall G (marks G ∅) r v ⊆ {marks G ∅ v} := by
        rintro _ ⟨x, _, rfl⟩
        exact marks_empty _ _ _
      exact (ncard_le_ncard hsub).trans (by simp)
    | cast i ih =>
      intro v
      have sub := allBall_finer (G := G) (r := r) (marks_finer (G := G) (hs i).1) v
      exact (ncard_le_ncard (Set.image_mono sub)).trans (drop_count (hs i) v (ih v))
  refine ⟨t, fun i => marks G (A i), ?_, ?_, ?_⟩
  · simpa only [h0] using (marks_inj (G := G))
  · simpa only [hlast] using marks_empty G
  · exact fun i => ⟨marks_finer (hs i).1, fun v => drop_count (hs i) v (hc i.succ v)⟩

theorem merge_of_order [Finite V] [LinearOrder V]
    (h : OrderBound G (2*(3*r+1)+2) k) :
    HasMergeWidth G r ((k * 4 ^ k + 1) * 2 ^ (k * 4 ^ k + 1)) :=
  merge_of_partition (partition_of_order h)
end Marks

-- This condition is equivalent, at class level, to excluding a fixed biclique.
-- If the two sets overlap, choose disjoint halves before using biclique exclusion.
def SparseAt (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ A B : Set V, t ≤ A.ncard → t ≤ B.ncard →
    ∃ x ∈ A, ∃ y ∈ B, x ≠ y ∧ ¬ G.Adj x y

def NoBiclique (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ A B : Set V, t ≤ A.ncard → t ≤ B.ncard → Disjoint A B →
    ∃ x ∈ A, ∃ y ∈ B, ¬ G.Adj x y

lemma sparse_of_noBiclique [Finite V] {t : ℕ} (h : NoBiclique G t) : SparseAt G (2*t) := by
  intro A B ha hb
  obtain ⟨C, hc, hc'⟩ := Set.exists_subset_card_eq (show t ≤ A.ncard by omega)
  have hb' : t ≤ (B \ C).ncard := by
    have := Set.ncard_le_ncard_sdiff_add_ncard B C
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := h C (B \ C) hc'.ge hb' Set.disjoint_sdiff_right
  exact ⟨x, hc hx, y, hy.1, fun e => hy.2 (e ▸ hx), hxy⟩

lemma size_union {α β : Type} [Finite α] (A : Set α) (f : α → Set β) {b : ℕ}
    (h : ∀ x ∈ A, (f x).ncard ≤ b) : (⋃ x ∈ A, f x).ncard ≤ A.ncard * b := by
  classical
  let F := (toFinite A).toFinset
  have hf : ∀ x, x ∈ F ↔ x ∈ A := fun x => (toFinite A).mem_toFinset
  calc
    _ = (⋃ x ∈ F, f x).ncard := by simp [hf]
    _ ≤ ∑ x ∈ F, (f x).ncard := F.set_ncard_biUnion_le f
    _ ≤ ∑ _x ∈ F, b := Finset.sum_le_sum fun x hx => h x ((hf x).mp hx)
    _ = _ := by rw [Set.ncard_eq_toFinset_card A (toFinite A)]; simp [F]

def cut (G : SimpleGraph V) (D : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∉ D ∧ y ∉ D
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma cut_le (G : SimpleGraph V) (D : Set V) : cut G D ≤ G := fun _ _ h => h.1

lemma cut_anti (G : SimpleGraph V) {D E : Set V} (h : D ⊆ E) :
    cut G E ≤ cut G D :=
  fun _ _ e => ⟨e.1, fun hd => e.2.1 (h hd), fun hd => e.2.2 (h hd)⟩

lemma within_sim {J : SimpleGraph V} {n : ℕ}
    (hs : ∀ x y, J.Adj x y → Within H n x y) {x y : V} (h : Within J r x y) :
    Within H (n*r) x y := by
  have aux : ∀ a b, ∀ p : J.Walk a b, Within H (n * p.length) a b := by
    intro a b p
    induction p with
    | nil => exact ⟨.nil, Nat.zero_le _⟩
    | cons e p ih =>
      rw [SimpleGraph.Walk.length_cons, Nat.mul_succ, Nat.add_comm]
      exact within_trans (hs _ _ e) ih
  obtain ⟨p, hp⟩ := h
  exact within_mono_radius (Nat.mul_le_mul_left _ hp) (aux x y p)

-- For a fixed target part, there are few rows with a sparse flipped
-- neighborhood into it unless the entire target is small.
lemma exception_set [Finite V] {t : ℕ} (hg : SparseAt G t)
    (P : V → V) (b : V → V → Bool) (hf : ∀ x y, x ≠ y →
      (H.Adj x y ↔ if b (P x) (P y) then ¬ G.Adj x y else G.Adj x y))
    (j : V) : ∃ D : Set V, D.ncard ≤ t*t+t ∧
      ∀ x y, x ∉ D → y ∉ D → P y = j → b (P x) j = true →
        t ≤ {z | P z = j ∧ H.Adj x z}.ncard := by
  let B := {z | P z = j}
  by_cases hB : B.ncard ≤ t*t+t
  · exact ⟨B, hB, fun _ _ _ hy he _ => (hy he).elim⟩
  let F := fun x => {z | P z = j ∧ H.Adj x z}
  let D := {x | b (P x) j = true ∧ (F x).ncard < t}
  refine ⟨D, ?_, fun x _ hx _ _ he => le_of_not_gt fun h => hx ⟨he, h⟩⟩
  suffices hD : D.ncard < t by omega
  by_contra! hd
  obtain ⟨A, ha, he⟩ := Set.exists_subset_card_eq hd
  let U := ⋃ x ∈ A, F x
  have hu : U.ncard ≤ t*t := by
    simpa only [he] using size_union A F (b := t) (fun x hx => (ha hx).2.le)
  have hc : t ≤ (B \ U).ncard := by
    have := ncard_le_ncard_sdiff_add_ncard B U
    omega
  obtain ⟨x, hx, y, hy, hne, hn⟩ := hg A (B \ U) he.ge hc
  have hpy : P y = j := hy.1
  have hxy : H.Adj x y := by
    rw [hf x y hne, hpy, (ha hx).1, if_pos rfl]
    exact hn
  exact hy.2 (mem_biUnion hx ⟨hpy, hxy⟩)

-- A deletion simulation of flips, following the approach of Drabik et al.,
-- Flips and Merge-Width in Sparse Graphs, arXiv:2602.12926, Lemma 1.1.
theorem sparse_simulation [Finite V] {t : ℕ} (hg : SparseAt G t) (hf : IsFlip G H k) :
    ∃ D : Set V, D.ncard ≤ k*(t*t+t) ∧
      ∀ x y, (cut G D).Adj x y → Within H 3 x y := by
  obtain ⟨P, b, hP, hb⟩ := hf
  choose E hE he using exception_set hg P b hb
  let D := ⋃ j ∈ Set.range P, E j
  have hd : D.ncard ≤ k*(t*t+t) :=
    (size_union _ E (fun j _ => hE j)).trans (Nat.mul_le_mul_right _ hP)
  refine ⟨D, hd, ?_⟩
  have many : ∀ a c, (cut G D).Adj a c → ¬ H.Adj a c →
      t ≤ {z | P z = P c ∧ H.Adj a z}.ncard := by
    intro a c ha hn
    have h1 : a ∉ E (P c) := fun hx => ha.2.1 (mem_biUnion (mem_range_self c) hx)
    have h2 : c ∉ E (P c) := fun hx => ha.2.2 (mem_biUnion (mem_range_self c) hx)
    apply he (P c) a c h1 h2 rfl
    by_contra hne
    exact hn ((hb a c ha.ne).mpr (by rw [if_neg hne]; exact ha.1))
  intro x y hxy
  by_cases hh : H.Adj x y
  · exact within_mono_radius (by decide) (direct hh)
  obtain ⟨v, ⟨hv, hxv⟩, u, ⟨hu, hyu⟩, hne, hn⟩ :=
    hg _ _ (many x y hxy hh) (many y x hxy.symm (fun h => hh h.symm))
  have hfxy : b (P x) (P y) = true := by
    by_contra he'
    exact hh ((hb _ _ hxy.ne).mpr (by rw [if_neg he']; exact hxy.1))
  have huv : H.Adj u v := by
    rw [hb u v hne.symm, hu, hv, if_pos hfxy]
    exact fun e => hn e.symm
  exact three (direct hxv) (direct huv.symm) (direct hyu.symm)

lemma cut_end {D : Set V} {x y : V} (h : Within (cut G D) r x y) (hne : x ≠ y) :
    y ∉ D := by
  obtain ⟨p, _⟩ := within_symm h
  cases p with
  | nil => exact (hne rfl).elim
  | cons e _ => exact e.2.1

def Separators (G : SimpleGraph V) (r b : ℕ) : Prop :=
  ∀ S : Set V, S.Nonempty → ∃ x ∈ S, ∃ D : Set V, x ∉ D ∧ D.ncard ≤ b ∧
    ∀ y ∈ S, Within (cut G D) r x y → x = y

lemma separators_of_simulation [Nonempty V] [Finite V] {b : ℕ}
    (hw : HasFlipWidth G (3*r) k)
    (hc : ∀ H, IsFlip G H k → ∃ D : Set V, D.ncard ≤ b ∧
      ∀ x y, (cut G D).Adj x y → Within H 3 x y) :
    Separators G r (2*b+1) := by
  intro S hs
  by_cases hsize : S.ncard ≤ b+1
  · obtain ⟨x, hx⟩ := hs
    refine ⟨x, hx, S \ {x}, by simp, (ncard_sdiff_singleton_le _ _).trans (by omega), ?_⟩
    intro y hy hr
    by_contra hne
    exact cut_end hr hne ⟨hy, Ne.symm hne⟩
  obtain ⟨H, hH, hN⟩ := marked_flip hw S (Nat.succ_pos b) (lt_of_not_ge hsize)
  obtain ⟨D, hd, he⟩ := hc H hH
  have hns : ¬ S ∩ {x | (S ∩ ball H (3*r) x).ncard ≤ b+1} ⊆ D := by
    intro h
    have := (ncard_le_ncard h).trans hd
    exact (not_lt_of_ge (this.trans (Nat.le_succ b))) hN
  obtain ⟨x, ⟨hx, hbx⟩, hxd⟩ := Set.not_subset.mp hns
  let T := S ∩ ball H (3*r) x
  change T.ncard ≤ b + 1 at hbx
  refine ⟨x, hx, D ∪ (T \ {x}), by simp [hxd], ?_, ?_⟩
  · exact (ncard_union_le _ _).trans
      ((Nat.add_le_add hd ((ncard_sdiff_singleton_le T x).trans hbx)).trans (by omega))
  · intro y hy h
    by_contra hne
    have h' : Within (cut G D) r x y := within_mono_graph (cut_anti _ subset_union_left) h
    have hyn : y ∈ T := ⟨hy, within_sim he h'⟩
    exact cut_end h hne (Or.inr ⟨hyn, Ne.symm hne⟩)

def GoodPriority (G : SimpleGraph V) (r b : ℕ) (f : V → ℕ) (S : Set V) : Prop :=
  Set.InjOn f S ∧ ∀ x ∈ S, ∃ D : Set V, x ∉ D ∧ D.ncard ≤ b ∧
    ∀ y ∈ S, f x ≤ f y → Within (cut G D) r x y → x = y

lemma choose_priority [Finite V] {b : ℕ} (h : Separators G r b) (S : Set V) :
    ∃ f : V → ℕ, GoodPriority G r b f S := by
  classical
  suffices ∀ n : ℕ, ∀ U : Set V, U.ncard = n → ∃ f, GoodPriority G r b f U from
    this _ S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hu
    rcases Set.eq_empty_or_nonempty U with h0 | hn
    · subst U
      exact ⟨fun _ => 0, Set.injOn_empty _, by simp⟩
    obtain ⟨a, ha, D, hD, hc, hs⟩ := h U hn
    let T := U \ {a}
    have ht : T.ncard < n := hu ▸ Set.ncard_sdiff_singleton_lt_of_mem ha
    obtain ⟨f, hf, hsep⟩ := ih _ ht T rfl
    let g := fun x => if x = a then 0 else f x + 1
    refine ⟨g, ?_, ?_⟩
    · intro x hx y hy he
      by_cases hxa : x = a
      · by_cases hya : y = a
        · exact hxa.trans hya.symm
        · simp [g, hxa, hya] at he
      by_cases hya : y = a
      · simp [g, hxa, hya] at he
      exact hf ⟨hx, hxa⟩ ⟨hy, hya⟩ (by simpa [g, hxa, hya] using he)
    · intro x hx
      by_cases hxa : x = a
      · subst x
        exact ⟨D, hD, hc, fun y hy _ => hs y hy⟩
      obtain ⟨E, he, hec, he'⟩ := hsep x ⟨hx, hxa⟩
      refine ⟨E, he, hec, ?_⟩
      intro y hy hge
      by_cases hya : y = a
      · simp [g, hxa, hya] at hge
      exact he' y ⟨hy, hya⟩ (by simpa [g, hxa, hya] using hge)

def weakSet (G : SimpleGraph V) (f : V → ℕ) (r : ℕ) (x : V) : Set V :=
  {y | f x ≤ f y ∧ Within (cut G {z | f y < f z}) r x y}

-- Either a walk avoids the separator or some separator vertex begins a
-- shorter suffix. The suffix still uses only edges of the starting graph.
lemma walk_suffix {J : SimpleGraph V} (hle : J ≤ G) (D : Set V) :
    ∀ {x y : V} (p : J.Walk x y), x ∉ D →
      Within (cut G D) p.length x y ∨ ∃ z ∈ D, Within J (p.length - 1) z y
  | _, _, .nil, _ => Or.inl ⟨.nil, le_rfl⟩
  | x, y, .cons (v := v) e p, hx => by
    by_cases hv : v ∈ D
    · exact Or.inr ⟨v, hv, p, by simp⟩
    rcases walk_suffix hle D p hv with ⟨q, hq⟩ | ⟨z, hz, hw⟩
    · exact Or.inl ⟨.cons ⟨hle e, hx, hv⟩ q, Nat.succ_le_succ hq⟩
    · exact Or.inr ⟨z, hz, within_mono_radius (by simp) hw⟩

lemma weak_count [Finite V] {f : V → ℕ} {b : ℕ}
    (h : GoodPriority G r b f Set.univ) (i : ℕ) (hi : i ≤ r) (x : V) :
    (weakSet G f i x).ncard ≤ (b+1)^i := by
  induction i generalizing x with
  | zero =>
    have hs : weakSet G f 0 x ⊆ {x} := by
      rintro y ⟨_, p, hp⟩
      exact (SimpleGraph.Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hp)).symm
    exact (ncard_le_ncard hs).trans (by simp)
  | succ i ih =>
    obtain ⟨D, hx, hd, he⟩ := h.2 x trivial
    have hs : weakSet G f (i+1) x ⊆ insert x (⋃ z ∈ D, weakSet G f i z) := by
      rintro y ⟨hxy, p, hp⟩
      rcases walk_suffix (cut_le _ _) D p hx with ha | ⟨z, hz, hw⟩
      · exact Or.inl (he y trivial hxy (within_mono_radius (hp.trans hi) ha)).symm
      · right
        have hzy : f z ≤ f y := by
          by_cases hz' : y = z
          · rw [hz']
          exact le_of_not_gt (fun hh => cut_end (within_symm hw) hz' hh)
        exact mem_biUnion hz ⟨hzy, within_mono_radius (by omega) hw⟩
    have hsum := size_union D (weakSet G f i) (fun z _ => ih (by omega) z)
    refine (ncard_le_ncard hs).trans ((ncard_insert_le _ _).trans ?_)
    rw [pow_succ', Nat.succ_mul]
    exact Nat.add_le_add (hsum.trans (Nat.mul_le_mul_right _ hd)) (Nat.one_le_pow _ _ (by omega))

section SparseOrder
variable [Nonempty V]

lemma eq_of_mark {A : Set V} {x y : V} (hx : x ∈ A)
    (h : marks G A x = marks G A y) : x = y :=
  ((entry_eq.mp (marks_eq.mp h x hx)).1.mp rfl).symm

lemma cut_compatible (G : SimpleGraph V) (A : Set V) :
    Compatible G (marks G A) (cut G A) := by
  classical
  let b := fun i j => ∃ x ∈ A, ∃ y, marks G A x = i ∧ marks G A y = j ∧ G.Adj x y
  have hh : ∀ x y, b (marks G A x) (marks G A y) ↔ x ∈ A ∧ G.Adj x y := by
    intro x y
    constructor
    · rintro ⟨u, hu, v, he, hv, hg⟩
      have hux := eq_of_mark hu he
      subst u
      exact ⟨hu, ((entry_eq.mp (marks_eq.mp hv x hu)).2.mp hg.symm).symm⟩
    · exact fun ⟨hx, hxy⟩ => ⟨x, hx, y, rfl, rfl, hxy⟩
  refine ⟨fun i j => decide (b i j ∨ b j i), ?_⟩
  intro x y _
  simp only [decide_eq_true_eq, hh, G.adj_comm y x]
  change (G.Adj x y ∧ x ∉ A ∧ y ∉ A) ↔ _
  split <;> tauto

omit [Nonempty V] in
lemma weak_controls_entry {f : V → ℕ} {v w z : V} {i : ℕ} (hv : f v ≤ i)
    (hw : Within (cut G {x | i < f x}) r v w) (hz : i ≤ f z)
    (he : w = z ∨ G.Adj w z) : z ∈ weakSet G f (r+1) v := by
  have hw' : f w ≤ i := by
    by_cases h : v = w
    · exact h ▸ hv
    · exact le_of_not_gt fun hh => cut_end hw h hh
  have hsub : {x | f z < f x} ⊆ {x | i < f x} := fun _ h => hz.trans_lt h
  have hh := within_mono_graph (cut_anti G hsub) hw
  refine ⟨hv.trans hz, ?_⟩
  rcases he with h | h
  · subst w
    exact within_mono_radius (Nat.le_succ r) hh
  · exact within_append_edge hh ⟨h, not_lt.mpr (hw'.trans hz), lt_irrefl (f z)⟩

lemma weak_controls_ball [Finite V] {f : V → ℕ} {b : ℕ}
    (hp : GoodPriority G (r+1) b f univ) (i : ℕ) (v : V) :
    (marks G {x | i ≤ f x} '' allBall G (marks G {x | i < f x}) r v).ncard ≤
      4 ^ ((b+1)^(r+1)) := by
  classical
  let T := weakSet G f (r+1) v
  let A := {x | i ≤ f x}
  let B := {x | i < f x}
  let X := allBall G (marks G B) r v
  let g := fun x (z : T) => entry G x z.1
  have sub : X ⊆ ball (cut G B) r v := fun _ h => h _ (cut_compatible G B)
  have hc : (univ : Set (T → Bool × Bool)).ncard ≤ 4 ^ ((b+1)^(r+1)) := by
    let _ := Fintype.ofFinite T
    have ht : Fintype.card T = T.ncard := by simp [Set.ncard]
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ht]
    have ht' : T.ncard ≤ (b+1)^(r+1) := weak_count hp _ le_rfl v
    norm_num
    exact Nat.pow_le_pow_right (by decide) ht'
  refine (count_by X (marks G A) g Set.univ (fun _ _ => trivial) ?_).trans hc
  intro x hx y hy heq
  by_cases hv : i < f v
  · have h1 : v = x := by
      by_contra h
      exact cut_end (within_symm (sub hx)) (Ne.symm h) hv
    have h2 : v = y := by
      by_contra h
      exact cut_end (within_symm (sub hy)) (Ne.symm h) hv
    rw [← h1, ← h2]
  apply marks_eq.mpr
  intro z hz
  by_cases ht : z ∈ T
  · exact congrFun heq ⟨z, ht⟩
  have hn : ∀ w ∈ X, ¬ (w = z ∨ G.Adj w z) := fun w hw h =>
    ht (weak_controls_entry (le_of_not_gt hv) (sub hw) hz h)
  have hnx := hn x hx
  have hny := hn y hy
  exact entry_eq.mpr (by tauto)

lemma partition_of_separators [Finite V] {b : ℕ} (h : Separators G (r+1) b) :
    PartitionBound G r (4 ^ ((b+1)^(r+1))) := by
  obtain ⟨f, hp⟩ := choose_priority h univ
  obtain ⟨u, _, hu⟩ := Set.exists_max_image (univ : Set V) f (Set.toFinite _) univ_nonempty
  let t := f u + 1
  let A := fun j : Fin (t+1) => {x | j.val ≤ f x}
  have h0 : A 0 = univ := by ext; simp [A]
  have ht : A (Fin.last t) = ∅ := by
    ext x
    simp [A, t, hu x trivial]
  refine ⟨t, fun i => marks G (A i), ?_, ?_, ?_⟩
  · simpa only [h0] using (marks_inj (G := G))
  · simpa only [ht] using marks_empty G
  · intro i
    exact ⟨marks_finer (fun _ hx => Nat.le_of_succ_le hx),
      fun v => weak_controls_ball hp i.val v⟩

theorem sparse_partition [Finite V] {t : ℕ} (hs : SparseAt G t)
    (hf : HasFlipWidth G (3*(r+1)) k) :
    PartitionBound G r (4 ^ ((2*(k*(t*t+t))+1+1)^(r+1))) :=
  partition_of_separators (separators_of_simulation hf (fun _ h => sparse_simulation hs h))

def sparseCost (r t k : ℕ) := 4 ^ ((2*(k*(t*t+t))+1+1)^(3*r+1+1))

theorem sparse_merge [Finite V] [LinearOrder V] {t : ℕ} (hs : NoBiclique G t)
    (hf : HasFlipWidth G (3*(3*r+1+1)) k) :
    HasMergeWidth G r (sparseCost r (2*t) k * 2 ^ sparseCost r (2*t) k) :=
  merge_of_partition (sparse_partition (sparse_of_noBiclique hs) hf)

end SparseOrder

lemma compatible_symm {P : V → V} (h : Compatible G P H) : Compatible H P G := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, ?_⟩
  intro x y hne
  rw [hb _ _ hne]
  cases hxy : b (P x) (P y) <;> simp

lemma compatible_trans {P : V → V} {J : SimpleGraph V}
    (h1 : Compatible G P H) (h2 : Compatible H P J) : Compatible G P J := by
  obtain ⟨b, hb⟩ := h1
  obtain ⟨c, hc⟩ := h2
  refine ⟨fun x y => xor (b x y) (c x y), ?_⟩
  intro x y hne
  simp only [hc _ _ hne, hb _ _ hne]
  rcases Bool.eq_false_or_eq_true (b (P x) (P y)) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (c (P x) (P y)) with h2 | h2 <;> simp [h1, h2]

section Flips
variable [Nonempty V] [Finite V]

noncomputable def combine (P Q : V → V) := code fun x => (P x, Q x)

omit [Finite V] in
lemma combine_eq {P Q : V → V} {x y : V} :
    combine P Q x = combine P Q y ↔ P x = P y ∧ Q x = Q y := by
  unfold combine
  rw [code_eq, Prod.mk.injEq]

omit [Finite V] in
lemma combine_left (P Q : V → V) : Finer (combine P Q) P :=
  fun _ _ h => (combine_eq.mp h).1

omit [Finite V] in
lemma combine_right (P Q : V → V) : Finer (combine P Q) Q :=
  fun _ _ h => (combine_eq.mp h).2

lemma combine_count (P Q : V → V) (U : Set V) :
    (combine P Q '' U).ncard ≤ (Set.range P).ncard * (Q '' U).ncard := by
  rw [← Set.ncard_prod]
  exact count_by U (combine P Q) (fun x => (P x, Q x)) _
    (fun x hx => ⟨Set.mem_range_self _, ⟨x, hx, rfl⟩⟩)
    (fun _ _ _ _ h => code_eq.mpr h)

omit [Nonempty V] [Finite V] in
lemma flip_symm (h : IsFlip G H k) : IsFlip H G k := by
  obtain ⟨P, b, hp, hb⟩ := h
  obtain ⟨c, hc⟩ := compatible_symm (G := G) (P := P) (H := H) ⟨b, hb⟩
  exact ⟨P, c, hp, hc⟩

lemma flip_trans {J : SimpleGraph V} {d : ℕ}
    (h : IsFlip G H d) (h' : IsFlip H J k) : IsFlip G J (d*k) := by
  obtain ⟨P, b, hp, hb⟩ := h
  obtain ⟨Q, c, hq, hc⟩ := h'
  have h1 : Compatible G P H := ⟨b, hb⟩
  have h2 : Compatible H Q J := ⟨c, hc⟩
  obtain ⟨e, he⟩ := compatible_trans (h1.finer (combine_left P Q))
    (h2.finer (combine_right P Q))
  refine ⟨combine P Q, e, ?_, he⟩
  simpa only [Set.image_univ] using (combine_count P Q univ).trans
    (Nat.mul_le_mul hp (by simpa using hq : (Q '' univ).ncard ≤ k))

lemma flip_game {d : ℕ} (h : IsFlip G H d) (hf : HasFlipWidth G r k) :
    HasFlipWidth H r (d*k) := by
  have liftWin : ∀ t (J : SimpleGraph V) v, WinsIn G r k t J v → WinsIn H r (d*k) t J v := by
    intro t
    induction t with
    | zero => exact fun _ _ h0 => False.elim h0
    | succ t ih =>
      rintro J v ⟨N, hn, hw⟩
      exact ⟨N, flip_trans (flip_symm h) hn, fun w hreach =>
        (hw w hreach).imp_right (ih _ _)⟩
  have longer : ∀ m n, m ≤ n → ∀ J v, WinsIn G r k m J v → WinsIn G r k n J v := by
    intro m
    induction m with
    | zero => exact fun _ _ _ _ h0 => False.elim h0
    | succ m ih =>
      intro n hmn J v hw
      cases n with
      | zero => omega
      | succ n =>
        obtain ⟨N, hn, hn'⟩ := hw
        exact ⟨N, hn, fun w hreach =>
          (hn' w hreach).imp_right (ih n (by omega) _ _)⟩
  have hpos := positive_width hf
  choose t ht using hf
  obtain ⟨u, _, hu⟩ := Set.exists_max_image (univ : Set V) t (Set.toFinite _) univ_nonempty
  have h0 : IsFlip H G (d*k) := by
    obtain ⟨P, b, hp, hb⟩ := flip_symm h
    exact ⟨P, b, hp.trans (Nat.le_mul_of_pos_right _ hpos), hb⟩
  intro v
  exact ⟨t u + 1, G, h0,
    fun w _ => Or.inr (liftWin _ _ _ (longer _ _ (hu w trivial) _ _ (ht w)))⟩

theorem partition_flip {d : ℕ} (hf : IsFlip G H d) (hm : PartitionBound H r k) :
    PartitionBound G r (d * k + d) := by
  obtain ⟨P, b, hp, hb⟩ := hf
  have hc : Compatible G P H := ⟨b, hb⟩
  obtain ⟨t, Q, hi, hlast, hs⟩ := hm
  let V0 := Classical.arbitrary V
  let L : Fin (t+1) → V → V := fun i => combine P (Q i)
  let M : Fin (t+1+1) → V → V := Fin.snoc L (fun _ => V0)
  have hm' : ∀ i, M i.castSucc = L i := fun i => Fin.snoc_castSucc _ _ _
  have hm'' : M (Fin.last (t+1)) = fun _ => V0 := Fin.snoc_last _ _
  refine ⟨t+1, M, ?_, ?_, ?_⟩
  · rw [show (0 : Fin (t+1+1)) = (0 : Fin (t+1)).castSucc from rfl, hm']
    exact fun x y h => hi ((combine_eq.mp h).2)
  · rw [hm'']
    exact fun _ _ => rfl
  intro i
  rw [hm']
  cases i using Fin.lastCases with
  | last =>
    rw [show (Fin.last t).succ = Fin.last (t+1) from rfl, hm'']
    refine ⟨fun _ _ _ => rfl, ?_⟩
    intro v
    refine le_trans (b := (Set.range P).ncard) ?_ (hp.trans (Nat.le_add_left _ _))
    exact count_by _ _ P (Set.range P) (fun x _ => Set.mem_range_self _)
      (fun x _ y _ he => combine_eq.mpr ⟨he, hlast x y⟩)
  | cast i =>
    rw [show i.castSucc.succ = i.succ.castSucc from rfl, hm']
    refine ⟨fun x y h => combine_eq.mpr ⟨(combine_eq.mp h).1, (hs i).1 x y (combine_eq.mp h).2⟩,
      ?_⟩
    intro v
    have sub : allBall G (L i.succ) r v ⊆ allBall H (Q i.succ) r v := by
      intro x hx J hj
      exact hx J (compatible_trans (hc.finer (combine_left _ _)) (hj.finer (combine_right _ _)))
    refine (combine_count P (Q i.castSucc) _).trans ?_
    exact (Nat.mul_le_mul hp ((Set.ncard_le_ncard (Set.image_mono sub)).trans
      ((hs i).2 v))).trans (Nat.le_add_right _ _)

def flipSparseCost (r t k d : ℕ) := d * sparseCost r (2*t) (d*k) + d

theorem flip_sparse_merge [LinearOrder V] {t d : ℕ} (h : IsFlip G H d)
    (hs : NoBiclique H t) (hf : HasFlipWidth G (3*(3*r+1+1)) k) :
    HasMergeWidth G r (flipSparseCost r t k d * 2 ^ flipSparseCost r t k d) :=
  merge_of_partition (partition_flip h
    (sparse_partition (sparse_of_noBiclique hs) (flip_game h hf)))

end Flips

section Traces
variable [Nonempty V] [Finite V]

lemma marks_small {A : Set V} (ha : A.ncard ≤ k) :
    (marks G A '' univ).ncard ≤ 4 ^ k := by
  classical
  let _ := Fintype.ofFinite A
  let g := fun (x : V) (z : A) => entry G x z.1
  refine le_trans (count_by univ (marks G A) g univ (fun _ _ => trivial)
    (fun _ _ _ _ he => code_eq.mpr he)) ?_
  have ht : Fintype.card A = A.ncard := by simp [Set.ncard]
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ht]
  norm_num
  exact Nat.pow_le_pow_right (by decide) ha

-- A single discarded coordinate only affects colors in a bounded set, even
-- when the two vertices and their neighbors have unbounded ordinary degrees.
theorem trace_step (h : HasFlipWidth G 2 k) {A : Set V} (ha : k < A.ncard) :
    ∃ x ∈ A, ∃ T : Set V, (marks G A '' T).ncard ≤ 2*(k*4^k) ∧
      ∀ u ∉ T, ∀ v ∉ T, marks G (A \ {x}) u = marks G (A \ {x}) v →
        marks G A u = marks G A v := by
  obtain ⟨x, hx, y, hy, hxy, H, hf, h1, h2, hd⟩ := local_pair h A ha
  let T := ball H 1 x ∪ ball H 1 y
  have hT : (marks G A '' T).ncard ≤ 2*(k*4^k) := by
    unfold T
    rw [image_union, two_mul]
    exact (ncard_union_le _ _).trans (Nat.add_le_add (marks_on_ball hf h1) (marks_on_ball hf h2))
  have hsame : ∀ u ∉ T, entry G u x = entry G u y := by
    intro u hu
    have hux : u ≠ x := by
      rintro rfl
      exact hu (Or.inl (center_mem _ _ _))
    have huy : u ≠ y := by
      rintro rfl
      exact hu (Or.inr (center_mem _ _ _))
    have symm : ∀ a b, entry G a b = entry G b a := by
      intro a b
      classical
      simp [entry, eq_comm (a := a) (b := b), G.adj_comm a b]
    rw [symm u x, symm u y]
    refine entry_eq.mpr ⟨iff_of_false hux.symm huy.symm, ?_⟩
    by_contra hne
    exact hu ((hd u ⟨hux.symm, huy.symm, hne⟩).imp direct direct)
  refine ⟨x, hx, T, hT, ?_⟩
  intro u hu v hv he
  apply marks_eq.mpr
  intro z hz
  by_cases hzx : z = x
  · subst z
    rw [hsame u hu, hsame v hv]
    exact marks_eq.mp he _ ⟨hy, Ne.symm hxy⟩
  exact marks_eq.mp he _ ⟨hz, hzx⟩

-- Linear neighborhood complexity with equality included in the type.
theorem linear_traces (h : HasFlipWidth G 2 k) (A : Set V) :
    (marks G A '' univ).ncard ≤ 2*(k*4^k)*A.ncard + 4^k := by
  suffices ∀ n : ℕ, ∀ S : Set V, S.ncard = n →
      (marks G S '' univ).ncard ≤ 2*(k*4^k)*n + 4^k from this _ A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hs
    by_cases hsmall : S.ncard ≤ k
    · exact (marks_small hsmall).trans (Nat.le_add_left _ _)
    obtain ⟨x, hx, T, hT, hno⟩ := trace_step h (lt_of_not_ge hsmall)
    have ht : (S \ {x}).ncard < n := hs ▸ Set.ncard_sdiff_singleton_lt_of_mem hx
    have hc : (marks G S '' Tᶜ).ncard ≤ (marks G (S \ {x}) '' univ).ncard :=
      count_by _ _ (marks G (S \ {x})) _ (fun u _ => ⟨u, trivial, rfl⟩) hno
    rw [← union_compl_self T, image_union]
    apply (ncard_union_le _ _).trans
    apply (Nat.add_le_add hT (hc.trans (ih _ ht _ rfl))).trans
    have hm := Nat.mul_le_mul_left (2*(k*4^k)) ht
    rw [Nat.mul_succ] at hm
    omega

end Traces

lemma merge_mono {j : ℕ} (h : HasMergeWidth G r k) (hk : k ≤ j) :
    HasMergeWidth G r j := by
  obtain ⟨t, P, R, hi, ht, hu, hs⟩ := h
  exact ⟨t, P, R, hi, ht, hu, fun i => ⟨(hs i).1, (hs i).2.1,
    fun v => ((hs i).2.2 v).trans hk⟩⟩

lemma merge_zero [Nonempty V] [Finite V] (G : SimpleGraph V) : HasMergeWidth G 0 1 := by
  let u := Classical.arbitrary V
  let P : Fin 2 → V → V := fun i v => if i = 0 then v else u
  refine ⟨1, P, fun _ => ⊤, by simp [P, Function.Injective], ?_, ?_, ?_⟩
  · intro v w
    simp [P]
  · intro i
    exact ⟨fun _ _ => false, fun _ _ h nh => (nh h).elim⟩
  intro i
  refine ⟨le_rfl, ?_, ?_⟩
  · intro v w _
    simp [P]
  intro v
  have sub : {w | Within (⊤ : SimpleGraph V) 0 v w} ⊆ {v} := by
    rintro w ⟨p, hp⟩
    exact (SimpleGraph.Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hp)).symm
  exact (ncard_image_le (toFinite _)).trans ((ncard_le_ncard sub).trans (by simp))

-- Testing just one graph in each sequence suffices. All its i-flips
-- must contain a biclique of order i on both sides.
def DenseTest : Prop :=
  ∀ (f : ℕ → ℕ) (r : ℕ), 0 < r →
    ∀ (n : ℕ → ℕ) (F : (i : ℕ) → SimpleGraph (Fin (n i + 1))),
      (∀ i s, HasFlipWidth (F i) s (f s)) →
      (∀ i H, IsFlip (F i) H i → ¬ NoBiclique H i) →
      ∃ i, HasMergeWidth (F i) r i


section Packing

def changes (G : SimpleGraph V) (x y : V) : Set V :=
  {z | entry G x z ≠ entry G y z}

lemma changes_comm (G : SimpleGraph V) (x y : V) : changes G x y = changes G y x := by
  ext
  exact ne_comm

def Packed (G : SimpleGraph V) (P : V → V) (m : ℕ) (D : Set V) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x ≠ y → m < (P '' changes G x y).ncard

def Covers (G : SimpleGraph V) (P : V → V) (m : ℕ) (D : Set V) : Prop :=
  ∀ x, ∃ y ∈ D, (P '' changes G x y).ncard ≤ m

variable [Nonempty V] [Finite V]

lemma packed_finer {P Q : V → V} {m : ℕ} {D : Set V}
    (hp : Finer P Q) (hd : Packed G Q m D) : Packed G P m D := by
  intro x hx y hy hne
  exact (hd x hx y hy hne).trans_le
    (count_by _ _ P _ (fun z hz => ⟨z, hz, rfl⟩) (fun z _ w _ => hp z w))

omit [Nonempty V] in
lemma extend_packing {P : V → V} {m : ℕ} {D : Set V} (hd : Packed G P m D) :
    ∃ E, D ⊆ E ∧ Packed G P m E ∧ Covers G P m E := by
  classical
  let T := {E : Set V | D ⊆ E ∧ Packed G P m E}
  obtain ⟨E, ⟨hde, he⟩, hmax⟩ :=
    Set.exists_max_image T Set.ncard (Set.toFinite _) ⟨D, Set.Subset.refl _, hd⟩
  refine ⟨E, hde, he, ?_⟩
  intro x
  by_contra! h
  have hx : x ∉ E := by
    intro hx
    have hh := h x hx
    rw [show changes G x x = ∅ by ext; simp [changes], image_empty, ncard_empty] at hh
    omega
  have hi : Packed G P m (insert x E) := by
    rintro a (rfl | ha) b (rfl | hb) hne
    · exact (hne rfl).elim
    · exact h b hb
    · rw [changes_comm]
      exact h a ha
    · exact he a ha b hb hne
  have hm := hmax (insert x E) ⟨hde.trans (Set.subset_insert _ _), hi⟩
  rw [ncard_insert_of_notMem hx] at hm
  omega

-- Nets can be nested in the same direction as the partitions.
theorem nested_packing {t : ℕ} (P : Fin (t+1) → V → V)
    (h : ∀ i : Fin t, Finer (P i.castSucc) (P i.succ)) (G : SimpleGraph V) (m : ℕ) :
    ∃ D : Fin (t+1) → Set V, (∀ i, Packed G (P i) m (D i) ∧ Covers G (P i) m (D i)) ∧
      ∀ i : Fin t, D i.succ ⊆ D i.castSucc := by
  induction t with
  | zero =>
    obtain ⟨E, _, hp, hc⟩ := extend_packing
      (show Packed G (P 0) m ∅ from by simp [Packed])
    refine ⟨fun _ => E, ?_, fun i => Fin.elim0 i⟩
    intro i
    rw [show i = 0 by omega]
    exact ⟨hp, hc⟩
  | succ t ih =>
    obtain ⟨D, hd, hn⟩ := ih (fun i => P i.succ) (fun i => h i.succ)
    obtain ⟨E, hde, hp, hc⟩ := extend_packing (packed_finer (h 0) (hd 0).1)
    refine ⟨Fin.cons E D, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using And.intro hp hc
      | succ i => simpa using hd i
    intro i
    cases i using Fin.cases with
    | zero => simpa using hde
    | succ i =>
      rw [show i.succ.castSucc = i.castSucc.succ from rfl]
      simpa using hn i

-- Packing forces distinct colors in every ball meeting few P-parts.
omit [Nonempty V] in
lemma packing_light {P : V → V} {m : ℕ} {D : Set V} {v : V}
    (hp : Packed G P m D) (hf : IsFlip G H k)
    (hw : (P '' ball H (r+1) v).ncard ≤ m) :
    (D ∩ ball H r v).ncard ≤ k := by
  obtain ⟨Q, b, hq, hb⟩ := hf
  by_contra! hlarge
  obtain ⟨x, ⟨hx, hbx⟩, y, ⟨hy, hby⟩, hne, he⟩ :=
    Set.exists_ne_map_eq_of_ncard_lt_of_maps_to (hq.trans_lt hlarge)
      (fun a _ => Set.mem_range_self (f := Q) a)
  have hs : changes G x y ⊆ ball H (r+1) v := by
    intro z hz
    rcases entry_separates (G := G) (H := H) ⟨b, hb⟩ he hz with hxz | hyz
    · exact within_trans hbx (within_symm hxz)
    · exact within_trans hby (within_symm hyz)
  exact not_lt_of_ge ((ncard_le_ncard (image_mono hs)).trans hw) (hp x hx y hy hne)

end Packing

section Proxy
variable [Nonempty V] [Finite V] [LinearOrder V]

noncomputable def markedParts (G : SimpleGraph V) (P : V → V) (D : Set V) :=
  combine P (marks G D)

noncomputable def enriched (G : SimpleGraph V) (P : V → V) (D : Set V) :=
  let R := markedParts G P D
  combine R (marks G (samples R))

omit [Finite V] [LinearOrder V] in
lemma markedParts_finer {P Q : V → V} {D E : Set V} (hp : Finer P Q) (hd : E ⊆ D) :
    Finer (markedParts G P D) (markedParts G Q E) :=
  fun x y he => combine_eq.mpr ⟨hp x y (combine_eq.mp he).1,
    marks_finer hd x y (combine_eq.mp he).2⟩

omit [Finite V] in
lemma enriched_finer {P Q : V → V} {D E : Set V} (hp : Finer P Q) (hd : E ⊆ D) :
    Finer (enriched G P D) (enriched G Q E) :=
  markedParts_finer (markedParts_finer hp hd) (samples_nested (markedParts_finer hp hd))

omit [Finite V] in
lemma enriched_base (G : SimpleGraph V) (P : V → V) (D : Set V) :
    Finer (enriched G P D) P :=
  fun _ _ he => (combine_eq.mp (combine_eq.mp he).1).1

omit [Finite V] [LinearOrder V] [Nonempty V] in
lemma entry_symm (G : SimpleGraph V) (x y : V) : entry G x y = entry G y x := by
  classical
  simp [entry, eq_comm (a := x) (b := y), G.adj_comm x y]

-- A proxy from D is constant on each part of markedParts. Hence off the
-- exceptional P-parts the corresponding row agrees with its sample.
omit [LinearOrder V] [Finite V] in
lemma proxy_row {P : V → V} {D : Set V} {u d v w : V} (hd : d ∈ D)
    (he : markedParts G P D v = markedParts G P D w)
    (ht : P v ∉ P '' changes G u d) : entry G u v = entry G u w := by
  obtain ⟨hvw, hm⟩ := combine_eq.mp he
  have h1 : entry G u v = entry G d v := by
    by_contra hn
    exact ht ⟨v, hn, rfl⟩
  have h2 : entry G u w = entry G d w := by
    by_contra hn
    exact ht ⟨w, hn, hvw.symm⟩
  rw [h1, h2, entry_symm G d v, entry_symm G d w]
  exact marks_eq.mp hm d hd

lemma proxy_compare {P : V → V} {D : Set V} {u x v y d e : V}
    (hu : enriched G P D u = enriched G P D x)
    (hv : enriched G P D v = enriched G P D y)
    (hd : d ∈ D) (he : e ∈ D)
    (ht : P v ∉ P '' changes G u d) (hs : P v ∉ P '' changes G x e) :
    entry G u v = entry G x y := by
  obtain ⟨w, hw, hw'⟩ := sample_exists (markedParts G P D) v
  have h1 := proxy_row hd hw'.symm ht
  have h2 := proxy_row he hw'.symm hs
  rw [h1]
  exact (marks_eq.mp (combine_eq.mp hu).2 w hw).trans (h2.symm.trans
    (proxy_row he (combine_eq.mp hv).1 hs))

-- A symmetric flip obtained by looking up the original adjacency of
-- one fixed representative per refined part.
theorem proxy_flip {P : V → V} {D : Set V} {m : ℕ} (hc : Covers G P m D) :
    ∃ J, Compatible G (enriched G P D) J ∧
      ∀ u, (P '' {v | J.Adj u v}).ncard ≤ 2*m := by
  classical
  let Q := enriched G P D
  let a := Function.invFun Q
  have ha : ∀ u, Q u = Q (a (Q u)) := fun u => (Function.invFun_eq ⟨u, rfl⟩).symm
  let b := fun i j => decide (G.Adj (a i) (a j))
  have hb : ∀ i j, b i j = b j i := by
    intro i j
    simp only [b, G.adj_comm (a i) (a j)]
  let J := flipGraph G Q b hb
  refine ⟨J, ⟨b, fun u v hne => and_iff_right hne⟩, ?_⟩
  intro u
  obtain ⟨d, hd, hd'⟩ := hc u
  obtain ⟨e, he, he'⟩ := hc (a (Q u))
  have sub : P '' {v | J.Adj u v} ⊆ P '' changes G u d ∪ P '' changes G (a (Q u)) e := by
    rintro _ ⟨v, hv, rfl⟩
    by_contra! hn
    have heq := proxy_compare (ha u) (ha v) hd he (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))
    have hadj := congrArg Prod.snd heq
    simp only [entry, decide_eq_decide] at hadj
    have hf := hv.2
    simp only [b, decide_eq_true_eq] at hf
    split at hf <;> tauto
  rw [two_mul]
  exact (ncard_le_ncard sub).trans ((ncard_union_le _ _).trans (Nat.add_le_add hd' he'))

end Proxy

section EnrichedControl
variable [Nonempty V] [Finite V]

lemma combine_local (P Q : V → V) (U : Set V) :
    (combine P Q '' U).ncard ≤ (P '' U).ncard * (Q '' U).ncard := by
  rw [← ncard_prod]
  exact count_by U (combine P Q) (fun x => (P x, Q x)) _
    (fun x hx => ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩) (fun _ _ _ _ h => code_eq.mpr h)

omit [Nonempty V] [Finite V] in
lemma flip_mono {d : ℕ} (h : IsFlip G H k) (hle : k ≤ d) : IsFlip G H d := by
  obtain ⟨P, b, hp, hb⟩ := h
  exact ⟨P, b, hp.trans hle, hb⟩

omit [Nonempty V] in
lemma ball_parts_mono {P : V → V} {v : V} {s : ℕ} (hs : s ≤ r)
    (h : (P '' ball H r v).ncard ≤ k) : (P '' ball H s v).ncard ≤ k :=
  (ncard_le_ncard (image_mono (show ball H s v ⊆ ball H r v from
    fun _ hw => within_mono_radius hs hw))).trans h

lemma markedParts_light {P : V → V} {D : Set V} {m : ℕ} {v : V}
    (hp : Packed G P m D) (hf : IsFlip G H k)
    (hw : (P '' ball H (r+2) v).ncard ≤ m) :
    (markedParts G P D '' ball H r v).ncard ≤ m * (k * 4 ^ k) :=
  (combine_local _ _ _).trans (Nat.mul_le_mul (ball_parts_mono (by omega) hw)
    (marks_on_ball hf (packing_light hp hf hw)))

def enrichCost (k m : ℕ) : ℕ :=
  let a := m * (k * 4 ^ k)
  a * ((k+a) * 4 ^ (k+a))

-- Refinement has bounded cost simultaneously on all sufficiently small balls,
-- without choosing their centers or their witnessing flips in advance.
lemma enriched_light [LinearOrder V] {P : V → V} {D : Set V} {m : ℕ} {v : V}
    (hp : Packed G P m D) (hf : IsFlip G H k)
    (hw : (P '' ball H (r+3) v).ncard ≤ m) :
    (enriched G P D '' ball H r v).ncard ≤ enrichCost k m := by
  let R := markedParts G P D
  let a := m * (k * 4 ^ k)
  have hr : (R '' ball H (r+1) v).ncard ≤ a := markedParts_light hp hf hw
  have hs : (samples R ∩ ball H (r+1) v).ncard ≤ k+a := by
    have hi : Set.InjOn R (samples R ∩ ball H (r+1) v) :=
      (samples_inj R).mono inter_subset_left
    rw [← hi.ncard_image]
    exact (ncard_le_ncard (image_mono inter_subset_right)).trans (hr.trans (Nat.le_add_left _ _))
  exact (combine_local _ _ _).trans (Nat.mul_le_mul (ball_parts_mono (Nat.le_succ r) hr)
    (marks_on_ball (flip_mono hf (Nat.le_add_right k a)) hs))

theorem enriched_sequence [LinearOrder V] {t : ℕ} (P : Fin (t+1) → V → V)
    (h : ∀ i : Fin t, Finer (P i.castSucc) (P i.succ)) (G : SimpleGraph V) (m : ℕ) :
    ∃ Q : Fin (t+1) → V → V,
      (∀ i, Finer (Q i) (P i)) ∧
      (∀ i : Fin t, Finer (Q i.castSucc) (Q i.succ)) ∧
      (∀ i, ∃ J, Compatible G (Q i) J ∧ ∀ u, (P i '' {v | J.Adj u v}).ncard ≤ 2*m) ∧
      ∀ i H k r v, IsFlip G H k → (P i '' ball H (r+3) v).ncard ≤ m →
        (Q i '' ball H r v).ncard ≤ enrichCost k m := by
  obtain ⟨D, hd, hn⟩ := nested_packing P h G m
  exact ⟨fun i => enriched G (P i) (D i), fun _ => enriched_base _ _ _,
    fun i => enriched_finer (h i) (hn i), fun i => proxy_flip (hd i).2,
    fun i _ _ _ _ hf hw => enriched_light (hd i).1 hf hw⟩

end EnrichedControl

section Composition

def Step (G : SimpleGraph V) (r k : ℕ) (P Q : V → V) : Prop :=
  Finer P Q ∧ ∀ v, (P '' allBall G Q r v).ncard ≤ k

def PathParts (G : SimpleGraph V) (r k : ℕ) (P Q : V → V) : Prop :=
  ∃ (t : ℕ) (A : Fin (t+1) → V → V), A 0 = P ∧ A (Fin.last t) = Q ∧
    ∀ i : Fin t, Step G r k (A i.castSucc) (A i.succ)

lemma PathParts.add {P Q R : V → V} (ha : PathParts G r k P Q) (hb : Step G r k Q R) :
    PathParts G r k P R := by
  obtain ⟨t, A, h0, ht, hs⟩ := ha
  let B : Fin (t+1+1) → V → V := Fin.snoc A R
  have hm : ∀ i, B i.castSucc = A i := fun i => Fin.snoc_castSucc _ _ _
  have hl : B (Fin.last (t+1)) = R := Fin.snoc_last _ _
  refine ⟨t+1, B, (hm 0).trans h0, hl, ?_⟩
  intro i
  rw [hm]
  cases i using Fin.lastCases with
  | last =>
    rw [show (Fin.last t).succ = Fin.last (t+1) from rfl, hl, ht]
    exact hb
  | cast i =>
    rw [show i.castSucc.succ = i.succ.castSucc from rfl, hm]
    exact hs i

lemma PathParts.join {P Q : V → V} {t : ℕ} {A : Fin (t+1) → V → V}
    (ha : PathParts G r k P Q) (h0 : Q = A 0)
    (hs : ∀ i : Fin t, Step G r k (A i.castSucc) (A i.succ)) :
    PathParts G r k P (A (Fin.last t)) := by
  induction t with
  | zero =>
    rw [show Fin.last 0 = 0 from rfl, ← h0]
    exact ha
  | succ t ih =>
    have he := ih (A := fun i => A i.castSucc) h0 (fun i => hs i.castSucc)
    exact he.add (hs (Fin.last t))

lemma partition_of_merge [Finite V] (h : HasMergeWidth G r k) : PartitionBound G r k := by
  obtain ⟨t, P, R, hi, ht, hu, hs⟩ := h
  refine ⟨t, P, hi, ht, ?_⟩
  intro i
  refine ⟨(hs i).2.1, ?_⟩
  obtain ⟨b, hb, hd⟩ := exists_sym_defaultAdj (hu i.succ)
  let J := flipGraph G (P i.succ) b hb
  have hj : Compatible G (P i.succ) J := ⟨b, fun _ _ he => and_iff_right he⟩
  have hjr : J ≤ R i.succ := by
    intro u v huv
    by_contra hn
    obtain ⟨hne, hg⟩ := huv
    have hx := hd u v hne hn
    split at hg <;> tauto
  intro v
  exact (ncard_le_ncard (image_mono (show allBall G (P i.succ) r v ⊆ ball (R i.succ) r v
    from fun _ hw => within_mono_graph hjr (hw _ hj))) (toFinite _)).trans ((hs i).2.2 v)

-- A walk projects across a map which may collapse some of its edges.
lemma project_walk {W : Type} {J : SimpleGraph W} (f : V → W)
    (he : ∀ a b, G.Adj a b → f a = f b ∨ J.Adj (f a) (f b)) {x y : V}
    (h : Within G r x y) : Within J r (f x) (f y) := by
  obtain ⟨p, hp⟩ := h
  apply within_mono_radius hp
  clear hp
  induction p with
  | nil => exact ⟨.nil, le_rfl⟩
  | cons e p ih =>
    rcases he _ _ e with hh | hh
    · rw [hh]
      exact within_mono_radius (by simp) ih
    · exact within_mono_radius (by simp; omega) (within_trans (direct hh) ih)

variable [Finite V]

lemma restrict_flip {W : Type} [Finite W] [Nonempty W] (hf : IsFlip G H k)
    (e : W → V) (hi : Function.Injective e) :
    IsFlip (G.comap e) (H.comap e) k := by
  obtain ⟨P, b, hp, hb⟩ := hf
  let f : W → V := P ∘ e
  let Q := code f
  have he : ∀ x, f (Q x) = f x := fun x => Function.invFun_eq ⟨x, rfl⟩
  refine ⟨Q, fun x y => b (f x) (f y), ?_, ?_⟩
  · rw [← image_univ]
    exact (count_by _ _ f (Set.range P) (fun x _ => ⟨e x, rfl⟩)
      (fun _ _ _ _ h => code_eq.mpr h)).trans hp
  · intro x y hn
    simp only [he]
    exact hb (e x) (e y) (mt (fun he => hi he) hn)

lemma restrict_game {W : Type} [Finite W] [Nonempty W] (hf : HasFlipWidth G r k)
    (e : W → V) (hi : Function.Injective e) : HasFlipWidth (G.comap e) r k := by
  have hw : ∀ t (J : SimpleGraph V) (v : W), WinsIn G r k t J (e v) →
      WinsIn (G.comap e) r k t (J.comap e) v := by
    intro t
    induction t with
    | zero => exact fun _ _ h0 => False.elim h0
    | succ t ih =>
      rintro J v ⟨K, hk, hm⟩
      refine ⟨K.comap e, restrict_flip hk e hi, ?_⟩
      intro w hvw
      have ht := project_walk (J := J) e (fun _ _ he => Or.inr he) hvw
      exact (hm (e w) ht).imp (fun hs z => hs (e z)) (ih K w)
  intro v
  obtain ⟨t, ht⟩ := hf (e v)
  exact ⟨t, hw t _ v ht⟩

theorem induce_game (hf : HasFlipWidth G r k) (S : Set V) [Nonempty S] :
    HasFlipWidth (G.induce S) r k :=
  restrict_game hf Subtype.val Subtype.val_injective

end Composition

section Lifting

lemma symmetric_table {P : V → V} (h : Compatible G P H) :
    ∃ b : V → V → Bool, (∀ i j, b i j = b j i) ∧ ∀ x y, x ≠ y →
      (H.Adj x y ↔ if b (P x) (P y) then ¬ G.Adj x y else G.Adj x y) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨fun i j => b i j && b j i, fun _ _ => Bool.and_comm _ _, ?_⟩
  intro x y hxy
  have h1 := hb x y hxy
  have h2 := hb y x hxy.symm
  rw [H.adj_comm y x, G.adj_comm y x] at h2
  cases hu : b (P x) (P y) <;> cases hv : b (P y) (P x) <;>
    simp only [hu, hv, Bool.false_and, Bool.true_and, Bool.false_eq_true, if_false, if_true]
      at h1 h2 ⊢ <;> tauto

variable [Finite V]

omit [Finite V] in
lemma quotient_step {W : Type} [Finite W] [Nonempty V] {K : SimpleGraph W}
    (f : V → W) (g : W → V) (hg : Function.LeftInverse f g)
    (hfg : ∀ x y, f x ≠ f y → (G.Adj x y ↔ K.Adj (f x) (f y)))
    {P Q : W → W} (hs : Step K r k P Q) :
    Step G r k (fun x => g (P (f x))) (fun x => g (Q (f x))) := by
  refine ⟨fun x y he => congrArg g (hs.1 _ _ (hg.injective he)), ?_⟩
  intro v
  let L := fun x => g (Q (f x))
  have sub : ∀ w ∈ allBall G L r v, f w ∈ allBall K Q r (f v) := by
    intro w hw J hj
    obtain ⟨b, hb, had⟩ := symmetric_table hj
    let c := fun a d => b (f a) (f d)
    let U := flipGraph G L c (fun _ _ => hb _ _)
    have hu : Compatible G L U := ⟨c, fun _ _ hne => and_iff_right hne⟩
    apply project_walk f _ (hw U hu)
    intro x y he
    by_cases h : f x = f y
    · exact Or.inl h
    right
    apply (had _ _ h).mpr
    have h1 := he.2
    simp only [c, L, hg _, hfg _ _ h] at h1
    exact h1
  exact (count_by _ _ (fun x => P (f x)) (P '' allBall K Q r (f v))
    (fun x hx => ⟨_, sub x hx, rfl⟩) (fun _ _ _ _ he => congrArg g he)).trans (hs.2 _)

def Homogeneous (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∉ S, G.Adj x z ↔ G.Adj y z

noncomputable def expand (S : Set V) (P : S → S) (x : V) : V := by
  classical
  exact if h : x ∈ S then (P ⟨x, h⟩).1 else x

omit [Finite V] in
lemma expand_in {S : Set V} (P : S → S) {x : V} (h : x ∈ S) :
    expand S P x = (P ⟨x, h⟩).1 := by simp [expand, h]

omit [Finite V] in
lemma expand_out {S : Set V} (P : S → S) {x : V} (h : x ∉ S) :
    expand S P x = x := by simp [expand, h]

omit [Finite V] in
lemma expand_mem {S : Set V} (P : S → S) (x : V) :
    expand S P x ∈ S ↔ x ∈ S := by
  by_cases hx : x ∈ S
  · rw [expand_in P hx]
    exact iff_of_true (Subtype.property _) hx
  · rw [expand_out P hx]

omit [Finite V] in
lemma expand_cases {S : Set V} {P : S → S} {x y : V} (he : expand S P x = expand S P y) :
    x = y ∨ ∃ hx : x ∈ S, ∃ hy : y ∈ S, P ⟨x, hx⟩ = P ⟨y, hy⟩ := by
  have hiff : x ∈ S ↔ y ∈ S := by rw [← expand_mem P x, he, expand_mem]
  by_cases hx : x ∈ S
  · have hy := hiff.mp hx
    rw [expand_in P hx, expand_in P hy] at he
    exact Or.inr ⟨hx, hy, Subtype.ext he⟩
  · rw [expand_out P hx, expand_out P (mt hiff.mpr hx)] at he
    exact Or.inl he

end Lifting

section Inside

variable {S : Set V}

noncomputable def retractTo (a : S) (x : V) : S := by
  classical
  exact if h : x ∈ S then ⟨x, h⟩ else a

lemma retract_in (a : S) {x : V} (hx : x ∈ S) :
    retractTo a x = ⟨x, hx⟩ := by simp [retractTo, hx]

lemma retract_sub (a : S) (x : S) : retractTo a x.1 = x := retract_in a x.2

lemma expand_flip (hm : Homogeneous G S) (a : S) {Q : S → S} {J : SimpleGraph S}
    (hj : Compatible (G.induce S) Q J) :
    ∃ U : SimpleGraph V, Compatible G (expand S Q) U ∧
      ∀ x y, U.Adj x y → x ∈ S ∧ y ∈ S ∧ J.Adj (retractTo a x) (retractTo a y) := by
  classical
  obtain ⟨b, hb, he⟩ := symmetric_table hj
  let c := fun x y => if x ∈ S ∧ y ∈ S then b (retractTo a x) (retractTo a y)
    else decide (G.Adj x y)
  have hc : ∀ x y, c x y = c y x := by
    intro x y
    unfold c
    simp only [and_comm, hb (retractTo a x) (retractTo a y), G.adj_comm x y]
  let U := flipGraph G (expand S Q) c hc
  refine ⟨U, ⟨c, fun _ _ hne => and_iff_right hne⟩, ?_⟩
  rintro x y ⟨hne, had⟩
  simp only [c, expand_mem] at had
  by_cases h : x ∈ S ∧ y ∈ S
  · refine ⟨h.1, h.2, ?_⟩
    rw [retract_in a h.1, retract_in a h.2]
    apply (he _ _ (fun hxy => hne (congrArg Subtype.val hxy))).mpr
    rw [if_pos h, expand_in Q h.1, expand_in Q h.2, retract_sub, retract_sub] at had
    exact had
  · have ha : G.Adj (expand S Q x) (expand S Q y) ↔ G.Adj x y := by
      by_cases hx : x ∈ S
      · have hy : y ∉ S := fun hy => h ⟨hx, hy⟩
        rw [expand_out Q hy]
        exact hm _ ((expand_mem _ _).mpr hx) _ hx y hy
      rw [expand_out Q hx]
      by_cases hy : y ∈ S
      · rw [G.adj_comm x _, G.adj_comm x y]
        exact hm _ ((expand_mem _ _).mpr hy) _ hy x hx
      rw [expand_out Q hy]
    simp only [if_neg h, decide_eq_true_eq, ha] at had
    split at had <;> tauto

lemma stays_inside {Q : S → S} (hm : Homogeneous G S) (a : S)
    {x y : V} (h : y ∈ allBall G (expand S Q) r x) :
    x = y ∨ (x ∈ S ∧ y ∈ S) := by
  have hg : Compatible (G.induce S) Q (G.induce S) := ⟨fun _ _ => false, by simp⟩
  obtain ⟨U, hu, he⟩ := expand_flip hm a hg
  have hr := h U hu
  by_cases hn : x = y
  · exact Or.inl hn
  right
  have hw : ∀ u v, Within U r u v → u ≠ v → u ∈ S := by
    rintro u v ⟨p, _⟩ hne
    cases p with
    | nil => exact (hne rfl).elim
    | cons e _ => exact (he _ _ e).1
  exact ⟨hw _ _ hr hn, hw _ _ (within_symm hr) (Ne.symm hn)⟩

lemma expand_step [Finite V] (hm : Homogeneous G S) (a : S) (hk : 1 ≤ k)
    {P Q : S → S} (hs : Step (G.induce S) r k P Q) :
    Step G r k (expand S P) (expand S Q) := by
  refine ⟨?_, ?_⟩
  · intro x y he
    rcases expand_cases he with rfl | ⟨hx, hy, hp⟩
    · rfl
    rw [expand_in Q hx, expand_in Q hy, hs.1 _ _ hp]
  intro x
  by_cases hx : x ∈ S
  · have sub : expand S P '' allBall G (expand S Q) r x ⊆
        Subtype.val '' (P '' allBall (G.induce S) Q r (retractTo a x)) := by
      rintro _ ⟨y, hy, rfl⟩
      have hys : y ∈ S := (stays_inside hm a hy).elim (fun h => h ▸ hx) And.right
      have hnear : retractTo a y ∈ allBall (G.induce S) Q r (retractTo a x) := by
        intro J hj
        obtain ⟨U, hu, he⟩ := expand_flip hm a hj
        exact project_walk (retractTo a) (fun _ _ e => Or.inr (he _ _ e).2.2) (hy U hu)
      exact ⟨_, ⟨_, hnear, rfl⟩, by rw [retract_in a hys, expand_in P hys]⟩
    exact (ncard_le_ncard sub).trans ((ncard_image_le (toFinite _)).trans (hs.2 _))
  · have sub : allBall G (expand S Q) r x ⊆ {x} := by
      intro y hy
      exact ((stays_inside hm a hy).resolve_right (fun hh => hx hh.1)).symm
    exact (ncard_image_le (toFinite _)).trans ((ncard_le_ncard sub).trans (by simpa))

end Inside

section Modules
variable {S : Set V}

def outside (S : Set V) (a : S) : Set V := insert a.1 Sᶜ

noncomputable def collapse (a : S) : V → outside S a :=
  retractTo ⟨a.1, Or.inl rfl⟩

lemma collapse_val (a : S) (x : outside S a) : collapse a x.1 = x :=
  retract_sub _ _

lemma collapse_inner (a : S) {x : V} (hx : x ∈ S) :
    collapse a x = ⟨a.1, Or.inl rfl⟩ := by
  by_cases he : x = a.1
  · subst x
    exact collapse_val a ⟨a.1, Or.inl rfl⟩
  have hn : x ∉ outside S a := fun h => h.elim he (fun h' => h' hx)
  simp [collapse, retractTo, hn]

lemma collapse_outer (a : S) {x : V} (hx : x ∉ S) : (collapse a x).1 = x :=
  congrArg Subtype.val (collapse_val a ⟨x, Or.inr hx⟩)

lemma collapse_cross (a : S) (hm : Homogeneous G S) (x y : V)
    (hne : collapse a x ≠ collapse a y) :
    G.Adj x y ↔ (G.induce (outside S a)).Adj (collapse a x) (collapse a y) := by
  rw [SimpleGraph.induce_adj]
  by_cases hx : x ∈ S
  · have hy : y ∉ S := fun hy => hne ((collapse_inner a hx).trans (collapse_inner a hy).symm)
    rw [collapse_inner a hx, collapse_outer a hy]
    exact hm _ hx _ a.2 _ hy
  rw [collapse_outer a hx]
  by_cases hy : y ∈ S
  · rw [collapse_inner a hy, G.adj_comm x y, G.adj_comm x _]
    exact hm _ hy _ a.2 _ hx
  rw [collapse_outer a hy]

lemma injective_step [Nonempty V] [Finite V] {P : V → V} (hp : Function.Injective P)
    (hk : 1 ≤ k) : Step G r k P P := by
  have hc : Compatible G P (cut G univ) :=
    (cut_compatible G univ).finer (fun _ _ he => congrArg _ (hp he))
  refine ⟨fun _ _ h => h, ?_⟩
  intro v
  have hs : allBall G P r v ⊆ {v} := by
    intro w hw
    by_contra hn
    exact cut_end (hw _ hc) (Ne.symm hn) trivial
  exact (ncard_image_le (toFinite _)).trans ((ncard_le_ncard hs).trans (by simpa))

-- A homogeneous set can be merged to one vertex and then contracted.
-- No factor is lost, even across arbitrarily many substitutions.
theorem module_partition [Nonempty V] [Finite V] (a : S) (hm : Homogeneous G S) (hk : 1 ≤ k)
    (hi : PartitionBound (G.induce S) r k)
    (ho : PartitionBound (G.induce (outside S a)) r k) : PartitionBound G r k := by
  let : Nonempty (outside S a) := ⟨⟨a.1, Or.inl rfl⟩⟩
  obtain ⟨t, A, ha, hc, hs⟩ := hi
  obtain ⟨s, B, hb, hd, ht⟩ := ho
  let U := fun i => expand S (A i)
  let W := fun (i : Fin (s+1)) (x : V) => (B i (collapse a x)).1
  have hi0 : Function.Injective (U 0) := by
    intro x y he
    rcases expand_cases he with h | ⟨hx, hy, hxy⟩
    · exact h
    exact congrArg Subtype.val (ha hxy)
  have hpath : PathParts G r k (U 0) (U (Fin.last t)) :=
    ⟨t, U, rfl, rfl, fun i => expand_step hm a hk (hs i)⟩
  have hci : ∀ i j, Step (G.induce (outside S a)) r k (B i) (B j) →
      Step G r k (W i) (W j) := fun _ _ he =>
    quotient_step (collapse a) Subtype.val (collapse_val a) (collapse_cross a hm) he
  have heq : ∀ x y, U (Fin.last t) x = U (Fin.last t) y ↔ W 0 x = W 0 y := by
    intro x y
    constructor
    · intro h
      rcases expand_cases h with h | ⟨hx, hy, _⟩
      · rw [h]
      unfold W
      rw [collapse_inner a hx, collapse_inner a hy]
    intro h
    have hxy : collapse a x = collapse a y := hb (Subtype.ext h)
    unfold U
    by_cases hx : x ∈ S
    · have hy : y ∈ S := by
        by_contra hy
        have he := congrArg Subtype.val hxy
        rw [collapse_inner a hx, collapse_outer a hy] at he
        exact hy (he ▸ a.2)
      rw [expand_in _ hx, expand_in _ hy, hc]
    by_cases hy : y ∈ S
    · have he := congrArg Subtype.val hxy
      rw [collapse_inner a hy, collapse_outer a hx] at he
      exact (hx (he.symm ▸ a.2)).elim
    have he := congrArg Subtype.val hxy
    rw [collapse_outer a hx, collapse_outer a hy] at he
    rw [he]
  have hbridge : Step G r k (U (Fin.last t)) (W 0) := by
    refine ⟨fun x y => (heq x y).mp, ?_⟩
    intro v
    have h := (hci 0 0 (injective_step hb hk)).2 v
    exact (count_by _ _ (W 0) (W 0 '' allBall G (W 0) r v) (fun x hx => ⟨x, hx, rfl⟩)
      (fun x _ y _ => (heq x y).mpr)).trans h
  obtain ⟨d, R, hr, hl, hh⟩ := (hpath.add hbridge).join (A := W) rfl
    (fun i => hci _ _ (ht i))
  refine ⟨d, R, hr.symm ▸ hi0, ?_, hh⟩
  intro x y
  rw [hl]
  exact congrArg Subtype.val (hd _ _)

end Modules

def PrimeGraph (G : SimpleGraph V) : Prop :=
  ∀ S : Set V, Homogeneous G S → S.Nontrivial → S = univ

def VertexMinimal (G : SimpleGraph V) (r k : ℕ) : Prop :=
  ∀ S : Set V, S ≠ univ → S.Nonempty → PartitionBound (G.induce S) r k

lemma minimal_prime [Finite V] [Nonempty V] (hk : 1 ≤ k)
    (hm : VertexMinimal G r k) (hn : ¬ PartitionBound G r k) : PrimeGraph G := by
  intro S hs hnt
  by_contra hsu
  obtain ⟨x, hx, y, hy, hne⟩ := hnt
  let a : S := ⟨x, hx⟩
  have hout : outside S a ≠ univ := by
    intro hu
    have hy' : y ∈ outside S a := hu.symm ▸ mem_univ _
    exact hy'.elim (Ne.symm hne) (fun h => h hy)
  exact hn (module_partition a hs hk (hm S hsu ⟨x, hx⟩)
    (hm _ hout ⟨x, Or.inl rfl⟩))

-- Restrict a failed bound to a vertex-minimal witness without changing
-- the profile of upper bounds in the game.
theorem minimal_witness (f : ℕ → ℕ) (hk : 1 ≤ k)
    [Finite V] [Nonempty V] [LinearOrder V] (hf : ∀ s, HasFlipWidth G s (f s))
    (hn : ¬ PartitionBound G r k) :
    ∃ (W : Type) (_ : Finite W) (_ : Nonempty W) (_ : LinearOrder W) (J : SimpleGraph W),
      (∀ s, HasFlipWidth J s (f s)) ∧ PrimeGraph J ∧ VertexMinimal J r k ∧
      ¬ PartitionBound J r k := by
  suffices ∀ n : ℕ, ∀ (U : Type) [Finite U] [Nonempty U] [LinearOrder U] (K : SimpleGraph U),
      Nat.card U = n → (∀ s, HasFlipWidth K s (f s)) → ¬ PartitionBound K r k →
      ∃ (W : Type) (_ : Finite W) (_ : Nonempty W) (_ : LinearOrder W) (J : SimpleGraph W),
        (∀ s, HasFlipWidth J s (f s)) ∧ PrimeGraph J ∧ VertexMinimal J r k ∧
        ¬ PartitionBound J r k from this _ V G rfl hf hn
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hu hne hl K hcard hF hN
    by_cases hm : VertexMinimal K r k
    · exact ⟨U, hu, hne, hl, K, hF, minimal_prime hk hm hN, hm, hN⟩
    unfold VertexMinimal at hm
    push Not at hm
    obtain ⟨S, hs, hS, hbad⟩ := hm
    let _ : Nonempty S := hS.to_subtype
    have ht : S.ncard < n := hcard ▸ ncard_lt_card hs
    exact ih _ ht S (K.induce S) (by simp) (fun s => induce_game (hF s) S) hbad

-- It suffices to rule out prime vertex-minimal obstructions on which
-- every bounded flip still has a large biclique.
def PrimeTest : Prop :=
  ∀ (f : ℕ → ℕ) (r : ℕ), 0 < r → ∃ d : ℕ, ∀ k, d ≤ k →
    ∀ (U : Type) [Finite U] [Nonempty U] [LinearOrder U] (K : SimpleGraph U),
      (∀ s, HasFlipWidth K s (f s)) → PrimeGraph K → VertexMinimal K (3*r+1) k →
      (∀ H, IsFlip K H d → ¬ NoBiclique H d) → PartitionBound K (3*r+1) k


section LocalGame

-- Test only the pairs identified for the first time. For each such pair
-- it is enough to control a ball at one endpoint in a compatible flip.
def LocalStep (G : SimpleGraph V) (r k : ℕ) (P Q : V → V) : Prop :=
  Finer P Q ∧ ∀ x y, Q x = Q y → P x ≠ P y →
    ∃ H, Compatible G Q H ∧ IsFlip G H k ∧
      ((P '' ball H r x).ncard ≤ k ∨ (P '' ball H r y).ncard ≤ k)

def LocalBound (G : SimpleGraph V) (r k : ℕ) : Prop :=
  ∃ (t : ℕ) (P : Fin (t+1) → V → V),
    Function.Injective (P 0) ∧ (∀ v w, P (Fin.last t) v = P (Fin.last t) w) ∧
    ∀ i : Fin t, LocalStep G r k (P i.castSucc) (P i.succ)

variable [Nonempty V] [Finite V]

lemma LocalStep.bound {P Q : V → V} (h : LocalStep G (2*r) k P Q)
    (v : V) (hc : (Q '' allBall G Q r v).ncard ≤ k) :
    (P '' allBall G Q r v).ncard ≤ k := by
  let T := allBall G Q r v
  by_cases he : ∀ x ∈ T, ∀ y ∈ T, Q x = Q y → P x = P y
  · exact (count_by T P Q (Q '' T) (fun x hx => ⟨x, hx, rfl⟩) he).trans hc
  push Not at he
  obtain ⟨x, hx, y, hy, heq, hn⟩ := he
  obtain ⟨H, hp, _, hw⟩ := h.2 x y heq hn
  have hs : ∀ a ∈ T, T ⊆ ball H (2*r) a := by
    intro a ha b hb
    rw [two_mul]
    exact within_trans (within_symm (ha _ hp)) (hb _ hp)
  rcases hw with hw | hw
  · exact (ncard_le_ncard (image_mono (hs x hx))).trans hw
  · exact (ncard_le_ncard (image_mono (hs y hy))).trans hw

theorem partition_of_local (hk : 1 ≤ k) (h : LocalBound G (2*r) k) :
    PartitionBound G r k := by
  obtain ⟨t, P, hi, ht, hs⟩ := h
  have hc : ∀ i v, (P i '' allBall G (P i) r v).ncard ≤ k := by
    intro i
    induction i using Fin.reverseInduction with
    | last =>
      intro v
      have hsub : P (Fin.last t) '' allBall G (P (Fin.last t)) r v ⊆ {P (Fin.last t) v} := by
        rintro _ ⟨x, _, rfl⟩
        exact ht x v
      exact (ncard_le_ncard hsub).trans (by simpa)
    | cast i ih =>
      intro v
      have sub := allBall_finer (G := G) (r := r) (hs i).1 v
      exact (ncard_le_ncard (image_mono sub)).trans ((hs i).bound v (ih v))
  exact ⟨t, P, hi, ht, fun i => ⟨(hs i).1, fun v => (hs i).bound v (hc _ v)⟩⟩

theorem merge_of_local [LinearOrder V] (hk : 1 ≤ k)
    (h : LocalBound G (2*(3*r+1)) k) : HasMergeWidth G r (k * 2 ^ k) :=
  merge_of_partition (partition_of_local hk h)

lemma finer_count {P Q : V → V} (h : Finer P Q) (S : Set V) :
    (Q '' S).ncard ≤ (P '' S).ncard :=
  count_by S Q P (P '' S) (fun x hx => ⟨x, hx, rfl⟩) (fun x _ y _ => h x y)

end LocalGame

-- In the other direction the local criterion follows from a merge sequence.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/arxiv-2502.18065.R1.H1.lean#L154-L203 (via LTS Wiki)
theorem local_of_merge [Nonempty V] [Finite V] (h : HasMergeWidth G (2*r) k) :
    LocalBound G (2*r) (k + 2 ^ k) := by
  let _ := Fintype.ofFinite V
  obtain ⟨t, P, R, hi, ht, hu, hs⟩ := h
  refine ⟨t, P, hi, ht, ?_⟩
  intro i
  have hp : Finer (P i.castSucc) (P i.succ) := (hs i).2.1
  refine ⟨hp, ?_⟩
  intro x y _ _
  have hw := (hs i).2.2 x
  have hq := (finer_count hp _).trans hw
  obtain ⟨J, hj, hc, hl⟩ := exists_step_flip x (hu i.succ) hq
  have sub : ball J (2*r) x ⊆ ball (R i.succ) (2*r) x := by
    rintro w ⟨p, hlen⟩
    exact walk_lift_local (a := 0) (b := 2*r) le_rfl hl p (by omega)
      (center_mem _ _ _) hlen
  exact ⟨J, hc, hj, Or.inl ((ncard_le_ncard (image_mono sub)).trans
    (hw.trans (Nat.le_add_right _ _)))⟩

section Obstructions

def Attained (G : SimpleGraph V) (r k : ℕ) (Q : V → V) : Prop :=
  ∃ (t : ℕ) (P : Fin (t+1) → V → V), Function.Injective (P 0) ∧ P (Fin.last t) = Q ∧
    ∀ i : Fin t, LocalStep G r k (P i.castSucc) (P i.succ)

lemma Attained.add {P Q : V → V} (ha : Attained G r k P) (hb : LocalStep G r k P Q) :
    Attained G r k Q := by
  obtain ⟨t, A, h0, ht, hs⟩ := ha
  let B : Fin (t+1+1) → V → V := Fin.snoc A Q
  have hm : ∀ i, B i.castSucc = A i := fun i => Fin.snoc_castSucc _ _ _
  have hl : B (Fin.last (t+1)) = Q := Fin.snoc_last _ _
  refine ⟨t+1, B, ?_, hl, ?_⟩
  · rw [show (0 : Fin (t+1+1)) = (0 : Fin (t+1)).castSucc from rfl, hm]
    exact h0
  intro i
  rw [hm]
  cases i using Fin.lastCases with
  | last =>
    rw [show (Fin.last t).succ = Fin.last (t+1) from rfl, hl, ht]
    exact hb
  | cast i =>
    rw [show i.castSucc.succ = i.succ.castSucc from rfl, hm]
    exact hs i

noncomputable def fuse (P : V → V) (x y z : V) : V := by
  classical
  exact if P z = P x then P y else P z

lemma fuse_coarser (P : V → V) (x y : V) : Finer P (fuse P x y) := by
  intro u v he
  unfold fuse
  split <;> split <;> grind

lemma fuse_pair (P : V → V) (x y : V) : fuse P x y x = fuse P x y y := by
  simp [fuse]

lemma fuse_change {P : V → V} {x y a b : V} (h : fuse P x y a = fuse P x y b)
    (hne : P a ≠ P b) : (P a = P x ∧ P b = P y) ∨ (P a = P y ∧ P b = P x) := by
  unfold fuse at h
  split at h <;> split at h <;> grind

lemma fuse_finer {P Q : V → V} {x y : V} (hp : Finer P Q) (he : Q x = Q y) :
    Finer (fuse P x y) Q := by
  intro u v h
  by_cases huv : P u = P v
  · exact hp _ _ huv
  rcases fuse_change h huv with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · exact (hp _ _ hx).trans (he.trans (hp _ _ hy).symm)
  · exact (hp _ _ hy).trans (he.symm.trans (hp _ _ hx).symm)

lemma fuse_less [Finite V] {P : V → V} {x y : V} (hxy : P x ≠ P y) :
    (Set.range (fuse P x y)).ncard < (Set.range P).ncard := by
  refine ncard_lt_ncard ?_ (toFinite _)
  constructor
  · rintro _ ⟨v, rfl⟩
    unfold fuse
    split <;> exact Set.mem_range_self _
  intro hn
  obtain ⟨v, hv⟩ := hn (Set.mem_range_self x)
  unfold fuse at hv
  split at hv <;> grind

def Blocked (G : SimpleGraph V) (r k : ℕ) (P : V → V) : Prop :=
  Attained G r k P ∧ k < (Set.range P).ncard ∧
    ∀ x y, P x ≠ P y → ¬ LocalStep G r k P (fuse P x y)

variable [Nonempty V] [Finite V]

lemma finish_small {P : V → V} (ha : Attained G r k P) (hk : 1 ≤ k)
    (hc : (Set.range P).ncard ≤ k) : LocalBound G r k := by
  let u := Classical.arbitrary V
  let Q := fun _ : V => u
  have he : LocalStep G r k P Q := by
    refine ⟨fun _ _ _ => rfl, ?_⟩
    intro x y _ _
    refine ⟨G, ⟨fun _ _ => false, by simp⟩, original_flip G hk, Or.inl ?_⟩
    exact (ncard_le_ncard (image_subset_range _ _)).trans hc
  obtain ⟨t, A, h0, hl, hs⟩ := ha.add he
  exact ⟨t, A, h0, by rw [hl]; exact fun _ _ => rfl, hs⟩

theorem blocked_of_failure (hk : 1 ≤ k) (hn : ¬ LocalBound G r k) :
    ∃ P, Blocked G r k P := by
  let U := {P : V → V | Attained G r k P}
  have hu : U.Nonempty :=
    ⟨id, 0, fun _ => id, Function.injective_id, rfl, fun i => Fin.elim0 i⟩
  obtain ⟨P, hp, hmin⟩ := Set.exists_min_image U (fun P => (Set.range P).ncard) (toFinite _) hu
  change Attained G r k P at hp
  refine ⟨P, hp, lt_of_not_ge (fun h => hn (finish_small hp hk h)), ?_⟩
  intro x y hxy hs
  exact not_lt_of_ge (hmin _ (hp.add hs)) (fuse_less hxy)

-- A failed step provides two specific witnesses. Neither end can see a
-- small ball in any allowed flip respecting the proposed identification.
omit [Nonempty V] [Finite V] in
lemma Blocked.witness {P : V → V} (h : Blocked G r k P) {x y : V} (hxy : P x ≠ P y) :
    ∃ a b, P a = P x ∧ P b = P y ∧
      ∀ H, Compatible G (fuse P x y) H → IsFlip G H k →
        k < (P '' ball H r a).ncard ∧ k < (P '' ball H r b).ncard := by
  have hn := h.2.2 x y hxy
  unfold LocalStep at hn
  have hn' := mt (And.intro (fuse_coarser P x y)) hn
  push Not at hn'
  obtain ⟨a, b, he, hne, hw⟩ := hn'
  rcases fuse_change he hne with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact ⟨a, b, ha, hb, hw⟩
  · exact ⟨b, a, ha, hb, fun H hc hf => (hw H hc hf).symm⟩

end Obstructions

section Mismatch
variable [Nonempty V] [Finite V]

-- At any attained stage, two distinct vertices with a common label were
-- first identified in a flip with one light endpoint. Later coarsenings
-- can only reduce the number of labels in that ball.
lemma Attained.pair {P : V → V} (ha : Attained G r k P)
    {x y : V} (hne : x ≠ y) (he : P x = P y) :
    ∃ H L, IsFlip G H k ∧ Compatible G L H ∧ L x = L y ∧ Finer L P ∧
      ((P '' ball H r x).ncard ≤ k ∨ (P '' ball H r y).ncard ≤ k) := by
  obtain ⟨t, A, h0, rfl, hs⟩ := ha
  induction t with
  | zero => exact (hne (h0 he)).elim
  | succ t ih =>
    have h := hs (Fin.last t)
    by_cases hprev : A (Fin.last t).castSucc x = A (Fin.last t).castSucc y
    · obtain ⟨H, L, hf, hc, hl, hp, hw⟩ := ih (fun i => A i.castSucc) h0
        (fun i => hs i.castSucc) hprev
      exact ⟨H, L, hf, hc, hl, fun u v huv => h.1 u v (hp u v huv),
        hw.imp (fun hx => (finer_count h.1 _).trans hx) (fun hy => (finer_count h.1 _).trans hy)⟩
    obtain ⟨H, hc, hf, hw⟩ := h.2 x y he hprev
    exact ⟨H, _, hf, hc, he, fun _ _ e => e,
      hw.imp (fun hx => (finer_count h.1 _).trans hx) (fun hy => (finer_count h.1 _).trans hy)⟩

-- Local obstructions force a conflict between a game move and the old
-- partition. Either a previous class is split, or both light endpoints
-- are far from specific vertices of their classes in this move.
def Clash (H : SimpleGraph V) (P C : V → V) (s : ℕ) (x y a b : V) : Prop :=
  (∃ u v, P u = P v ∧ C u ≠ C v) ∨
    (¬ Within H s x a ∧ ¬ Within H s y b)

omit [Nonempty V] in
lemma far_from_heavy {P : V → V} {s d : ℕ} {x a : V} (hd : d ≤ k)
    (hl : (P '' ball H (s+r) x).ncard ≤ d) (hh : k < (P '' ball H r a).ncard)
    : ¬ Within H s x a := by
  intro h
  have sub : ball H r a ⊆ ball H (s+r) x := fun _ hw => within_trans h hw
  exact not_lt_of_ge ((ncard_le_ncard (image_mono sub)).trans (hl.trans hd)) hh

theorem Blocked.clash {P : V → V} {s d : ℕ} (hb : Blocked G r k P)
    (hf : HasFlipWidth G (s+r) d) (hd : d ≤ k) :
    ∃ H C x y a b, Compatible G C H ∧ (Set.range C).ncard ≤ d ∧
      P x ≠ P y ∧ C x = C y ∧ P a = P x ∧ P b = P y ∧
      (P '' ball H (s+r) x).ncard ≤ d ∧ (P '' ball H (s+r) y).ncard ≤ d ∧
      Clash H P C s x y a b := by
  have hs : d < (P '' univ).ncard := by rw [image_univ]; exact hd.trans_lt hb.2.1
  obtain ⟨x, _, y, _, hxy, H, hfH, hx, hy, ⟨C, he, hc, hcom⟩, _⟩ :=
    color_pair hf P univ hs
  rw [univ_inter] at hx hy
  obtain ⟨a, b, ha, hb', hw⟩ := hb.witness hxy
  refine ⟨H, C, x, y, a, b, hcom, hc, hxy, he, ha, hb', hx, hy, ?_⟩
  apply or_iff_not_imp_left.mpr
  intro hn
  have hp : Finer P C := by
    intro u v huv
    by_contra hne
    exact hn ⟨u, v, huv, hne⟩
  have hcompat : Compatible G C H := hcom
  obtain ⟨h1, h2⟩ := hw H (hcompat.finer (fuse_finer hp he)) (flip_mono hfH hd)
  exact ⟨far_from_heavy hd hx h1, far_from_heavy hd hy h2⟩

end Mismatch

section Traps

-- A trap is a collection of partitions containing the discrete one,
-- with many parts, and with a witness against every outgoing binary merge.
def Trap (G : SimpleGraph V) (r k : ℕ) (U : Set (V → V)) : Prop :=
  id ∈ U ∧ (∀ P ∈ U, k < (Set.range P).ncard) ∧
    ∀ P ∈ U, ∀ x y, P x ≠ P y → fuse P x y ∉ U →
      ∃ a b, P a = P x ∧ P b = P y ∧
        ∀ H, Compatible G (fuse P x y) H → IsFlip G H k →
          k < (P '' ball H r a).ncard ∧ k < (P '' ball H r b).ncard

variable [Nonempty V] [Finite V]

-- Any intermediate binary identification inside a local step preserves
-- the same bound, since further coarsening only decreases image sizes.
lemma LocalStep.between {A B P Q : V → V} (hs : LocalStep G r k A B)
    (hap : Finer A P) (hpq : Finer P Q) (hqb : Finer Q B) : LocalStep G r k P Q := by
  refine ⟨hpq, ?_⟩
  intro x y he hn
  obtain ⟨H, hc, hf, hw⟩ := hs.2 x y (hqb x y he) (mt (hap x y) hn)
  exact ⟨H, hc.finer hqb, hf,
    hw.imp (fun h => (finer_count hap _).trans h) (fun h => (finer_count hap _).trans h)⟩

omit [Nonempty V] [Finite V] in
lemma Trap.next {U : Set (V → V)} {P : V → V} {x y : V} (ht : Trap G r k U)
    (hp : P ∈ U) (hne : P x ≠ P y) (hs : LocalStep G r k P (fuse P x y)) :
    fuse P x y ∈ U := by
  by_contra hn
  obtain ⟨a, b, ha, hb, hw⟩ := ht.2.2 P hp x y hne hn
  have he : fuse P x y a = fuse P x y b :=
    (hs.1 _ _ ha).trans ((fuse_pair P x y).trans (hs.1 _ _ hb).symm)
  have hab : P a ≠ P b := fun h => hne (ha.symm.trans (h.trans hb))
  obtain ⟨H, hc, hf, hl⟩ := hs.2 a b he hab
  obtain ⟨hu, hv⟩ := hw H hc hf
  exact hl.elim (not_le_of_gt hu) (not_le_of_gt hv)

lemma Trap.advance {U : Set (V → V)} {P Q : V → V} (ht : Trap G r k U)
    (hp : P ∈ U) (hs : LocalStep G r k P Q) :
    ∃ R ∈ U, Finer R Q ∧ Finer Q R := by
  suffices ∀ n : ℕ, ∀ A ∈ U, (Set.range A).ncard = n → LocalStep G r k A Q →
      ∃ R ∈ U, Finer R Q ∧ Finer Q R from this _ _ hp rfl hs
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A ha hcard h
    by_cases he : Finer Q A
    · exact ⟨A, ha, h.1, he⟩
    unfold Finer at he
    push Not at he
    obtain ⟨x, y, hxy, hn⟩ := he
    have h1 := fuse_coarser A x y
    have h2 := fuse_finer h.1 hxy
    have hi : fuse A x y ∈ U := ht.next ha hn (h.between (fun _ _ h => h) h1 h2)
    have hlt : (Set.range (fuse A x y)).ncard < n := hcard ▸ fuse_less hn
    exact ih _ hlt _ hi rfl (h.between h1 h2 (fun _ _ h => h))

theorem Trap.excludes {U : Set (V → V)} (ht : Trap G r k U) (hk : 1 ≤ k) :
    ¬ LocalBound G r k := by
  rintro ⟨t, A, h0, hc, hs⟩
  have hh : ∀ i, ∃ P ∈ U, Finer P (A i) ∧ Finer (A i) P := by
    intro i
    induction i using Fin.induction with
    | zero =>
      exact ⟨id, ht.1, fun _ _ he => congrArg _ he, fun _ _ he => h0 he⟩
    | succ i ih =>
      obtain ⟨P, hp, hf, hg⟩ := ih
      exact ht.advance hp ((hs i).between hg (fun x y he => (hs i).1 _ _ (hf x y he))
        (fun _ _ h => h))
  obtain ⟨P, hp, _, he⟩ := hh (Fin.last t)
  let a := Classical.arbitrary V
  have sub : Set.range P ⊆ {P a} := by
    rintro _ ⟨x, rfl⟩
    exact he _ _ (hc x a)
  exact not_lt_of_ge ((ncard_le_ncard sub).trans (by simpa : ({P a} : Set V).ncard ≤ k))
    (ht.2.1 P hp)

theorem trap_of_failure (hk : 1 ≤ k) (hn : ¬ LocalBound G r k) :
    Trap G r k {P | Attained G r k P} := by
  refine ⟨⟨0, fun _ => id, Function.injective_id, rfl, fun i => Fin.elim0 i⟩,
    fun _ ha => lt_of_not_ge (fun hc => hn (finish_small ha hk hc)), ?_⟩
  intro P hp x y hne hu
  have hbad : ¬ LocalStep G r k P (fuse P x y) := fun h => hu (Attained.add hp h)
  unfold LocalStep at hbad
  have hno := mt (And.intro (fuse_coarser P x y)) hbad
  push Not at hno
  obtain ⟨a, b, he, hne', hw⟩ := hno
  rcases fuse_change he hne' with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact ⟨a, b, ha, hb, hw⟩
  · exact ⟨b, a, ha, hb, fun H hc hf => (hw H hc hf).symm⟩

end Traps

-- A purely local formulation of the remaining obstruction, allowing
-- challenges of any size k above a uniform threshold.
def NoPrimeTrap : Prop :=
  ∀ (f : ℕ → ℕ) (r : ℕ), 0 < r → ∃ d : ℕ, 1 ≤ d ∧ ∀ k, d ≤ k →
    ∀ (U : Type) [Finite U] [Nonempty U] [LinearOrder U] (K : SimpleGraph U),
      (∀ s, HasFlipWidth K s (f s)) → PrimeGraph K → VertexMinimal K (3*r+1) k →
      (∀ H, IsFlip K H d → ¬ NoBiclique H d) →
      ∀ T, ¬ Trap K (2*(3*r+1)) k T

lemma prime_of_noTrap (h : NoPrimeTrap) : PrimeTest := by
  intro f r hr
  obtain ⟨d, hd, hb⟩ := h f r hr
  refine ⟨d, ?_⟩
  intro k hk U hu he hl K hf hp hm hc
  apply partition_of_local (hd.trans hk)
  by_contra hn
  exact hb k hk U K hf hp hm hc _ (trap_of_failure (hd.trans hk) hn)

lemma renumber_partition {W : Type} [Nonempty V] [Finite W] (e : V ≃ W)
    (h : PartitionBound (G.comap e.symm) r k) : PartitionBound G r k := by
  obtain ⟨t, P, hi, hc, hs⟩ := h
  let Q := fun i x => e.symm (P i (e x))
  refine ⟨t, Q, ?_, ?_, ?_⟩
  · exact fun x y he => e.injective (hi (e.symm.injective he))
  · exact fun x y => congrArg e.symm (hc _ _)
  intro i
  have he : ∀ x y, e x ≠ e y → (G.Adj x y ↔ (G.comap e.symm).Adj (e x) (e y)) := by
    intro x y _
    simp
  exact quotient_step e e.symm e.right_inv he (hs i)

lemma LocalBound.mono {d : ℕ} (h : LocalBound G r k) (hd : k ≤ d) : LocalBound G r d := by
  obtain ⟨t, A, hi, ht, hs⟩ := h
  refine ⟨t, A, hi, ht, ?_⟩
  intro i
  refine ⟨(hs i).1, ?_⟩
  intro x y he hn
  obtain ⟨H, hc, hf, hw⟩ := (hs i).2 x y he hn
  exact ⟨H, hc, flip_mono hf hd, hw.imp (fun h => h.trans hd) (fun h => h.trans hd)⟩


section Simultaneous
variable [Nonempty V] [Finite V]

-- A game tests the least number of labels on a set, allowing a different
-- partition from the family at every new position.
theorem simultaneous_game {U : Set (V → V)} (hu : U.Nonempty)
    (hsize : ∀ P ∈ U, k < (Set.range P).ncard) (hf : HasFlipWidth G r k) :
    ∃ H C S, Compatible G C H ∧ (Set.range C).ncard ≤ k ∧
      (∀ P ∈ U, k < (P '' S).ncard) ∧
      ∀ x ∈ S, ∃ P ∈ U, (P '' ball H r x).ncard ≤ k := by
  let L := fun T : Set V => ∀ P ∈ U, k < (P '' T).ncard
  have h1 : L univ := by simpa only [L, image_univ]
  have h2 : ∀ A B, A ⊆ B → L A → L B := by
    intro A B hab h P hp
    exact (h P hp).trans_le (ncard_le_ncard (image_mono hab))
  have h3 : ∀ x, ¬ L {x} := by
    obtain ⟨P, hp⟩ := hu
    intro x hx
    have h := hx P hp
    rw [image_singleton, ncard_singleton] at h
    exact not_lt_of_ge (positive_width hf) h
  obtain ⟨H, ⟨C, b, hc, hb⟩, h⟩ := large_flip hf L h1 h2 h3
  refine ⟨H, C, {x | ¬ L (ball H r x)}, ⟨b, hb⟩, hc, h, ?_⟩
  intro x hx
  change ¬ L (ball H r x) at hx
  unfold L at hx
  push Not at hx
  exact hx

omit [Nonempty V] [Finite V] in
lemma fuse_respects {P : V → V} {S : Set V} {x y : V}
    (hp : ∀ u v, P u = P v → (u ∈ S ↔ v ∈ S)) (hx : x ∈ S) (hy : y ∈ S) :
    ∀ u v, fuse P x y u = fuse P x y v → (u ∈ S ↔ v ∈ S) := by
  intro u v he
  by_cases h : P u = P v
  · exact hp _ _ h
  rcases fuse_change he h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact iff_of_true ((hp _ _ hu).mpr hx) ((hp _ _ hv).mpr hy)
  · exact iff_of_true ((hp _ _ hu).mpr hy) ((hp _ _ hv).mpr hx)

lemma repeated_color (C P : V → V) (S : Set V)
    (hc : (Set.range C).ncard < (P '' S).ncard) :
    ∃ x ∈ S, ∃ y ∈ S, P x ≠ P y ∧ C x = C y := by
  by_contra! hn
  apply not_le_of_gt hc
  refine count_by S P C (Set.range C) (fun _ _ => Set.mem_range_self _) ?_
  intro x hx y hy he
  by_contra h
  exact hn x hx y hy h he

-- The very same family, when closed under admissible binary merges, must
-- have two incompatible local choices for this game move.
theorem Trap.disagreement {U : Set (V → V)} {d s : ℕ} (ht : Trap G r k U)
    (hf : HasFlipWidth G s d) (hd : d ≤ k) :
    ∃ H C S, Compatible G C H ∧ (Set.range C).ncard ≤ d ∧
      (∀ Q ∈ U, d < (Q '' S).ncard) ∧
      (∀ x ∈ S, ∃ Q ∈ U, (Q '' ball H s x).ncard ≤ d) ∧
      ∀ A ∈ U, Finer A C → (∀ u v, A u = A v → (u ∈ S ↔ v ∈ S)) →
        ∃ a ∈ S, ∃ b ∈ S, A a ≠ A b ∧ C a = C b ∧
          k < (A '' ball H r a).ncard ∧ k < (A '' ball H r b).ncard := by
  classical
  obtain ⟨H, C, S, hc, hsize, hS, hsmall⟩ := simultaneous_game
    (U := U) ⟨id, ht.1⟩ (fun Q hq => hd.trans_lt (ht.2.1 Q hq)) hf
  refine ⟨H, C, S, hc, hsize, hS, hsmall, ?_⟩
  intro A ha hac has
  let W := {P : V → V | P ∈ U ∧ Finer P C ∧
    (∀ u v, P u = P v → (u ∈ S ↔ v ∈ S)) ∧ Finer A P}
  have hw : W.Nonempty := ⟨A, ha, hac, has, fun _ _ he => he⟩
  obtain ⟨P, ⟨hp, hpc, hps, hap⟩, hmin⟩ :=
    Set.exists_min_image W (fun Q => (Set.range Q).ncard) (toFinite _) hw
  obtain ⟨x, hx, y, hy, hxy, he⟩ := repeated_color C P S (hsize.trans_lt (hS P hp))
  have hfc := fuse_finer hpc he
  have haf : Finer A (fuse P x y) := fun u v he => fuse_coarser P x y u v (hap u v he)
  have hn : fuse P x y ∉ U := fun h =>
    not_lt_of_ge (hmin _ ⟨h, hfc, fuse_respects hps hx hy, haf⟩) (fuse_less hxy)
  obtain ⟨a, b, haa, hb, hbig⟩ := ht.2.2 P hp x y hxy hn
  have hne : P a ≠ P b := fun h => hxy (haa.symm.trans (h.trans hb))
  have he' : C a = C b := (hpc _ _ haa).trans (he.trans (hpc _ _ hb).symm)
  obtain ⟨g, hg⟩ := hc
  obtain ⟨hl, hr⟩ := hbig H (Compatible.finer (G := G) (H := H) ⟨g, hg⟩ hfc)
    ⟨C, g, hsize.trans hd, hg⟩
  exact ⟨a, (hps _ _ haa).mpr hx, b, (hps _ _ hb).mpr hy, mt (hap _ _) hne, he',
    hl.trans_le (finer_count hap _), hr.trans_le (finer_count hap _)⟩

end Simultaneous

-- The local-to-global question can be asked only for one announced
-- flip H at a time. Each center in S may have a different starting
-- certificate. The conclusion asks for a common certificate at smaller radius.
def Patching : Prop :=
  ∀ (f : ℕ → ℕ) (r : ℕ), 0 < r → ∃ d s : ℕ, 1 ≤ d ∧ f s ≤ d ∧ 2*(3*r+1) ≤ s ∧
    ∀ k, d ≤ k → ∀ (U : Type) [Finite U] [Nonempty U] [LinearOrder U] (K : SimpleGraph U),
      (∀ j, HasFlipWidth K j (f j)) → PrimeGraph K → VertexMinimal K (3*r+1) k →
      (∀ H, IsFlip K H d → ¬ NoBiclique H d) →
      ∀ (H : SimpleGraph U) (C : U → U) (S : Set U),
        Compatible K C H → (Set.range C).ncard ≤ f s →
        (∀ x ∈ S, ∃ Q, Attained K (2*(3*r+1)) k Q ∧ (Q '' ball H s x).ncard ≤ f s) →
        ∃ A, Attained K (2*(3*r+1)) k A ∧ Finer A C ∧
          (∀ u v, A u = A v → (u ∈ S ↔ v ∈ S)) ∧
          ∀ x ∈ S, (A '' ball H (2*(3*r+1)) x).ncard ≤ k

lemma prime_of_patching (h : Patching) : PrimeTest := by
  intro f r hr
  obtain ⟨d, s, hd, hf, _, hp⟩ := h f r hr
  refine ⟨d, ?_⟩
  intro k hk U hu he hl K hF hpr hm hb
  apply partition_of_local (hd.trans hk)
  by_contra hn
  have ht := trap_of_failure (hd.trans hk) hn
  obtain ⟨H, C, S, hc, hsize, _, hsmall, hbig⟩ :=
    ht.disagreement (hF s) (hf.trans hk)
  obtain ⟨A, ha, hac, has, hw⟩ := hp k hk U K hF hpr hm hb H C S hc hsize hsmall
  obtain ⟨x, hx, _, _, _, _, ht', _⟩ := hbig A ha hac has
  exact not_lt_of_ge (hw x hx) ht'

section Refining
variable [Finite V] [Nonempty V]

lemma LocalBound.refine (h : LocalBound G r k) {C : V → V} {d : ℕ}
    (hc : (Set.range C).ncard ≤ d) {m : ℕ} (hm : k ≤ m) (hdm : d*k ≤ m) :
    ∃ A, Attained G r m A ∧ Finer A C ∧ (Set.range A).ncard ≤ d := by
  obtain ⟨t, P, hi, ht, hs⟩ := h
  let Q := fun i => combine C (P i)
  refine ⟨Q (Fin.last t), ⟨t, Q, ?_, rfl, ?_⟩, combine_left _ _, ?_⟩
  · exact fun x y he => hi (combine_eq.mp he).2
  · intro i
    refine ⟨fun x y he => combine_eq.mpr
      ⟨(combine_eq.mp he).1, (hs i).1 x y (combine_eq.mp he).2⟩, ?_⟩
    intro x y he hn
    have hne : P i.castSucc x ≠ P i.castSucc y := fun h =>
      hn (combine_eq.mpr ⟨(combine_eq.mp he).1, h⟩)
    obtain ⟨H, hC, hf, hw⟩ := (hs i).2 x y (combine_eq.mp he).2 hne
    have hwidth : ∀ v, (P i.castSucc '' ball H r v).ncard ≤ k →
        (Q i.castSucc '' ball H r v).ncard ≤ m :=
      fun _ hv => (combine_count _ _ _).trans ((Nat.mul_le_mul hc hv).trans hdm)
    exact ⟨H, hC.finer (combine_right _ _), flip_mono hf hm, hw.imp (hwidth x) (hwidth y)⟩
  · rw [← image_univ]
    exact (count_by _ _ C (Set.range C) (fun _ _ => Set.mem_range_self _)
      (fun x _ y _ he => combine_eq.mpr ⟨he, ht x y⟩)).trans hc

lemma tag_set (C : V → V) (S : Set V) :
    ∃ A, Finer A C ∧ (∀ u v, A u = A v → (u ∈ S ↔ v ∈ S)) ∧
      (Set.range A).ncard ≤ 2 * (Set.range C).ncard := by
  classical
  let f := fun v => (decide (v ∈ S), C v)
  refine ⟨code f, fun x y he => congrArg Prod.snd (code_eq.mp he), ?_, ?_⟩
  · intro u v he
    have h := congrArg Prod.fst (code_eq.mp he)
    simpa [f] using h
  · rw [← image_univ]
    refine le_trans (count_by _ _ f ((univ : Set Bool) ×ˢ Set.range C)
      (fun x _ => ⟨trivial, Set.mem_range_self _⟩) (fun _ _ _ _ h => code_eq.mpr h)) ?_
    simp

end Refining

def UniformConverse : Prop :=
  ∀ (f : ℕ → ℕ) (r : ℕ), ∃ k : ℕ, ∀ n (G : SimpleGraph (Fin (n + 1))),
    (∀ s, HasFlipWidth G s (f s)) → HasMergeWidth G r k

theorem uniform_local (h : UniformConverse) (f : ℕ → ℕ) (R : ℕ) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (U : Type) [Finite U] [Nonempty U] [LinearOrder U]
      (K : SimpleGraph U), (∀ s, HasFlipWidth K s (f s)) → LocalBound K (2*R) b := by
  obtain ⟨m, hm⟩ := h f (3*(2*R)+1)
  let a := m * 2 ^ m
  refine ⟨a + 2 ^ a, (Nat.one_le_two_pow).trans (Nat.le_add_left _ _), ?_⟩
  intro U hu hn hl K hf
  let _ := Fintype.ofFinite U
  have hpos : 0 < Fintype.card U := Fintype.card_pos
  let n := Fintype.card U - 1
  let e : U ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (by unfold n; omega)
  have hsmall := hm n (K.comap e.symm) (fun s => restrict_game (hf s) e.symm e.symm.injective)
  have hp : PartitionBound K (3*(2*R)+1) m := renumber_partition e (partition_of_merge hsmall)
  have hlocal : LocalBound K (2*R) (a + 2 ^ a) := local_of_merge (merge_of_partition hp)
  exact hlocal

theorem noTrap_of_uniform (h : UniformConverse) : NoPrimeTrap := by
  intro f r _
  obtain ⟨b, hb, hL⟩ := uniform_local h f (3*r+1)
  refine ⟨b, hb, ?_⟩
  intro k hk U hu hn hl K hf _ _ _ T ht
  exact ht.excludes (hb.trans hk) ((hL U K hf).mono hk)

theorem patching_of_uniform (h : UniformConverse) : Patching := by
  intro f r _
  let s := 2*(3*r+1)
  obtain ⟨b, hb, hL⟩ := uniform_local h f (3*r+1)
  let d := b + 2*f s + 2*f s*b
  refine ⟨d, s, by unfold d; omega, by unfold d; omega, le_rfl, ?_⟩
  intro k hk U hu hn hl K hf _ _ _ H C S _ hc _
  obtain ⟨D, hdc, hds, hsize⟩ := tag_set C S
  have hd := hsize.trans (Nat.mul_le_mul_left 2 hc)
  have hk1 : b ≤ k := by unfold d at hk; omega
  have hk2 : 2*f s*b ≤ k := by unfold d at hk; omega
  obtain ⟨A, ha, had, hw⟩ := (hL U K hf).refine hd hk1 hk2
  refine ⟨A, ha, fun u v he => hdc _ _ (had u v he),
    fun u v he => hds _ _ (had u v he), ?_⟩
  intro x _
  exact (ncard_le_ncard (image_subset_range _ _)).trans
    (hw.trans (by unfold d at hk; omega))

theorem uniform_of_prime (h : PrimeTest) : UniformConverse := by
  intro f r
  by_cases hr : r = 0
  · subst r
    exact ⟨1, fun _ G _ => merge_zero G⟩
  obtain ⟨d, hd⟩ := h f r (Nat.pos_of_ne_zero hr)
  let m := flipSparseCost r d (f (3*(3*r+1+1))) d
  let k := max (d+1) m
  have hk : 1 ≤ k := le_trans (Nat.le_add_left 1 d) (le_max_left _ _)
  refine ⟨k * 2 ^ k, ?_⟩
  intro n G hf
  apply merge_of_partition
  by_contra hn
  obtain ⟨W, hw, he, hl, J, hJ, hp, hm, hj⟩ := minimal_witness f hk hf hn
  let _ : Finite W := hw
  let _ : Nonempty W := he
  let _ : LinearOrder W := hl
  apply hj
  apply hd k (le_trans (Nat.le_succ d) (le_max_left _ _)) W J hJ hp hm
  intro H hflip hno
  have hbound : PartitionBound J (3*r+1) m := partition_flip hflip
    (sparse_partition (sparse_of_noBiclique hno) (flip_game hflip (hJ _)))
  obtain ⟨t, P, hi, ht, hs⟩ := hbound
  exact hj ⟨t, P, hi, ht, fun i => ⟨(hs i).1,
    fun v => ((hs i).2 v).trans (le_max_right _ _)⟩⟩

theorem from_dense (h : DenseTest) : UniformConverse := by
  intro f r
  by_cases hr : r = 0
  · subst r
    exact ⟨1, fun _ G _ => merge_zero G⟩
  let c := fun i => flipSparseCost r i (f (3*(3*r+1+1))) i
  let b := fun i => max i (c i * 2 ^ c i)
  by_contra! hbad
  choose n F hF hneg using fun i => hbad (b i)
  have hd : ∀ i H, IsFlip (F i) H i → ¬ NoBiclique H i := by
    intro i H hf hb
    exact hneg i (merge_mono (flip_sparse_merge (r := r) hf hb (hF i _))
      (le_max_right _ _))
  obtain ⟨i, hi⟩ := h f r (Nat.pos_of_ne_zero hr) n F hF hd
  exact hneg i (merge_mono hi (le_max_left _ _))

theorem dense_of_uniform (h : UniformConverse) : DenseTest := by
  intro f r _ n F hF _
  obtain ⟨k, hk⟩ := h f r
  exact ⟨k, hk (n k) (F k) (hF k)⟩

end Width

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/arxiv-2502.18065.R1.lean#L64-L67 (via LTS Wiki)
theorem Width.solution_of_dense (hd : Width.DenseTest) : type_of% @OMA.S_arxiv_2502_18065.main := by
  have hBack : ∀ n (G : SimpleGraph (Fin (n + 1))) r k,
      HasMergeWidth G (2 * r) k → HasFlipWidth G r (k + 2 ^ k) := by
    exact Width.from_merge
  have hForw : Width.UniformConverse := by
    intro f r
    exact Width.from_dense hd f r
  intro C
  constructor
  · intro h r
    choose f hf using h
    obtain ⟨k, hk⟩ := hForw f r
    exact ⟨k, fun n G hC => hk n G (fun s => hf s n G hC)⟩
  · intro h r
    obtain ⟨k, hk⟩ := h (2 * r)
    exact ⟨k + 2 ^ k, fun n G hC => hBack n G r k (hk n G hC)⟩

theorem Width.solution_of_noTrap (h : Width.NoPrimeTrap) :
    type_of% @OMA.S_arxiv_2502_18065.main :=
  Width.solution_of_dense
    (Width.dense_of_uniform (Width.uniform_of_prime (Width.prime_of_noTrap h)))

theorem Width.exact_reduction :
    (type_of% @OMA.S_arxiv_2502_18065.main) ↔ Width.NoPrimeTrap := by
  refine ⟨?_, Width.solution_of_noTrap⟩
  intro h
  apply Width.noTrap_of_uniform
  intro f r
  let C := fun (n : ℕ) (G : SimpleGraph (Fin (n+1))) => ∀ s, HasFlipWidth G s (f s)
  have hf : ∀ s, ∃ k, ∀ n G, C n G → HasFlipWidth G s k :=
    fun s => ⟨f s, fun _ _ hG => hG s⟩
  exact (h C).mp hf r

theorem Width.patching_reduction :
    (type_of% @OMA.S_arxiv_2502_18065.main) ↔ Width.Patching := by
  constructor
  · intro h
    exact Width.patching_of_uniform
      (Width.uniform_of_prime (Width.prime_of_noTrap (Width.exact_reduction.mp h)))
  · intro h
    exact Width.solution_of_dense
      (Width.dense_of_uniform (Width.uniform_of_prime (Width.prime_of_patching h)))

namespace Width
open Set
variable {V : Type} [Nonempty V] [Finite V] {G H : SimpleGraph V}
variable {k m r d : ℕ}

-- The higher attachment types, damping strategy and symmetrization are
-- inspired by https://arxiv.org/abs/2611.06804, Sections 5 through 8.
-- Here the levels are optimized simultaneously. Each pair of successive
-- sets has a monotone budget for splitting classes, adding separated
-- representatives and sampling inside a single coarse class. This keeps
-- the bound independent of the number of levels.

-- Finite-valued matrices which depend only on boundedly many colors
-- beyond a bounded distance in every game position.
def Far {α : Type} (H : SimpleGraph V) (d : ℕ) (C : V → V) (F : V → V → α) :=
  ∀ x y u v, C x = C u → C y = C v →
    ¬ Within H d x y → ¬ Within H d u v → F x y = F u v

def Controlled {α : Type} (H : SimpleGraph V) (d k : ℕ) (F : V → V → α) :=
  ∃ C : V → V, (range C).ncard ≤ k ∧ Far H d C F

lemma range_combine (P Q : V → V) :
    (range (combine P Q)).ncard ≤ (range P).ncard * (range Q).ncard := by
  simpa using combine_local P Q univ

omit [Finite V] in
lemma code_bound {α : Type} [Finite α] (f : V → α) :
    (range (code f)).ncard ≤ Nat.card α := by
  rw [← image_univ, ← Set.ncard_univ]
  exact count_by _ _ f univ (fun _ _ => trivial) (fun _ _ _ _ h => code_eq.mpr h)

omit [Finite V] in
lemma bounded_code {α : Type} (f : V → α) (S : Set α) [Finite α]
    (h : ∀ x, f x ∈ S) : (range (code f)).ncard ≤ S.ncard := by
  rw [← image_univ]
  exact count_by _ _ f S (fun _ _ => h _) (fun _ _ _ _ h => code_eq.mpr h)

omit [Nonempty V] [Finite V] in
lemma Controlled.postcompose {α β : Type} {F : V → V → α}
    (h : Controlled H d k F) (g : α → β) :
    Controlled H d k (fun x y => g (F x y)) := by
  obtain ⟨C, hC, hf⟩ := h
  exact ⟨C,hC,fun x y u v a b c e => congrArg g (hf x y u v a b c e)⟩

omit [Nonempty V] [Finite V] in
lemma Controlled.symm {α : Type} {F : V → V → α}
    (h : Controlled H d k F) : Controlled H d k (fun x y => F y x) := by
  obtain ⟨C, hC, hf⟩ := h
  exact ⟨C,hC,fun x y u v a b c e =>
    hf y x v u b a (fun h => c (within_symm h)) (fun h => e (within_symm h))⟩

omit [Nonempty V] [Finite V] in
lemma Controlled.mono {α : Type} {F : V → V → α} (h : Controlled H d k F)
    (hd : d ≤ r) : Controlled H r k F := by
  obtain ⟨C, hC, hf⟩ := h
  exact ⟨C,hC,fun x y u v a b c e =>
    hf x y u v a b (fun h => c (within_mono_radius hd h))
      (fun h => e (within_mono_radius hd h))⟩

omit [Nonempty V] [Finite V] in
lemma controlled_entry (hf : IsFlip G H k) : Controlled H 1 k (entry G) := by
  obtain ⟨C, b, hc, h⟩ := hf
  refine ⟨C,hc,?_⟩
  intro x y u v hx hy h1 h2
  have hn : x ≠ y := by rintro rfl; exact h1 (stays _ _)
  have hm : u ≠ v := by rintro rfl; exact h2 (stays _ _)
  have hxy := h x y hn
  have huv := h u v hm
  have hx' : ¬ H.Adj x y := fun e => h1 (direct e)
  have hu' : ¬ H.Adj u v := fun e => h2 (direct e)
  rw [hx, hy] at hxy
  classical
  simp only [entry, Prod.mk.injEq, decide_eq_decide]
  refine ⟨iff_of_false hn hm, ?_⟩
  cases he : b (C u) (C v) <;> simp [he] at hxy huv <;> tauto

-- Each color is either too large to be covered by two d-balls, or
-- can be divided into two pieces of diameter at most 2d.
lemma split_colors (H : SimpleGraph V) (d : ℕ) (C : V → V) :
    ∃ D : V → V, Finer D C ∧ (range D).ncard ≤ (range C).ncard * 2 ∧
      ∀ x y a, ¬ Within H (4*d) x y →
        (∃ z, D z = D a ∧ ¬ Within H d x z) →
        (∃ z, D z = D a ∧ ¬ Within H d y z) →
        ∃ z, D z = D a ∧ ¬ Within H d x z ∧ ¬ Within H d y z := by
  classical
  let B := fun c u v => ∀ z, C z = c → Within H d u z ∨ Within H d v z
  have hh : ∀ c, ∃ u v, (∃ a b, B c a b) → B c u v := by
    intro c
    by_cases h : ∃ a b, B c a b
    · obtain ⟨u,v,h⟩ := h
      exact ⟨u,v,fun _ => h⟩
    · exact ⟨c,c,fun e => (h e).elim⟩
  choose u v huv using hh
  let L := fun c z => (∃ a b, B c a b) ∧ Within H d (u c) z
  let f := fun z => (C z, decide (L (C z) z))
  let D := code f
  have he : ∀ z a, D z = D a ↔ C z = C a ∧
      (L (C a) z ↔ L (C a) a) := by
    intro z a
    simp only [D, code_eq, f, Prod.mk.injEq, decide_eq_decide]
    exact and_congr_right fun h => by rw [h]
  refine ⟨D, fun z a h => ((he z a).mp h).1, ?_, ?_⟩
  · refine (bounded_code f (range C ×ˢ (univ : Set Bool))
      (fun z => ⟨mem_range_self _, trivial⟩)).trans ?_
    simp
  intro x y a hfar hx hy
  by_contra! hn
  have hc : ∃ b e, B (C a) b e := by
    by_contra hno
    have ha : ∀ z, ¬ L (C a) z := fun _ hh' => hno hh'.1
    exact hno ⟨x,y,fun z hz => or_iff_not_imp_left.mpr
      (hn z ((he z a).mpr ⟨hz, iff_of_false (ha z) (ha a)⟩))⟩
  obtain ⟨b,hb,hnx⟩ := hx
  obtain ⟨c,hc',hny⟩ := hy
  have hby := hn b hb hnx
  have hcx : Within H d x c := Classical.byContradiction fun h => hny (hn c hc' h)
  have hb' := (he _ _).mp hb
  have hc'' := (he _ _).mp hc'
  simp only [L, hc, true_and] at hb' hc''
  have hbc : Within H (d+d) c b := by
    by_cases ha : Within H d (u (C a)) a
    · exact within_trans (within_symm (hc''.2.mpr ha)) (hb'.2.mpr ha)
    · exact within_trans (within_symm ((huv _ hc c hc''.1).resolve_left (mt hc''.2.mp ha)))
        ((huv _ hc b hb'.1).resolve_left (mt hb'.2.mp ha))
  exact hfar (within_mono_radius (by omega) (within_trans (within_trans hcx hbc) (within_symm hby)))

def mixCost (k l a b : ℕ) := k*l * (2^(k*l*2*(2*a)) * 2^(k*l*2*(2*b)))

def mix {α β : Type} (F : V → V → α) (J : V → V → β) (x y : V) : Set (α × β) :=
  range fun z => (F x z, J z y)

lemma Controlled.mix {α β : Type} [Finite α] [Finite β] {F : V → V → α} {J : V → V → β}
    (h : Controlled H d k F) (h' : Controlled H d m J) :
    Controlled H (4*d) (mixCost k m (Nat.card α) (Nat.card β)) (Width.mix F J) := by
  classical
  obtain ⟨C, hc, hf⟩ := h
  obtain ⟨E, he, hg⟩ := h'
  let K := combine C E
  have hk : (range K).ncard ≤ k*m := (range_combine C E).trans (Nat.mul_le_mul hc he)
  obtain ⟨D, hD, hd, ha⟩ := split_colors H d K
  have hD' := hd.trans (Nat.mul_le_mul_right 2 hk)
  let A := fun (x z : V) => (D z, decide (Within H d x z), F x z)
  let B := fun (x z : V) => (D z, decide (Within H d x z), J z x)
  let P := combine K (combine (code fun x => range (A x)) (code fun x => range (B x)))
  have bd : ∀ (γ : Type) [Finite γ] (M : V → V → γ),
      (range (code fun x => range (fun z => (D z, decide (Within H d x z), M x z)))).ncard
        ≤ 2^(k*m*2*(2*Nat.card γ)) := by
    intro γ _ M
    refine (bounded_code _ (𝒫 (range D ×ˢ (univ : Set (Bool × γ)))) ?_).trans ?_
    · rintro x _ ⟨z,rfl⟩
      exact ⟨mem_range_self _, trivial⟩
    · rw [ncard_powerset, ncard_prod, Set.ncard_univ, Nat.card_prod]
      exact Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul hD' (by simp))
  refine ⟨P,(range_combine _ _).trans (Nat.mul_le_mul hk
    ((range_combine _ _).trans (Nat.mul_le_mul (bd α F) (bd β (fun x y => J y x))))),?_⟩
  have sub : ∀ x y u v, P x = P u → P y = P v → ¬ Within H (4*d) x y →
      ¬ Within H (4*d) u v → Width.mix F J x y ⊆ Width.mix F J u v := by
    rintro x y u v hx hy hn hn' _ ⟨z,rfl⟩
    obtain ⟨k1, h1⟩ := combine_eq.mp hx
    obtain ⟨k2, h2⟩ := combine_eq.mp hy
    have a1 : range (A x) = range (A u) := (code_eq (f := fun z => range (A z))).mp (combine_eq.mp h1).1
    have a2 : range (B y) = range (B v) := (code_eq (f := fun z => range (B z))).mp (combine_eq.mp h2).2
    obtain ⟨a,ea⟩ := show A x z ∈ range (A u) by rw [← a1]; exact mem_range_self _
    obtain ⟨b,eb⟩ := show B y z ∈ range (B v) by rw [← a2]; exact mem_range_self _
    simp only [A, B, Prod.mk.injEq, decide_eq_decide] at ea eb
    have hxz : ¬ Within H d x z → ∀ w, D w = D z → ¬ Within H d u w → F u w = F x z :=
      fun nh w ew nh' => hf _ _ _ _ (combine_left _ _ _ _ k1.symm)
        (combine_left _ _ _ _ (hD _ _ ew)) nh' nh
    have hyz : ¬ Within H d y z → ∀ w, D w = D z → ¬ Within H d v w → J w v = J z y :=
      fun nh w ew nh' => hg _ _ _ _ (combine_right _ _ _ _ (hD _ _ ew))
        (combine_right _ _ _ _ k2.symm) (fun e => nh' (within_symm e)) (fun e => nh (within_symm e))
    have no : ∀ s t w, ¬ Within H (4*d) s t → Within H d s w → ¬ Within H d t w :=
      fun _ _ _ hst es et => hst (within_mono_radius (by omega) (within_trans es (within_symm et)))
    by_cases hzx : Within H d x z
    · refine ⟨a, Prod.ext ea.2.2 (hyz (no _ _ _ hn hzx) a ea.1
        (no _ _ _ hn' (ea.2.1.mpr hzx)))⟩
    by_cases hzy : Within H d y z
    · refine ⟨b, Prod.ext (hxz hzx b eb.1 ?_) eb.2.2⟩
      exact fun e => no _ _ _ hn' e (eb.2.1.mpr hzy)
    obtain ⟨w,ew,huw,hvw⟩ := ha u v z hn' ⟨a,ea.1,mt ea.2.1.mp hzx⟩
      ⟨b,eb.1,mt eb.2.1.mp hzy⟩
    exact ⟨w, Prod.ext (hxz hzx w ew huw) (hyz hzy w ew hvw)⟩
  exact fun x y u v hx hy hn hn' => Subset.antisymm (sub x y u v hx hy hn hn')
    (sub u v x y hx.symm hy.symm hn' hn)


noncomputable def query {α : Type} (F : V → V → α) (A : Set V) :=
  code (fun x (y : A) => F x y.1)

omit [Finite V] in
lemma query_eq {α : Type} {F : V → V → α} {A : Set V} {x y : V} :
    query F A x = query F A y ↔ ∀ z ∈ A, F x z = F y z := by
  rw [query, code_eq]
  exact ⟨fun h z hz => congrFun h ⟨z,hz⟩, fun h => funext fun z => h z z.2⟩

lemma query_mono {α : Type} {F : V → V → α} {A B : Set V} (h : A ⊆ B) :
    Finer (query F B) (query F A) :=
  fun _ _ e => query_eq.mpr (fun z hz => query_eq.mp e z (h hz))

lemma query_size {α : Type} [Finite α] (F : V → V → α) (A : Set V) :
    (range (query F A)).ncard ≤ (Nat.card α)^A.ncard := by
  refine (code_bound _).trans ?_
  rw [Nat.card_fun]
  exact le_rfl

def traceCost (a b : ℕ) := 2 * (b * a^b) + a^b

lemma trace_control {α : Type} [Finite α] [Nonempty α] {F : V → V → α}
    (hw : HasFlipWidth G (d+d) k) (hk : k ≤ m)
    (hc : ∀ J, IsFlip G J k → Controlled J d m F) (A : Set V) :
    (range (query F A)).ncard ≤ traceCost (Nat.card α) m * (A.ncard+1) := by
  classical
  let a := Nat.card α
  let q := traceCost a m
  have ha : 1 ≤ a := Nat.card_pos
  suffices ∀ n : ℕ, ∀ B : Set V, B.ncard = n → (range (query F B)).ncard ≤ q*(n+1)
    from this _ A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hb
    by_cases hsmall : B.ncard ≤ m
    · exact (query_size F _).trans ((Nat.pow_le_pow_right ha hsmall).trans
        ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right q (Nat.succ_pos n))))
    obtain ⟨J,hJ,hbig⟩ := marked_flip hw B ((positive_width hw).trans_le hk) (lt_of_not_ge hsmall)
    obtain ⟨C,hC,hf⟩ := hc J hJ
    obtain ⟨x,⟨hx,hxb⟩,y,⟨hy,hyb⟩,hne,heq⟩ :=
      exists_ne_map_eq_of_ncard_lt_of_maps_to (hC.trans_lt hbig)
        (fun z _ => mem_range_self (f := C) z)
    have localBound : ∀ z, (B ∩ ball J (d+d) z).ncard ≤ m →
        (query F B '' ball J d z).ncard ≤ m*a^m := by
      intro z hz
      let L := B ∩ ball J (d+d) z
      refine le_trans (count_by _ _ (fun u => (C u, query F L u)) (range C ×ˢ range (query F L))
        (fun _ _ => ⟨mem_range_self _, mem_range_self _⟩) ?_) ?_
      · intro u hu v hv h
        obtain ⟨h1,h2⟩ := Prod.mk.inj h
        apply query_eq.mpr
        intro t ht
        by_cases e : t ∈ L
        · exact query_eq.mp h2 _ e
        exact hf u t v t h1 rfl (fun e' => e ⟨ht,within_trans hu e'⟩)
          (fun e' => e ⟨ht,within_trans hv e'⟩)
      · rw [ncard_prod]
        exact Nat.mul_le_mul hC ((query_size F L).trans (Nat.pow_le_pow_right ha hz))
    let T := ball J d x ∪ ball J d y
    have cout : (query F B '' Tᶜ).ncard ≤ (range (query F (B \ {x}))).ncard := by
      apply count_by _ _ _ _ (fun _ _ => mem_range_self _)
      intro u hu v hv e
      have ee : ∀ w ∈ Tᶜ, F w x = F w y := fun w hw' =>
        hf w x w y rfl heq (fun h => hw' (Or.inl (within_symm h)))
          (fun h => hw' (Or.inr (within_symm h)))
      apply query_eq.mpr
      intro z hz
      by_cases hzx : z = x
      · subst z
        exact (ee u hu).trans ((query_eq.mp e y ⟨hy,hne.symm⟩).trans (ee v hv).symm)
      exact query_eq.mp e _ ⟨hz,hzx⟩
    have lt : (B \ {x}).ncard < n := hb ▸ Set.ncard_sdiff_singleton_lt_of_mem hx
    have c := cout.trans ((ih _ lt _ rfl).trans (Nat.mul_le_mul_left q lt))
    rw [← image_univ, ← union_compl_self T, image_union, Nat.mul_succ]
    have ct : (query F B '' T).ncard ≤ q := by
      rw [show T = ball J d x ∪ ball J d y from rfl, image_union]
      apply (ncard_union_le _ _).trans
      have h1 := localBound _ hxb
      have h2 := localBound _ hyb
      unfold q traceCost
      omega
    exact (ncard_union_le _ _).trans (by rw [Nat.add_comm]; exact Nat.add_le_add c ct)


abbrev Bits := Bool × Bool

noncomputable def same (P : V → V) (x y : V) : Bool := by
  classical
  exact decide (P x = P y)

omit [Nonempty V] [Finite V] in
lemma same_iff {P : V → V} {x y : V} : same P x y = true ↔ P x = P y := by
  classical
  simp [same]

lemma control_query {α : Type} [Finite α] {F : V → V → α} (hc : Controlled H d k F) :
    Controlled H (4*d) (mixCost k k (Nat.card α) (Nat.card α))
      (same (query F univ)) := by
  classical
  let f := fun S : Set (α × α) => decide (∀ p ∈ S, p.1 = p.2)
  have he : same (query F univ) = fun x y => f (mix F (fun a b => F b a) x y) := by
    funext x y
    simp [f, mix, same, query_eq]
    exact ⟨fun h _ z hz => hz.symm.trans (h z), fun h z => h _ z rfl⟩
  rw [he]
  exact (hc.mix hc.symm).postcompose f

lemma control_marks (hf : IsFlip G H k) (A : Set V) :
    Controlled H (4*1) (mixCost (k*2) (k*2) (Nat.card Bits) (Nat.card Bits))
      (same (marks G A)) := by
  classical
  let F := fun x y => if y ∈ A then entry G x y else (false,false)
  have hm : same (marks G A) = same (query F univ) := by
    funext x y
    simp only [same, decide_eq_decide, marks_eq, query_eq, mem_univ, forall_const]
    constructor
    · intro h z
      by_cases hz : z ∈ A <;> simp [F,hz,h]
    · intro h z hz
      simpa [F,hz] using h z
  rw [hm]
  apply control_query
  obtain ⟨C,hc,h⟩ := controlled_entry hf
  obtain ⟨P,hp,ht,hs⟩ := tag_set C A
  refine ⟨P, hs.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hc), ?_⟩
  intro x y u v hx hy hn hn'
  simp only [F, ht y v hy, h x y u v (hp _ _ hx) (hp _ _ hy) hn hn']

noncomputable def attRows (G : SimpleGraph V) (P : V → V) (x y : V) : Set Bits :=
  entry G x '' {z | P z = P y}

noncomputable def up (G : SimpleGraph V) (P : V → V) := query (attRows G P) univ

lemma up_eq {P : V → V} {x y : V} :
    up G P x = up G P y ↔ ∀ z, attRows G P x z = attRows G P y z := by
  simp [up,query_eq]

lemma up_move {P : V → V} {x y : V} (e : up G P x = up G P y) (z : V) :
    ∃ w, P w = P z ∧ entry G y w = entry G x z := by
  have h : entry G x z ∈ attRows G P x z := ⟨z,rfl,rfl⟩
  rw [up_eq.mp e z] at h
  exact h

lemma up_finer (G : SimpleGraph V) (P : V → V) : Finer (up G P) P := by
  classical
  intro x y h
  obtain ⟨w, hw, he⟩ := up_move h x
  have hy : y = w := by simpa [entry] using congrArg Prod.fst he
  exact hw.symm.trans (congrArg P hy.symm)

lemma up_mono {P Q : V → V} (h : Finer P Q) : Finer (up G P) (up G Q) := by
  have hs : ∀ a b, up G P a = up G P b → ∀ z, attRows G Q a z ⊆ attRows G Q b z := by
    rintro a b hab z _ ⟨w,hw,rfl⟩
    obtain ⟨v,hv,he⟩ := up_move hab w
    exact ⟨v, (h v w hv).trans hw, he⟩
  exact fun a b he => up_eq.mpr fun z => Subset.antisymm (hs a b he z) (hs b a he.symm z)

lemma control_attach (hf : IsFlip G H k) {P : V → V} (hc : Controlled H d m (same P)) :
    Controlled H (4*(d+1)) (mixCost k m (Nat.card Bits) (Nat.card Bool)) (attRows G P) := by
  let f := fun S : Set (Bits × Bool) => {p | (p,true) ∈ S}
  have he : attRows G P = fun x y => f (mix (entry G) (same P) x y) := by
    funext x y
    ext p
    simp [attRows, f, mix, same_iff, and_comm]
  rw [he]
  exact (((controlled_entry hf).mono (show 1 ≤ d+1 by omega)).mix
    (hc.mono (Nat.le_succ d))).postcompose f


variable [LinearOrder V]

noncomputable def seed (G : SimpleGraph V) (A : Set V) :=
  marks G (A ∪ samples (marks G A))

noncomputable def rich (G : SimpleGraph V) (A : Set V) : ℕ → V → V
  | 0 => seed G A
  | r+1 => up G (rich G A r)

omit [Finite V] in
lemma seed_marks (G : SimpleGraph V) (A : Set V) :
    Finer (seed G A) (marks G A) := marks_finer subset_union_left

omit [Finite V] in
lemma seed_mono {A B : Set V} (hab : A ⊆ B) :
    Finer (seed G B) (seed G A) :=
  marks_finer (union_subset_union hab (samples_nested (marks_finer hab)))

lemma rich_seed (G : SimpleGraph V) (A : Set V) (r : ℕ) :
    Finer (rich G A r) (seed G A) := by
  induction r with
  | zero => exact fun _ _ h => h
  | succ r ih => exact fun x y h => ih x y (up_finer G (rich G A r) x y h)

lemma rich_mono {A B : Set V} (hab : A ⊆ B) (r : ℕ) :
    Finer (rich G B r) (rich G A r) := by
  induction r with
  | zero => exact seed_mono hab
  | succ r ih => exact up_mono ih

lemma rich_marks (G : SimpleGraph V) (A : Set V) (r : ℕ) :
    Finer (rich G A r) (marks G A) :=
  fun x y h => seed_marks G A x y (rich_seed G A r x y h)

def profile (G : SimpleGraph V) (f : ℕ → ℕ) := ∀ i, HasFlipWidth G i (f i)

lemma rich_control (r : ℕ) :
    ∃ d : ℕ, ∀ k : ℕ, ∃ m : ℕ, ∀ (V : Type) [Nonempty V] [Finite V] [LinearOrder V]
      (G H : SimpleGraph V), IsFlip G H k → ∀ A, Controlled H d m (same (rich G A r)) := by
  induction r with
  | zero =>
    refine ⟨4*1, fun k => ⟨_, fun _ _ _ _ _ _ h A => control_marks h _⟩⟩
  | succ r ih =>
    obtain ⟨d,h⟩ := ih
    refine ⟨4*(4*(d+1)), ?_⟩
    intro k
    obtain ⟨m,hm⟩ := h k
    refine ⟨mixCost (mixCost k m (Nat.card Bits) (Nat.card Bool)) (mixCost k m (Nat.card Bits) (Nat.card Bool)) (Nat.card (Set Bits)) (Nat.card (Set Bits)), ?_⟩
    intro U _ _ _ K J hf A
    exact control_query (control_attach hf (hm U K J hf A))

omit [Nonempty V] in
lemma samples_size (P : V → V) : (samples P).ncard = (range P).ncard := by
  rw [← (samples_inj P).ncard_image]
  congr 1
  exact Subset.antisymm (image_subset_range _ _) (by
    rintro _ ⟨x,rfl⟩
    exact sample_exists P x)

def Growth (G : SimpleGraph V) (r b : ℕ) :=
  ∀ A, (range (rich G A r)).ncard ≤ b*(A.ncard+1)

lemma rich_growth (f : ℕ → ℕ) (r : ℕ) :
    ∃ b : ℕ, ∀ (V : Type) [Nonempty V] [Finite V] [LinearOrder V]
      (G : SimpleGraph V), profile G f → Growth G r b := by
  induction r with
  | zero =>
    let a := 2 * (f 2 * 4^(f 2))
    let c := 4^(f 2)
    refine ⟨a*(1+a+c)+c, ?_⟩
    intro U _ _ _ K hf A
    have h1 : (range (marks K A)).ncard ≤ a*A.ncard+c := by
      simpa only [image_univ] using linear_traces (hf 2) A
    have h2 : (A ∪ samples (marks K A)).ncard ≤ (1+a+c)*(A.ncard+1) := by
      apply (ncard_union_le _ _).trans
      rw [samples_size]
      nlinarith
    have h3 := linear_traces (hf 2) (A ∪ samples (marks K A))
    rw [image_univ] at h3
    refine h3.trans ?_
    change a * _ + c ≤ _
    nlinarith [Nat.mul_le_mul_left a h2]
  | succ r ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨d,hd⟩ := rich_control r
    let s := 4*(d+1)
    let k := f (s+s)
    obtain ⟨m,hm⟩ := hd k
    let q := mixCost k m (Nat.card Bits) (Nat.card Bool)
    let c := traceCost (Nat.card (Set Bits)) (q+k)
    refine ⟨c*(b+1), ?_⟩
    intro U _ _ _ K hf A
    let P := rich K A r
    have hc : ∀ J, IsFlip K J k → Controlled J s (q+k) (attRows K P) := by
      intro J hj
      obtain ⟨C,hC,hf'⟩ := control_attach hj (hm U K J hj A)
      exact ⟨C,hC.trans (Nat.le_add_right _ _),hf'⟩
    have ht := trace_control (hf (s+s)) (Nat.le_add_left k q) hc (samples P)
    have pf : Finer (query (attRows K P) (samples P)) (up K P) := by
      intro x y he
      apply up_eq.mpr
      intro z
      obtain ⟨w,hw,hwz⟩ := sample_exists P z
      simpa only [attRows, hwz] using query_eq.mp he w hw
    have h0 := finer_count pf univ
    rw [image_univ,image_univ] at h0
    rw [samples_size] at ht
    refine (h0.trans ht).trans ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left c (by
      have h : (range P).ncard ≤ b*(A.ncard+1) := hb U K hf A
      rw [Nat.add_mul, one_mul]
      omega)


-- Packing on a fixed set of coordinates. First bound the number of edges
-- of the one-inclusion graph on any set of distinct traces.
def oneDiff (G : SimpleGraph V) (A : Set V) (x y : V) :=
  ∃ z ∈ A, entry G x z ≠ entry G y z ∧
    ∀ w ∈ A, w ≠ z → entry G x w = entry G y w

def edges (G : SimpleGraph V) (A S : Set V) : Set (V × V) :=
  {p | p.1 ∈ S ∧ p.2 ∈ S ∧ oneDiff G A p.1 p.2}

def lossCost (k : ℕ) := (4*(k*4^k))^2 + 4^k

lemma edge_transfer {A S T : Set V} {z : V} (hz : z ∈ A)
    (hi : InjOn (marks G A) S)
    (hT : ∀ u ∉ T, ∀ v ∉ T, marks G (A \ {z}) u = marks G (A \ {z}) v →
        marks G A u = marks G A v) :
    ∃ U ⊆ S, InjOn (marks G (A \ {z})) U ∧
      ((edges G A S).ncard ≤ (edges G (A \ {z}) U).ncard ∨
        U.ncard < S.ncard ∧
        (edges G A S).ncard ≤ (edges G (A \ {z}) U).ncard + (2*(marks G A '' T).ncard)^2) := by
  classical
  let B := A \ {z}
  let P := marks G B
  let f := fun x => Function.invFunOn P S (P x)
  let U := f '' S
  have hf : ∀ x ∈ S, f x ∈ S ∧ P (f x) = P x := fun x hx =>
    Function.invFunOn_pos (f := P) (s := S) ⟨x,hx,rfl⟩
  have hfp : ∀ x y, P x = P y → f x = f y :=
    fun x y e => congrArg (Function.invFunOn P S) e
  have hu : U ⊆ S := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hf x hx).1
  have hui : InjOn P U := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
    exact hfp x y ((hf x hx).2.symm.trans (e.trans (hf y hy).2))
  refine ⟨U,hu,hui,?_⟩
  have sameOf : ∀ x ∈ S, ∀ y ∈ S, P x = P y → entry G x z = entry G y z → x = y := by
    intro x hx y hy he hz'
    apply hi hx hy
    apply marks_eq.mpr
    intro w hw
    by_cases hwz : w = z
    · rwa [hwz]
    exact marks_eq.mp he w ⟨hw,hwz⟩
  by_cases hps : InjOn P S
  · left
    have hs : S = U := Subset.antisymm
      (fun x hx => ⟨x,hx,hps (hf x hx).1 hx (hf x hx).2⟩) hu
    refine ncard_le_ncard ?_
    rintro ⟨x,y⟩ ⟨hx,hy,w,hw,hn,he⟩
    refine ⟨hs ▸ hx,hs ▸ hy,w,⟨hw,?_⟩,hn, fun t ht => he t ht.1⟩
    intro e
    subst w
    exact hn (congrArg (fun x => entry G x z) (hps hx hy
      (marks_eq.mpr (fun t ht => he t ht.1 ht.2))))
  right
  have hlt : U.ncard < S.ncard := by
    refine ncard_lt_ncard ?_
    exact ⟨hu, fun h => hps (hui.mono h)⟩
  let W := {x | x ∈ S ∧ ∃ y ∈ S, P x = P y ∧ x ≠ y}
  have hw : W.ncard ≤ 2*(marks G A '' T).ncard := by
    let g := fun x => Function.invFunOn P T (P x)
    have hgi : ∀ x ∈ W, g x ∈ T ∧ P (g x) = P x := by
      rintro x ⟨hx,y,hy,he,hn⟩
      apply Function.invFunOn_pos
      by_cases h : x ∈ T
      · exact ⟨x,h,rfl⟩
      exact ⟨y,Classical.byContradiction fun hy' => hn (hi hx hy (hT x h y hy' he)),he.symm⟩
    have wb : (W \ T).ncard ≤ (marks G A '' T).ncard := by
      let b := fun x => marks G A (g x)
      have hb : InjOn b (W \ T) := by
        intro x hx y hy h
        exact hi hx.1.1 hy.1.1 (hT x hx.2 y hy.2 (((hgi x hx.1).2.symm).trans
          ((marks_finer sdiff_subset _ _ h).trans (hgi y hy.1).2)))
      rw [← hb.ncard_image]
      exact ncard_le_ncard (by rintro _ ⟨x,hx,rfl⟩; exact ⟨_,(hgi x hx.1).1,rfl⟩)
    have wc : (W ∩ T).ncard ≤ (marks G A '' T).ncard := by
      rw [← (hi.mono (show W ∩ T ⊆ S from fun _ h => h.1.1)).ncard_image]
      exact ncard_le_ncard (image_mono inter_subset_right)
    rw [two_mul, ← ncard_inter_add_ncard_sdiff_eq_ncard W T]
    exact Nat.add_le_add wc wb
  refine ⟨hlt, ?_⟩
  let D := edges G A S \ (W ×ˢ W)
  let F := fun p : V × V => (f p.1, f p.2)
  have dgood : ∀ x y, (x,y) ∈ D → P x ≠ P y ∧ entry G x z = entry G y z ∧
      oneDiff G B x y := by
    rintro x y ⟨⟨hx,hy,w,hw,hn,he⟩,hout⟩
    have hxy : x ≠ y := fun e => hn (congrArg (fun a => entry G a w) e)
    have hp : P x ≠ P y := fun e =>
      hout ⟨⟨hx,y,hy,e,hxy⟩,⟨hy,x,hx,e.symm,hxy.symm⟩⟩
    have hwz : w ≠ z := by
      intro e
      subst w
      exact hp (marks_eq.mpr fun t ht => he t ht.1 ht.2)
    exact ⟨hp, he z hz hwz.symm, w, ⟨hw,hwz⟩,hn,fun t ht => he t ht.1⟩
  have fi : InjOn F D := by
    rintro ⟨x,y⟩ hx ⟨a,b⟩ ha e
    obtain ⟨ex,ey⟩ := Prod.mk.inj e
    have px : P x = P a :=
      (hf x hx.1.1).2.symm.trans ((congrArg P ex).trans (hf a ha.1.1).2)
    have py : P y = P b :=
      (hf y hx.1.2.1).2.symm.trans ((congrArg P ey).trans (hf b ha.1.2.1).2)
    have h1 := (dgood x y hx).2.1
    have h2 := (dgood a b ha).2.1
    have h3 : x = a ∨ y = b := by
      by_contra! h
      exact hx.2 ⟨⟨hx.1.1,a,ha.1.1,px,h.1⟩,⟨hx.1.2.1,b,ha.1.2.1,py,h.2⟩⟩
    rcases h3 with e'|e'
    · subst a
      exact Prod.ext rfl (sameOf y hx.1.2.1 b ha.1.2.1 py (h1.symm.trans h2))
    · subst b
      exact Prod.ext (sameOf x hx.1.1 a ha.1.1 px (h1.trans h2.symm)) rfl
  have fd : D.ncard ≤ (edges G B U).ncard := by
    rw [← fi.ncard_image]
    refine ncard_le_ncard ?_
    rintro _ ⟨⟨x,y⟩,hx,rfl⟩
    obtain ⟨w,hw,hn,he⟩ := (dgood x y hx).2.2
    have h1 := marks_eq.mp (hf x hx.1.1).2
    have h2 := marks_eq.mp (hf y hx.1.2.1).2
    refine ⟨⟨x,hx.1.1,rfl⟩,⟨y,hx.1.2.1,rfl⟩,w,hw,?_,?_⟩
    · exact fun e => hn ((h1 w hw).symm.trans (e.trans (h2 w hw)))
    · exact fun a h t => (h1 a h).trans ((he a h t).trans (h2 a h).symm)
  have sub : edges G A S ⊆ D ∪ W ×ˢ W := fun p h =>
    or_iff_not_imp_right.mpr (fun e => ⟨h,e⟩)
  apply (ncard_le_ncard sub).trans
  apply (ncard_union_le _ _).trans
  rw [ncard_prod, sq]
  exact Nat.add_le_add fd (Nat.mul_le_mul hw hw)

lemma edge_bound (hg : HasFlipWidth G 2 k) (A S : Set V) (hi : InjOn (marks G A) S) :
    (edges G A S).ncard ≤ lossCost k * S.ncard := by
  suffices ∀ n : ℕ, ∀ B : Set V, B.ncard = n → ∀ U, InjOn (marks G B) U →
      (edges G B U).ncard ≤ lossCost k * U.ncard from this _ A rfl S hi
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hB U hU
    by_cases h : B.ncard ≤ k
    · have hc : U.ncard ≤ 4^k := by
        rw [← hU.ncard_image]
        exact (ncard_le_ncard (image_mono (subset_univ U))).trans (marks_small h)
      apply (ncard_le_ncard (show edges G B U ⊆ U ×ˢ U from fun p hp =>
        ⟨hp.1,hp.2.1⟩)).trans
      rw [ncard_prod]
      exact Nat.mul_le_mul_right _ (hc.trans (Nat.le_add_left _ _))
    obtain ⟨z,hz,T,hT,he⟩ := trace_step hg (lt_of_not_ge h)
    obtain ⟨R,hr,hi',ho⟩ := edge_transfer hz hU he
    have hb := ih _ (hB ▸ ncard_sdiff_singleton_lt_of_mem hz) _ rfl R hi'
    rcases ho with ho|⟨hlt,ho⟩
    · exact ho.trans (hb.trans (Nat.mul_le_mul_left _ (ncard_le_ncard hr)))
    have hh : (2*(marks G B '' T).ncard)^2 ≤ lossCost k := by
      apply le_trans _ (Nat.le_add_right _ _)
      exact Nat.pow_le_pow_left (by omega) _
    exact ho.trans ((Nat.add_le_add hb hh).trans
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt))


-- Number the members of each fiber independently, starting at zero.
def bucket (P : V → V) (D : Set V) (a : V) := {u | u ∈ D ∧ P u = a}

omit [Nonempty V] [LinearOrder V] in
lemma ticket_exists (P : V → V) (D : Set V) :
    ∃ t : V → ℕ,
      (∀ x ∈ D, ∀ y ∈ D, P x = P y → t x = t y → x = y) ∧
      ∀ x ∈ D, ∀ y ∈ D, t x ≤ t y → ∃ z ∈ D, P z = P y ∧ t z = t x := by
  classical
  let B := bucket P D
  let E := fun a => (Finite.equivFin (B a))
  let t := fun x => if h : x ∈ D then (E (P x) ⟨x,h,rfl⟩).val else 0
  have ht : ∀ a, ∀ x : B a, t x.1 = (E a x).val := by
    rintro a ⟨x,hx,he⟩
    subst a
    simp [t,hx]
  refine ⟨t,?_,?_⟩
  · intro x hx y hy he e
    let u : B (P y) := ⟨x,hx,he⟩
    let v : B (P y) := ⟨y,hy,rfl⟩
    have eq : u = v := (E _).injective (Fin.ext ((ht _ u).symm.trans (e.trans (ht _ v))))
    exact congrArg Subtype.val eq
  · intro x hx y hy h
    let v : B (P y) := ⟨y,hy,rfl⟩
    have lt : t x < (B (P y)).ncard := h.trans_lt
      (by rw [show t y = _ from ht _ v]; exact (E _ v).isLt)
    let z := (E (P y)).symm ⟨t x,lt⟩
    exact ⟨z.1,z.2.1,z.2.2,(ht _ z).trans (congrArg Fin.val ((E (P y)).apply_symm_apply _))⟩

noncomputable def ticket (P : V → V) (D : Set V) := (ticket_exists P D).choose

def charge (G : SimpleGraph V) (D A : Set V) (x i : V) : Prop :=
  x ∈ D ∧ i ∈ A ∧ ∃ y ∈ D, ticket (marks G A) D x = ticket (marks G A) D y ∧
    entry G x i ≠ entry G y i ∧ ∀ z ∈ A, z ≠ i → entry G x z = entry G y z

lemma charge_either {x y i : V} {D A : Set V} (hx : x ∈ D) (hy : y ∈ D)
    (he : marks G A x = marks G A y) (hd : entry G x i ≠ entry G y i) :
    charge G D (insert i A) x i ∨ charge G D (insert i A) y i := by
  let P := marks G (insert i A)
  have h : ∀ u ∈ D, ∀ v ∈ D, marks G A u = marks G A v →
      entry G u i ≠ entry G v i → ticket P D u ≤ ticket P D v →
      charge G D (insert i A) u i := by
    intro u hu v hv he' hn ht
    obtain ⟨z,hz,hp,heq⟩ := (ticket_exists P D).choose_spec.2 u hu v hv ht
    refine ⟨hu,mem_insert _ _,z,hz,heq.symm,?_,?_⟩
    · exact hn ∘ (fun e => e.trans (marks_eq.mp hp i (mem_insert _ _)))
    · intro a ha hi
      exact (marks_eq.mp he' a ((mem_insert_iff.mp ha).resolve_left hi)).trans
        (marks_eq.mp hp a ha).symm
  exact (le_total (ticket P D x) (ticket P D y)).imp (h x hx y hy he hd)
    (h y hy x hx he.symm (Ne.symm hd))

lemma card_fibers {α β : Type} [Finite α] (S : Set α) (f : α → β)
    (T : Finset β) (h : ∀ x ∈ S, f x ∈ T) :
    ∑ y ∈ T, {x | x ∈ S ∧ f x = y}.ncard = S.ncard := by
  classical
  let U := (toFinite S).toFinset
  have he : ∀ y, {x | x ∈ S ∧ f x = y}.ncard = (U.filter fun x => f x = y).card := by
    intro y
    rw [← ncard_coe_finset]
    congr 1
    ext x
    simp [U]
  simp only [he, Finset.card_filter]
  rw [Finset.sum_comm]
  have hh : ∀ x ∈ U, (∑ y ∈ T, if f x = y then 1 else 0 : ℕ) = 1 := by
    intro x hx
    have hy := h x (by simpa [U] using hx)
    simp [hy]
  rw [Finset.sum_congr rfl hh]
  simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one]; rw [← ncard_coe_finset]; simp [U]

lemma charge_bound (hg : HasFlipWidth G 2 k) (A : Finset V) (D : Set V) :
    ∑ i ∈ A, {x | charge G D (A : Set V) x i}.ncard ≤ lossCost k * D.ncard := by
  classical
  let S : Set (V × V) := {p | charge G D (A : Set V) p.1 p.2}
  let P := marks G (A : Set V)
  let t := ticket P D
  have hcard : ∑ i ∈ A, {x | charge G D (A : Set V) x i}.ncard = S.ncard := by
    rw [← card_fibers S Prod.snd A (fun _ h => h.2.1)]
    apply Finset.sum_congr rfl
    intro i _
    let F := fun x : V => (x,i)
    have hi : Function.Injective F := fun _ _ h => (Prod.mk.inj h).1
    rw [← ncard_image_of_injective _ hi]
    congr 1
    ext ⟨x,j⟩
    simp [F,S,eq_comm (a := i)]
    rintro rfl; rfl
  let T := (toFinite (range t)).toFinset
  have ht : ∀ x, t x ∈ T := by intro x; simp [T]
  rw [hcard, ← card_fibers S (fun p => t p.1) T (fun p _ => ht p.1),
    ← card_fibers D t T (fun x _ => ht x), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  let U := {x | x ∈ D ∧ t x = j}
  have hu : InjOn P U := fun x hx y hy hp => (ticket_exists P D).choose_spec.1
    x hx.1 y hy.1 hp (hx.2.trans hy.2.symm)
  apply le_trans _ (edge_bound hg _ _ hu)
  let L := {p | p ∈ S ∧ t p.1 = j}
  let W := fun p : V × V => {y | y ∈ U ∧ entry G p.1 p.2 ≠ entry G y p.2 ∧
      ∀ z ∈ (A : Set V), z ≠ p.2 → entry G p.1 z = entry G y z}
  have hw : ∀ p ∈ L, (W p).Nonempty := by
    rintro ⟨x,i⟩ ⟨⟨_,_,y,hy,he,hn,hg'⟩,ht'⟩
    exact ⟨y,⟨hy,he.symm.trans ht'⟩,hn,hg'⟩
  let f := fun p => if h : p ∈ L then (hw p h).choose else p.1
  have hf : ∀ p ∈ L, f p ∈ W p := fun p h => by
    simp only [f, dif_pos h]; exact (hw p h).choose_spec
  let F := fun p : V × V => (p.1, f p)
  have fi : InjOn F L := by
    rintro ⟨x,i⟩ hx ⟨y,j'⟩ hy he
    obtain ⟨hxy,hff⟩ := Prod.mk.inj he
    change x = y at hxy
    subst y
    refine Prod.ext rfl ?_
    by_contra hne
    exact (hf _ hx).2.1 (((hf _ hy).2.2 i hx.1.2.1 hne).trans
      (congrArg (fun z => entry G z i) hff.symm))
  rw [← fi.ncard_image]
  refine ncard_le_ncard ?_
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨⟨hp.1.1,hp.2⟩,(hf p hp).1,p.2,hp.1.2.1,(hf p hp).2⟩


noncomputable def chargeNum (G : SimpleGraph V) (D : Set V) (A : Finset V) (i : V) :=
  {x | charge G D (A : Set V) x i}.ncard

lemma charge_lower {X A : Finset V} {D : Set V} {t : ℕ} (_hsub : A ⊆ X)
    (hsep : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → 2*t ≤ ((X : Set V) ∩ changes G x y).ncard)
    (hl : 2*(range (marks G (A : Set V))).ncard ≤ D.ncard) :
    t*D.ncard ≤ 2 * ∑ i ∈ X \ A, chargeNum G D (insert i A) i := by
  classical
  let W := fun x => {i | i ∈ X \ A ∧ charge G D (↑(insert i A : Finset V)) x i}
  let L := {x | x ∈ D ∧ (W x).ncard < t}
  have hinj : InjOn (marks G (A : Set V)) L := by
    intro x hx y hy he
    by_contra hn
    have sub : (X : Set V) ∩ changes G x y ⊆ W x ∪ W y := by
      rintro i ⟨hi,hne⟩
      have ha : i ∉ A := fun h => hne (marks_eq.mp he i h)
      have hw : i ∈ X \ A := Finset.mem_sdiff.mpr ⟨hi,ha⟩
      have hc := charge_either hx.1 hy.1 he (show entry G x i ≠ entry G y i from hne)
      simp only [W, Set.mem_union, mem_ofPred_eq, Finset.coe_insert]
      exact hc.imp (And.intro hw) (And.intro hw)
    have hb := ((hsep x hx.1 y hy.1 hn).trans (ncard_le_ncard sub)).trans
      (ncard_union_le _ _)
    have h1 : (W x).ncard < t := hx.2
    have h2 : (W y).ncard < t := hy.2
    omega
  have hL : L.ncard ≤ (range (marks G (A : Set V))).ncard := by
    rw [← hinj.ncard_image]
    exact ncard_le_ncard (image_subset_range _ _)
  have hc : D.ncard ≤ 2*(D \ L).ncard := by
    have := ncard_sdiff_add_ncard_of_subset (show L ⊆ D from fun _ hx => hx.1)
    omega
  let U := (toFinite (D \ L)).toFinset
  have hu : U.card = (D \ L).ncard := by rw [← ncard_coe_finset]; simp [U]
  have hsum : t * U.card ≤ ∑ x ∈ U, (W x).ncard := by
    rw [Nat.mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro x hx
    have he : x ∈ D \ L := by simpa [U] using hx
    exact le_of_not_gt (fun h => he.2 ⟨he.1,h⟩)
  have hW : ∀ x, (W x).ncard =
      ∑ i ∈ X \ A, if charge G D (↑(insert i A : Finset V)) x i then 1 else 0 := by
    intro x
    rw [← Finset.card_filter, ← ncard_coe_finset]
    congr 1
    ext i
    simp [W]
  simp_rw [hW] at hsum
  rw [Finset.sum_comm] at hsum
  have hs : t * U.card ≤ ∑ i ∈ X \ A, chargeNum G D (insert i A) i := by
    apply hsum.trans
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.card_filter, ← ncard_coe_finset]
    exact ncard_le_ncard (fun _ h => (Finset.mem_filter.mp h).2)
  rw [← hu] at hc
  exact (Nat.mul_le_mul_left t hc).trans (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ hs)

omit [Nonempty V] [Finite V] in
lemma subset_exchange (X : Finset V) (l : ℕ) (f : Finset V → V → ℕ) :
    ∑ A ∈ X.powersetCard l, ∑ i ∈ X \ A, f (insert i A) i =
      ∑ B ∈ X.powersetCard (l+1), ∑ i ∈ B, f B i := by
  classical
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨insert p.2 p.1,p.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨A,i⟩ hp
    obtain ⟨ha,hi⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp ha
    obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hx hs, (Finset.card_insert_of_notMem hn).trans (by rw [hc])⟩,
      Finset.mem_insert_self _ _⟩
  · rintro ⟨A,i⟩ h1 ⟨B,j⟩ h2 he
    have hi : i ∉ A := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp h1).2).2
    have hj : j ∉ B := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp h2).2).2
    simp only [Sigma.mk.injEq, heq_eq_eq] at he
    obtain ⟨he,rfl⟩ := he
    have hab := congrArg (fun S : Finset V => S.erase i) he
    simp only [Finset.erase_insert hi, Finset.erase_insert hj] at hab
    rw [hab]
  · rintro ⟨B,i⟩ hp
    obtain ⟨hb,hi⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hb
    refine ⟨⟨B.erase i,i⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨(Finset.erase_subset _ _).trans hs, ?_⟩,
      Finset.mem_sdiff.mpr ⟨hs hi, Finset.notMem_erase _ _⟩⟩, ?_⟩
    · rw [Finset.card_erase_of_mem hi, hc, Nat.add_sub_cancel]
    · simp [Finset.insert_erase hi]


lemma packing_mean (hg : HasFlipWidth G 2 k) {X : Finset V} {D : Set V}
    {t l : ℕ} (hl : l < X.card) (hp : 0 < D.ncard)
    (hsep : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → 2*t ≤ ((X : Set V) ∩ changes G x y).ncard)
    (hs : ∀ A ∈ X.powersetCard l, 2*(range (marks G (A : Set V))).ncard ≤ D.ncard) :
    t * (l+1) ≤ 2*X.card*lossCost k := by
  classical
  let L := X.powersetCard l
  let M := X.powersetCard (l+1)
  have hlp : 0 < L.card := by
    rw [show L = X.powersetCard l from rfl, Finset.card_powersetCard]
    exact Nat.choose_pos hl.le
  have h1 : L.card*(t*D.ncard) ≤ 2*(M.card*(lossCost k*D.ncard)) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    have low : ∀ A ∈ L, t*D.ncard ≤ 2 * ∑ i ∈ X \ A, chargeNum G D (insert i A) i :=
      fun A ha => charge_lower (Finset.mem_powersetCard.mp ha).1 hsep (hs A ha)
    apply (Finset.sum_le_sum low).trans
    rw [← Finset.mul_sum, show L = X.powersetCard l from rfl,
      subset_exchange X l (chargeNum G D)]
    apply Nat.mul_le_mul_left
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun B _ => charge_bound hg B D
  have h2 : M.card * (l+1) ≤ L.card * X.card := by
    have h := subset_exchange X l (fun _ _ => 1)
    simp only [Finset.sum_const,smul_eq_mul,Nat.mul_one] at h
    have h3 : (∑ B ∈ M, B.card) = M.card*(l+1) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl (fun B hb => (Finset.mem_powersetCard.mp hb).2)
    rw [← h3, show M = X.powersetCard (l+1) from rfl, ← h, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun A _ => Finset.card_le_card Finset.sdiff_subset)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hlp hp)
  calc
    _ = (L.card*(t*D.ncard))*(l+1) := by ring
    _ ≤ (2*(M.card*(lossCost k*D.ncard)))*(l+1) := Nat.mul_le_mul_right _ h1
    _ = (M.card*(l+1))*(2*lossCost k*D.ncard) := by ring
    _ ≤ (L.card*X.card)*(2*lossCost k*D.ncard) := Nat.mul_le_mul_right _ h2
    _ = _ := by ring

def traceFactor (k : ℕ) := 2*(k*4^k)+4^k+1

omit [LinearOrder V] in
lemma trace_linear (hg : HasFlipWidth G 2 k) (X : Set V) :
    (range (marks G X)).ncard ≤ traceFactor k * (X.ncard+1) := by
  have h := linear_traces hg X
  rw [image_univ] at h
  apply h.trans
  unfold traceFactor
  rw [Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans (Nat.le_succ _))) ((Nat.le_add_left _ _).trans (Nat.le_succ _))

def packScale (k u : ℕ) := 4*(traceFactor k)*(u+1)+1
def packLimit (k u : ℕ) := 2 * (2*packScale k u*lossCost k + packScale k u)

theorem trace_packing (hg : HasFlipWidth G 2 k) {D X : Set V} (u : ℕ)
    (hs : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → packLimit k u ≤ (X ∩ changes G x y).ncard) :
    u*D.ncard ≤ X.ncard + u := by
  classical
  by_contra! hb
  let q := packScale k u
  let t := 2*q*lossCost k + q
  have hq : 0 < q := Nat.succ_pos _
  have hd : 1 < D.ncard := by
    by_contra! h
    have := Nat.mul_le_mul_left u h
    omega
  obtain ⟨x,hx,y,hy,hne⟩ := (one_lt_ncard (toFinite D)).mp hd
  let U := (toFinite X).toFinset
  have hU : (U : Set V) = X := by simp [U]
  have hc : U.card = X.ncard := by rw [← ncard_coe_finset, hU]
  have hX : 2*t ≤ U.card := by
    rw [hc]
    exact (hs x hx y hy hne).trans (ncard_le_ncard inter_subset_left)
  let l := U.card / q
  have h1 : l*q ≤ U.card := Nat.div_mul_le_self _ _
  have h2 : U.card < (l+1)*q := by
    rw [Nat.add_mul,one_mul]
    have h' := Nat.mod_add_div U.card q
    have h'' := Nat.mod_lt U.card hq
    unfold l
    rw [Nat.mul_comm]
    omega
  have hl : 1 ≤ l := (Nat.le_div_iff_mul_le hq).mpr (by unfold t at hX; omega)
  have hlt : l < U.card := by
    have hq' : 1 < q := by
      unfold q packScale traceFactor
      exact Nat.succ_lt_succ (by positivity)
    have := Nat.mul_le_mul_left l hq'
    rw [Nat.mul_succ, Nat.mul_one] at this
    omega
  have hsep : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → 2*t ≤ ((U : Set V) ∩ changes G x y).ncard := by
    rw [hU]
    exact hs
  have hmean : t*(l+1) ≤ 2*U.card*lossCost k := by
    apply packing_mean hg hlt (by omega : 0 < D.ncard) hsep
    intro A ha
    have ha' : (A : Set V).ncard = l :=
      by rw [ncard_coe_finset, (Finset.mem_powersetCard.mp ha).2]
    apply (Nat.mul_le_mul_left 2 (trace_linear hg (A : Set V))).trans
    rw [ha']
    have h3 : u*(2*(traceFactor k*(l+1))) ≤ U.card := by
      apply le_trans _ h1
      calc
        _ ≤ u*(2*(traceFactor k*(2*l))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
        _ = l*(4*traceFactor k*u) := by ring
        _ ≤ l*q := Nat.mul_le_mul_left _
          ((Nat.mul_le_mul_left _ (Nat.le_succ u)).trans (Nat.le_succ _))
    exact le_of_not_gt fun h => by
      have hh := Nat.mul_le_mul_left u h.le
      omega
  have hf := Nat.mul_le_mul_right (lossCost k) (Nat.mul_le_mul_left 2 h2.le)
  rw [show 2*((l+1)*q)*lossCost k = 2*q*lossCost k*(l+1) by ring] at hf
  have := Nat.le_of_mul_le_mul_right (hmean.trans hf) (Nat.succ_pos l)
  unfold t at this
  omega


-- A bounded list of vertices distinguishes all pairs with dense
-- disagreement on one test set. The list is chosen by finite counting.
lemma dense_sample (hg : HasFlipWidth G 2 k) {L n : ℕ} (X : Set V)
    (hX : X.ncard = 2*L) (hl : 0 < L)
    (hbig : (traceFactor k * (2*L+1))^2 < 2^n) :
    ∃ Z : Set V, Z.ncard ≤ n ∧
      ∀ x y, marks G Z x = marks G Z y → (X ∩ changes G x y).ncard ≤ L := by
  classical
  let R := samples (marks G X)
  let I := {p : V × V | p ∈ R ×ˢ R ∧ L < (X ∩ changes G p.1 p.2).ncard}
  let T := fun p : V × V => X \ changes G p.1 p.2
  let W := fun p : V × V => {f : Fin n → V | ∀ i, f i ∈ T p}
  have hn : I.ncard < 2^n := by
    have hr : R.ncard ≤ traceFactor k * (2*L+1) := by
      unfold R
      rw [samples_size, ← hX]
      exact trace_linear hg X
    apply lt_of_le_of_lt _ hbig
    apply (ncard_le_ncard (show I ⊆ R ×ˢ R from fun _ h => h.1)).trans
    rw [ncard_prod, sq]
    exact Nat.mul_le_mul hr hr
  have nfun : ∀ U : Set V, {f : Fin n → V | ∀ i, f i ∈ U}.ncard = U.ncard^n := by
    intro U
    let F := fun f : Fin n → U => fun i => (f i).1
    have hi : Function.Injective F := by
      intro f g he
      exact funext fun i => Subtype.ext (congrFun he i)
    have he : {f : Fin n → V | ∀ i, f i ∈ U} = range F := by
      ext f
      exact ⟨fun h => ⟨fun i => ⟨f i,h i⟩,rfl⟩, by
        rintro ⟨g,rfl⟩
        exact fun i => (g i).2⟩
    rw [he, ← image_univ, ncard_image_of_injective _ hi, Set.ncard_univ, Nat.card_fun,
      Nat.card_fin]
    rfl
  have hw : ∀ p ∈ I, (W p).ncard ≤ L^n := by
    intro p hp
    have h : L < (X ∩ changes G p.1 p.2).ncard := hp.2
    have he := ncard_inter_add_ncard_sdiff_eq_ncard X (changes G p.1 p.2)
    unfold W
    rw [nfun]
    exact Nat.pow_le_pow_left (by unfold T; omega) _
  have hs : ¬ {f : Fin n → V | ∀ i, f i ∈ X} ⊆ ⋃ p ∈ I, W p := by
    intro h
    have he := (ncard_le_ncard h).trans (size_union I W hw)
    rw [nfun,hX,mul_pow] at he
    exact (not_lt_of_ge he) (Nat.mul_lt_mul_of_pos_right hn (pow_pos hl n))
  obtain ⟨f,hf,hnf⟩ := Set.not_subset.mp hs
  refine ⟨range f, ?_, ?_⟩
  · rw [← image_univ]
    exact (ncard_image_le (toFinite _)).trans (by simp)
  intro x y he
  obtain ⟨a,ha,hax⟩ := sample_exists (marks G X) x
  obtain ⟨b,hb,hby⟩ := sample_exists (marks G X) y
  have hh : ∀ z ∈ X, entry G a z = entry G b z ↔ entry G x z = entry G y z := by
    intro z hz
    rw [marks_eq.mp hax z hz, marks_eq.mp hby z hz]
  have hch : X ∩ changes G a b = X ∩ changes G x y := by
    ext z
    exact and_congr_right fun hz => not_congr (hh z hz)
  by_contra! hn'
  apply hnf
  have hab : (a,b) ∈ I := ⟨⟨ha,hb⟩,by change L < (X ∩ changes G a b).ncard; rw [hch]; exact hn'⟩
  refine mem_biUnion hab ?_
  exact fun i => ⟨hf i, fun h => h ((hh _ (hf i)).mpr (marks_eq.mp he _ (mem_range_self i)))⟩

lemma sample_numbers (c u m : ℕ) :
    ∃ L n : ℕ, 0 < L ∧ 2*m + u*n ≤ L ∧ (c*(2*L+1))^2 < 2^n := by
  let d := 3*c + 2*m + 8*u + 2
  let L := 2^d * 2^d
  have hd : d < 2^d := Nat.lt_two_pow_self
  have hl : 0 < L := by unfold L; positivity
  have hc : 3*c < 2^d := lt_of_le_of_lt (by unfold d; omega) hd
  refine ⟨L,8*d,hl,?_,?_⟩
  · have h : 2*m + 8*u ≤ d := by unfold d; omega
    have hh := Nat.mul_le_mul h hd.le
    have he := Nat.mul_le_mul_left (2*m) (show 1 ≤ 2^d by omega)
    unfold L
    nlinarith [Nat.mul_le_mul_right (2^d) hd.le]
  · have h : c*(2*L+1) < 2^d*L :=
      lt_of_le_of_lt (by nlinarith) (Nat.mul_lt_mul_of_pos_right hc hl)
    have he : (2^d * L)^2 ≤ 2^(8*d) := by
      unfold L
      rw [← pow_add, ← pow_add, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).trans_le he


-- A high number of nonconstant cells can be charged to a strict increase
-- in the number of rich classes.
def mixed (G : SimpleGraph V) (P : V → V) (x : V) : Set V :=
  {a | ∃ v w, P v = a ∧ P w = a ∧ entry G x v ≠ entry G x w}

lemma mixed_growth {P Q : V → V} {x : V} (h : Finer Q P)
    (hs : ∀ v w, Q v = Q w → entry G x v = entry G x w) :
    (range P).ncard + (mixed G P x).ncard ≤ (range Q).ncard := by
  let S := samples P
  let T := range Q \ Q '' S
  have hi : InjOn Q S := fun _ hv _ hw he => samples_inj P hv hw (h _ _ he)
  have he : (Q '' S).ncard = (range P).ncard := hi.ncard_image.trans (samples_size _)
  let f := fun a => P (Function.invFun Q a)
  have hf : ∀ z, f (Q z) = P z := fun z => h _ _ (Function.invFun_eq ⟨z,rfl⟩)
  have sub : mixed G P x ⊆ f '' T := by
    rintro a ⟨v,w,hv,hw,hn⟩
    by_cases h1 : Q v ∈ Q '' S
    · by_cases h2 : Q w ∈ Q '' S
      · obtain ⟨b,hb,hbv⟩ := h1
        obtain ⟨c,hc,hcw⟩ := h2
        have e : b = c := samples_inj P hb hc
          ((h _ _ hbv).trans (hv.trans (hw.symm.trans (h _ _ hcw).symm)))
        subst c
        exact False.elim (hn (hs _ _ (hbv.symm.trans hcw)))
      · exact ⟨Q w,⟨mem_range_self _,h2⟩,(hf w).trans hw⟩
    · exact ⟨Q v,⟨mem_range_self _,h1⟩,(hf v).trans hv⟩
  have hb := (ncard_le_ncard sub).trans (ncard_image_le (toFinite T))
  have hz : T.ncard + (Q '' S).ncard = (range Q).ncard :=
    ncard_sdiff_add_ncard_of_subset (image_subset_range _ _)
  omega

omit [Nonempty V] in
lemma counted_samples {P : V → V} {x y : V}
    (hx : (mixed G P x).ncard ≤ m) (hy : (mixed G P y).ncard ≤ m) :
    (P '' changes G x y).ncard ≤ (samples P ∩ changes G x y).ncard + 2*m := by
  have sub : P '' changes G x y ⊆ P '' (samples P ∩ changes G x y) ∪
      (mixed G P x ∪ mixed G P y) := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨w,hw,he⟩ := sample_exists P v
    by_cases e1 : entry G x v = entry G x w
    · by_cases e2 : entry G y v = entry G y w
      · exact Or.inl ⟨w,⟨hw,fun e => hv (e1.trans (e.trans e2.symm))⟩,he⟩
      exact Or.inr (Or.inr ⟨v,w,rfl,he,e2⟩)
    exact Or.inr (Or.inl ⟨v,w,rfl,he,e1⟩)
  exact (ncard_le_ncard sub).trans ((ncard_union_le _ _).trans
    (Nat.add_le_add (ncard_image_le (toFinite _))
      ((ncard_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add hx hy))))

def license (G : SimpleGraph V) (P C : V → V) (L : ℕ) (Y : Set V) :=
  InjOn P Y ∧ ∀ x y, C x = C y → ∀ a,
    ((Y ∩ {z | C z = a}) ∩ changes G x y).ncard ≤ L

omit [Nonempty V] [LinearOrder V] in
lemma license_mono {P Q C E : V → V} {Y : Set V} {L : ℕ}
    (hp : Finer Q P) (hc : Finer E C) (h : license G P C L Y) :
    license G Q E L Y := by
  refine ⟨fun x hx y hy he => h.1 hx hy (hp _ _ he),?_⟩
  intro x y he a
  by_cases ha : a ∈ range E
  · obtain ⟨z,rfl⟩ := ha
    apply le_trans _ (h.2 x y (hc _ _ he) (C z))
    exact ncard_le_ncard (fun w hw => ⟨⟨hw.1.1,hc w z hw.1.2⟩,hw.2⟩)
  have hz : {z | E z = a} = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => ha ⟨z,hz⟩
  simp [hz]

def goodPack (G : SimpleGraph V) (P : V → V) (B : Set V) (t : ℕ) (D : Set V) :=
  D ⊆ B ∧ ∀ x ∈ D, ∀ y ∈ D, x ≠ y → t ≤ (samples P ∩ changes G x y).ncard

noncomputable def cap (D : Set (Set V)) : ℕ :=
  sSup (Set.ncard '' D)

omit [Nonempty V] [LinearOrder V] in
lemma cap_upper {D : Set (Set V)} {Y : Set V} (hy : Y ∈ D) : Y.ncard ≤ cap D :=
  le_csSup ((toFinite _).image _).bddAbove ⟨Y,hy,rfl⟩

lemma cap_attain {D : Set (Set V)} (h : ∅ ∈ D) : ∃ Y ∈ D, Y.ncard = cap D := by
  obtain ⟨Y,hy,hmax⟩ := exists_max_image D Set.ncard (toFinite _) ⟨∅,h⟩
  refine ⟨Y,hy,le_antisymm (cap_upper hy) ?_⟩
  exact csSup_le (show (Set.ncard '' D).Nonempty from ⟨_,Y,hy,rfl⟩)
    (by rintro _ ⟨Z,hz,rfl⟩; exact hmax _ hz)

noncomputable def packs (G : SimpleGraph V) (P : V → V) (B : Set V) (t : ℕ) :=
  cap {D | goodPack G P B t D}

noncomputable def rights (G : SimpleGraph V) (P C : V → V) (L : ℕ) :=
  cap {Y | license G P C L Y}

lemma packs_max (G : SimpleGraph V) (P : V → V) (B : Set V) (t : ℕ) :
    ∃ D, goodPack G P B t D ∧ D.ncard = packs G P B t :=
  cap_attain (D := {D | goodPack G P B t D}) (by simp [goodPack])

lemma rights_max (G : SimpleGraph V) (P C : V → V) (L : ℕ) :
    ∃ Y, license G P C L Y ∧ Y.ncard = rights G P C L :=
  cap_attain (D := {Y | license G P C L Y}) (by simp [license])

lemma packs_mono {P Q : V → V} {A B : Set V} (h : Finer Q P) (hs : A ⊆ B)
    (G : SimpleGraph V) (t : ℕ) : packs G P A t ≤ packs G Q B t := by
  obtain ⟨D,hd,he⟩ := packs_max G P A t
  rw [← he]
  exact cap_upper (D := {D | goodPack G Q B t D}) (Y := D)
    ⟨hd.1.trans hs, fun x hx y hy hn => (hd.2 _ hx _ hy hn).trans
      (ncard_le_ncard (inter_subset_inter (samples_nested h) (Subset.refl _)))⟩

lemma rights_mono {P Q C E : V → V} (hp : Finer Q P) (hc : Finer E C)
    (G : SimpleGraph V) (L : ℕ) : rights G P C L ≤ rights G Q E L := by
  obtain ⟨Y,hy,he⟩ := rights_max G P C L
  rw [← he]
  exact cap_upper (D := {Y | license G Q E L Y}) (license_mono hp hc hy)

lemma packs_grow {P Q : V → V} {B : Set V} {t : ℕ} {x : V} (h : Finer Q P)
    (ht : 0 < t) (hw : ∀ y ∈ B, t ≤ (samples P ∩ changes G x y).ncard) :
    packs G P B t + 1 ≤ packs G Q (insert x B) t := by
  obtain ⟨D,hd,he⟩ := packs_max G P B t
  have hn : x ∉ B := fun hx => by
    have h0 := hw x hx
    simp [changes] at h0
    omega
  have hp : goodPack G P (insert x B) t (insert x D) := by
    refine ⟨insert_subset_insert hd.1,?_⟩
    rintro a (rfl|ha) b (rfl|hb) hne
    · exact (hne rfl).elim
    · exact hw b (hd.1 hb)
    · rw [changes_comm]
      exact hw a (hd.1 ha)
    · exact hd.2 _ ha _ hb hne
  rw [← he, ← ncard_insert_of_notMem (show x ∉ D from fun h => hn (hd.1 h))]
  exact le_trans (cap_upper (D := {D | goodPack G P (insert x B) t D}) hp)
    (packs_mono h (Subset.refl _) G t)

lemma grow_license {P Q C E : V → V} {Y X : Set V} {L : ℕ} {a : V}
    (hY : license G P C L Y) (hP : Finer P C) (hq : Finer Q P) (he : Finer E C)
    (hX : X ⊆ {z | C z = a}) (hi : InjOn P X)
    (hs : ∀ x y, E x = E y → (X ∩ changes G x y).ncard ≤ L) :
    license G Q E L ((Y \ {z | C z = a}) ∪ X) := by
  let B := {z | C z = a}
  have he' : ∀ u ∈ B, ∀ v, P u = P v → v ∈ B :=
    fun u hu v e => (hP _ _ e).symm.trans hu
  refine ⟨?_,?_⟩
  · rintro x (hx|hx) y (hy|hy) heq
    · exact hY.1 hx.1 hy.1 (hq _ _ heq)
    · exact (hx.2 (he' y (hX hy) x (hq _ _ heq.symm))).elim
    · exact (hy.2 (he' x (hX hx) y (hq _ _ heq))).elim
    · exact hi hx hy (hq _ _ heq)
  intro x y h b
  by_cases hb : ∃ z ∈ B, E z = b
  · obtain ⟨z,hz,rfl⟩ := hb
    apply le_trans _ (hs x y h)
    refine ncard_le_ncard ?_
    rintro u ⟨⟨hu,hu'⟩,hh⟩
    exact ⟨hu.resolve_left (fun h' => h'.2 ((he _ _ hu').trans hz)),hh⟩
  apply le_trans _ ((license_mono hq he hY).2 x y h b)
  refine ncard_le_ncard ?_
  rintro u ⟨⟨hu,hu'⟩,hh⟩
  exact ⟨⟨(hu.resolve_right (fun h' => hb ⟨u,hX h',hu'⟩)).1,hu'⟩,hh⟩

def piece (C : V → V) (a : V) := {z | C z = a}

omit [Nonempty V] in
lemma large_piece {P C : V → V} {a : V} {l : ℕ} (h : Finer P C)
    (hs : l ≤ (P '' piece C a).ncard) :
    ∃ X ⊆ piece C a, X.ncard = l ∧ InjOn P X := by
  have he : P '' piece C a ⊆ P '' (samples P ∩ piece C a) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hh⟩ := sample_exists P x
    exact ⟨y,⟨hy,(h _ _ hh).trans hx⟩,hh⟩
  obtain ⟨X,hX,hn⟩ := exists_subset_card_eq
    (hs.trans ((ncard_le_ncard he).trans (ncard_image_le (toFinite _))))
  exact ⟨X,hX.trans inter_subset_right,hn,(samples_inj P).mono (hX.trans inter_subset_left)⟩

-- Capacity is maximized independently at every pair of levels.
noncomputable def budget (G : SimpleGraph V) (r u t L : ℕ) (A B : Set V) :=
  let P := rich G A r
  (range P).ncard + u * packs G P B t + rights G P (marks G B) L

omit [LinearOrder V] in
lemma range_finer {P Q : V → V} (h : Finer P Q) :
    (range Q).ncard ≤ (range P).ncard := by simpa using finer_count h univ

lemma budget_mono {A B A' B' : Set V} (ha : A ⊆ A') (hb : B ⊆ B')
    (G : SimpleGraph V) (r u t L : ℕ) :
    budget G r u t L A B ≤ budget G r u t L A' B' := by
  have h := rich_mono (G := G) ha r
  exact Nat.add_le_add (Nat.add_le_add (range_finer h)
    (Nat.mul_le_mul_left _ (packs_mono h hb G t))) (rights_mono h (marks_finer hb) G L)

lemma budget_bound (hg : HasFlipWidth G 2 k) {b : ℕ} (hb : Growth G r b)
    (u L : ℕ) (A B : Set V) : budget G r u (packLimit k u) L A B ≤
      3*(b*(A.ncard+1)) + u := by
  let P := rich G A r
  obtain ⟨D,hd,he⟩ := packs_max G P B (packLimit k u)
  obtain ⟨Y,hy,hy'⟩ := rights_max G P (marks G B) L
  have h1 := trace_packing hg u hd.2
  rw [samples_size] at h1
  have h2 : Y.ncard ≤ (range P).ncard := by
    rw [← hy.1.ncard_image]
    exact ncard_le_ncard (image_subset_range _ _)
  have h3 : (range P).ncard ≤ b*(A.ncard+1) := hb _
  change (range P).ncard + u * packs G P B (packLimit k u) + rights G P (marks G B) L ≤ _
  rw [← he,← hy']
  omega

def tight (G : SimpleGraph V) (r u t L : ℕ) (A B : Set V) :=
  ∀ Z : Set V, ¬ Z ⊆ B →
    budget G r u t L (A ∪ Z) (B ∪ Z) < budget G r u t L A B + u*Z.ncard

lemma tight_mixed {A B : Set V} {u t L : ℕ} (hba : B ⊆ A)
    (h : tight G r u t L A B) (x : V) :
    (mixed G (rich G A r) x).ncard ≤ u := by
  by_contra! hh
  let P := rich G A r
  have he : x ∉ A := by
    intro hx
    have h0 : mixed G P x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨v,w,hv,hw,hn⟩
      exact hn (by rw [entry_symm G x v,entry_symm G x w]
                   exact marks_eq.mp (rich_marks G A r v w (hv.trans hw.symm)) x hx)
    change u < (mixed G P x).ncard at hh
    rw [h0, ncard_empty] at hh
    omega
  let Q := rich G (A ∪ {x}) r
  have hq : Finer Q P := rich_mono subset_union_left r
  have hg : (range P).ncard + (mixed G P x).ncard ≤ (range Q).ncard := by
    apply mixed_growth hq
    intro v w e
    rw [entry_symm G x v,entry_symm G x w]
    exact marks_eq.mp (rich_marks _ _ r _ _ e) x (Or.inr rfl)
  have hp := Nat.mul_le_mul_left u (packs_mono hq (show B ⊆ B ∪ {x} from subset_union_left) G t)
  have hr := rights_mono hq (marks_finer (G := G) (show B ⊆ B ∪ {x} from subset_union_left)) G L
  have ht := h {x} (fun sub => he (hba (sub rfl)))
  rw [ncard_singleton,mul_one] at ht
  simp only [budget] at ht
  unfold Q P at *
  omega


lemma tight_covers {A B : Set V} {u t L : ℕ} (hba : B ⊆ A)
    (ht : 0 < t) (h : tight G r u t L A B) :
    Covers G (rich G A r) (t+2*u) B := by
  intro x
  by_contra! hw
  have hn : x ∉ B := by
    intro hx
    have hh := hw x hx
    simp [changes] at hh
  let P := rich G A r
  let Q := rich G (A ∪ {x}) r
  have hq : Finer Q P := rich_mono subset_union_left r
  have hw' : ∀ y ∈ B, t ≤ (samples P ∩ changes G x y).ncard := by
    intro y hy
    have h1 := counted_samples (tight_mixed hba h x) (tight_mixed hba h y)
    exact Nat.le_of_add_le_add_right ((hw y hy).le.trans h1)
  have hp := Nat.mul_le_mul_left u (packs_grow hq ht hw')
  rw [Nat.mul_add,mul_one, ← union_singleton] at hp
  have hr := rights_mono hq (marks_finer (G := G) (show B ⊆ B ∪ {x} from subset_union_left)) G L
  have hg := range_finer hq
  have hh := h {x} (fun sub => hn (sub rfl))
  rw [ncard_singleton,mul_one] at hh
  simp only [budget] at hh
  unfold Q P at *
  omega

lemma tight_large {A B : Set V} {u t L n : ℕ} {a : V}
    (hg : HasFlipWidth G 2 k) (hba : B ⊆ A) (h : tight G r u t L A B)
    (hl : 2*m + u*n < L) (hb : (traceFactor k * (2*L+1))^2 < 2^n)
    (ha : 2*L ≤ (rich G A r '' piece (marks G B) a).ncard) :
    ∃ Y, license G (rich G A r) (marks G B) L Y ∧
      L + 2*m < (Y ∩ piece (marks G B) a).ncard := by
  let P := rich G A r
  let C := marks G B
  have hp : Finer P C := fun x y e => marks_finer hba x y (rich_marks G A r x y e)
  obtain ⟨Y,hY,heY⟩ := rights_max G P C L
  refine ⟨Y,hY,?_⟩
  by_contra! hsmall
  obtain ⟨X,hX,heX,hi⟩ := large_piece hp ha
  obtain ⟨Z,hZ,hs⟩ := dense_sample hg X heX (by omega) hb
  let Q := rich G (A ∪ Z) r
  let E := marks G (B ∪ Z)
  have hq : Finer Q P := rich_mono subset_union_left r
  have hc : Finer E C := marks_finer subset_union_left
  have hh : license G Q E L ((Y \ piece C a) ∪ X) :=
    grow_license hY hp hq hc hX hi (fun x y e => hs x y (marks_finer subset_union_right x y e))
  have hr : ((Y \ piece C a) ∪ X).ncard ≤ rights G Q E L :=
    cap_upper (D := {T | license G Q E L T}) hh
  have hdis : Disjoint (Y \ piece C a) X := disjoint_of_subset_right hX disjoint_sdiff_left
  rw [ncard_union_eq hdis, heX] at hr
  have hsz := ncard_inter_add_ncard_sdiff_eq_ncard Y (piece C a)
  have hbound := Nat.mul_le_mul_left u hZ
  have hd : rights G P C L + u*Z.ncard < rights G Q E L := by
    change (Y ∩ piece C a).ncard ≤ L + 2*m at hsmall
    omega
  have hnot : ¬ Z ⊆ B := by
    intro hz
    unfold Q E at hd
    rw [union_eq_self_of_subset_right (hz.trans hba), union_eq_self_of_subset_right hz] at hd
    exact (not_lt_of_ge (Nat.le_add_right _ _)) hd
  have hh' := h Z hnot
  have h1 := range_finer hq
  have h2 := Nat.mul_le_mul_left u (packs_mono hq (show B ⊆ B ∪ Z from subset_union_left) G t)
  simp only [budget] at hh'
  unfold Q E C P at *
  omega

-- If two rows agree on one sample in every block, the blocks where
-- their respective proxies disagree can be charged to exceptional colors.
lemma err_proxy {P C : V → V} {B : Set V} {x y a b : V}
    (hp : Finer P C) (hC : C = marks G B)
    (ha : a ∈ B) (hb : b ∈ B) (hxy : seed G B x = seed G B y)
    (hx : (P '' changes G x a).ncard ≤ m) (hy : (P '' changes G y b).ncard ≤ m) :
    (C '' changes G a b).ncard ≤ 2*m := by
  subst C
  have sub : marks G B '' changes G a b ⊆
      (marks G B '' changes G x a) ∪ (marks G B '' changes G y b) := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,he⟩ := sample_exists (marks G B) z
    have h1 : entry G a w = entry G a z := by
      rw [entry_symm G a w,entry_symm G a z]
      exact marks_eq.mp he _ ha
    have h2 : entry G b w = entry G b z := by
      rw [entry_symm G b w,entry_symm G b z]
      exact marks_eq.mp he _ hb
    have h3 : entry G x w = entry G y w := marks_eq.mp hxy _ (Or.inr hw)
    by_cases hu : entry G x w = entry G a w
    · exact Or.inr ⟨w,fun e => hz (h1.symm.trans (hu.symm.trans
        (h3.trans (e.trans h2)))),he⟩
    exact Or.inl ⟨w,hu,he⟩
  rw [two_mul]
  exact (ncard_le_ncard sub).trans ((ncard_union_le _ _).trans
    (Nat.add_le_add ((finer_count hp _).trans hx) ((finer_count hp _).trans hy)))

lemma proxy_small {A B : Set V} {u t L n : ℕ} {x y a b : V}
    (hg : HasFlipWidth G 2 k) (hba : B ⊆ A) (h : tight G r u t L A B)
    (hl : 2*m + u*n < L) (hbig : (traceFactor k * (2*L+1))^2 < 2^n)
    (ha : a ∈ B) (hb : b ∈ B) (hxy : marks G B x = marks G B y)
    (hx : (rich G A r '' changes G x a).ncard ≤ m)
    (hy : (rich G A r '' changes G y b).ncard ≤ m) :
    ∀ c ∈ marks G B '' changes G a b, (rich G A r '' piece (marks G B) c).ncard ≤ 2*L := by
  rintro _ ⟨z,hz,rfl⟩
  by_contra! hlarge
  obtain ⟨Y,hY,hsize⟩ := tight_large hg hba h hl hbig hlarge.le
  let W := Y ∩ piece (marks G B) (marks G B z)
  have sub : W ⊆ (W ∩ changes G x y) ∪ ((Y ∩ changes G x a) ∪ (Y ∩ changes G y b)) := by
    rintro w hw
    have h1 : entry G a w = entry G a z := by
      rw [entry_symm G a w,entry_symm G a z]
      exact marks_eq.mp hw.2 _ ha
    have h2 : entry G b w = entry G b z := by
      rw [entry_symm G b w,entry_symm G b z]
      exact marks_eq.mp hw.2 _ hb
    by_cases e : entry G x w = entry G y w
    · by_cases e1 : entry G x w = entry G a w
      · exact Or.inr (Or.inr ⟨hw.1,fun e2 => hz
          (h1.symm.trans (e1.symm.trans (e.trans (e2.trans h2))))⟩)
      exact Or.inr (Or.inl ⟨hw.1,e1⟩)
    exact Or.inl ⟨hw,e⟩
  have hi : ∀ U, (Y ∩ U).ncard ≤ (rich G A r '' U).ncard := by
    intro U
    rw [← (hY.1.mono (show Y ∩ U ⊆ Y from inter_subset_left)).ncard_image]
    exact ncard_le_ncard (image_mono inter_subset_right)
  exact (not_le_of_gt hsize) ((ncard_le_ncard sub).trans ((ncard_union_le _ _).trans
    (Nat.add_le_add (hY.2 x y hxy _) ((ncard_union_le _ _).trans
      (by rw [two_mul]; exact Nat.add_le_add ((hi _).trans hx) ((hi _).trans hy))))))

def proxyCost (m L : ℕ) := 2*m + 2*m*(2*L) + m

omit [Nonempty V] [LinearOrder V] in
lemma change_chain {P : V → V} (G : SimpleGraph V) (x y z : V) :
    (P '' changes G x z).ncard ≤ (P '' changes G x y).ncard + (P '' changes G y z).ncard := by
  apply le_trans _ (ncard_union_le _ _)
  refine ncard_le_ncard ?_
  rintro _ ⟨w,hw,rfl⟩
  by_cases h : entry G x w = entry G y w
  · exact Or.inr ⟨w,fun e => hw (h.trans e),rfl⟩
  exact Or.inl ⟨w,h,rfl⟩

lemma tight_rows {A B : Set V} {u t L n : ℕ} (hg : HasFlipWidth G 2 k)
    (hba : B ⊆ A) (ht : 0 < t) (h : tight G r u t L A B)
    (hl : 2*(t+2*u) + u*n < L) (hbig : (traceFactor k * (2*L+1))^2 < 2^n) :
    ∀ x y, seed G B x = seed G B y →
      (rich G A r '' changes G x y).ncard ≤ 2*(t+2*u) + 2*(t+2*u)*(2*L) := by
  intro x y he
  obtain ⟨a,ha,hx⟩ := tight_covers hba ht h x
  obtain ⟨b,hb,hy⟩ := tight_covers hba ht h y
  have hf : Finer (rich G A r) (marks G B) :=
    fun x y e => marks_finer hba _ _ (rich_marks _ _ _ _ _ e)
  have hc := err_proxy hf rfl ha hb he hx hy
  have hs := proxy_small hg hba h hl hbig ha hb (seed_marks G B _ _ he) hx hy
  let P := rich G A r
  let C := marks G B
  have sub : P '' changes G a b ⊆ ⋃ c ∈ C '' changes G a b, P '' piece C c := by
    rintro _ ⟨w,hw,rfl⟩
    exact mem_biUnion (show C w ∈ C '' changes G a b from ⟨w,hw,rfl⟩)
      (show P w ∈ P '' piece C (C w) from ⟨w,rfl,rfl⟩)
  have h1 := (ncard_le_ncard sub).trans ((size_union _ _ hs).trans (Nat.mul_le_mul_right _ hc))
  have h2 := change_chain (P := P) G x a y
  have h3 := change_chain (P := P) G a b y
  rw [changes_comm G b y] at h3
  unfold P at *
  omega

-- Choose a single directed default for each pair of coarse classes.
lemma directed_table {A B : Set V} {u t L n : ℕ} (hg : HasFlipWidth G 2 k)
    (hba : B ⊆ A) (ht : 0 < t) (h : tight G r u t L A B)
    (hl : 2*(t+2*u) + u*n < L) (hbig : (traceFactor k * (2*L+1))^2 < 2^n) :
    ∃ F : V → V → Bool, ∀ x, (rich G A r '' {y |
      ¬ (G.Adj x y ↔ F (seed G B x) (seed G B y) = true)}).ncard ≤ proxyCost (t+2*u) L := by
  classical
  let P := rich G A r
  let C := seed G B
  let f := Function.invFun C
  choose g hg' hcov using tight_covers hba ht h
  let F := fun a b => decide (G.Adj (g (f a)) (f b))
  have h1 : ∀ x, C x = C (f (C x)) := fun x => (Function.invFun_eq ⟨x,rfl⟩).symm
  refine ⟨F,?_⟩
  intro x
  have hb := tight_rows hg hba ht h hl hbig x (f (C x)) (h1 x)
  refine le_trans ?_ ((change_chain (P := P) G x (f (C x)) (g (f (C x)))).trans
    (Nat.add_le_add hb (hcov _)))
  refine ncard_le_ncard (image_mono ?_)
  intro y hy
  change entry G x y ≠ entry G (g (f (C x))) y
  intro he
  have he' := marks_eq.mp (seed_marks G B _ _ (h1 y)) _ (hg' (f (C x)))
  rw [entry_symm G y, entry_symm G (f (C y))] at he'
  have ha := congrArg Prod.snd (he.trans he')
  exact hy (by simpa only [F,C,entry,decide_eq_true_eq,decide_eq_decide] using ha)


-- Symmetrize by minimizing errors on the grid of representatives.
def rect (P C : V → V) (a b : V) :=
  (samples P ∩ piece C a) ×ˢ (samples P ∩ piece C b)

def misses (G : SimpleGraph V) (P C : V → V) (a b : V) (e : Bool) :=
  {p | p ∈ rect P C a b ∧ ¬ (G.Adj p.1 p.2 ↔ e = true)}

omit [Nonempty V] in
lemma miss_symm (G : SimpleGraph V) (P C : V → V) (a b : V) (e : Bool) :
    (misses G P C a b e).ncard = (misses G P C b a e).ncard := by
  have sub : ∀ u v, Prod.swap '' misses G P C u v e ⊆ misses G P C v u e := by
    rintro u v _ ⟨⟨x,y⟩,⟨⟨hx,hy⟩,hn⟩,rfl⟩
    exact ⟨⟨hy,hx⟩,fun h => hn ((G.adj_comm x y).trans h)⟩
  have hs : ∀ u v, (misses G P C u v e).ncard ≤ (misses G P C v u e).ncard := by
    intro u v
    rw [← ncard_image_of_injective _ (Prod.swap_injective (α := V) (β := V))]
    exact ncard_le_ncard (sub u v)
  exact le_antisymm (hs a b) (hs b a)

lemma majority_table (G : SimpleGraph V) (P C : V → V) :
    ∃ F : V → V → Bool, (∀ a b, F a b = F b a) ∧
      ∀ a b e, F a b ≠ e → (rect P C a b).ncard ≤ 2*(misses G P C a b e).ncard := by
  classical
  let m := fun a b e => (misses G P C a b e).ncard
  let F := fun a b => decide (m a b true ≤ m a b false)
  refine ⟨F, ?_, ?_⟩
  · intro a b
    unfold F m
    rw [miss_symm G P C a b true, miss_symm G P C a b false]
  intro a b e hn
  have hh : m a b (F a b) ≤ m a b e := by
    unfold F
    by_cases h : m a b true ≤ m a b false
    · simp only [decide_eq_true h]
      cases e <;> simp_all
    · simp only [decide_eq_false h]
      cases e <;> simp_all
      omega
  have sub : rect P C a b ⊆ misses G P C a b (F a b) ∪ misses G P C a b e := by
    intro p hp
    by_cases h : G.Adj p.1 p.2 ↔ e = true
    · left
      refine ⟨hp,fun eq => hn ?_⟩
      exact Bool.eq_iff_iff.mpr (eq.symm.trans h)
    exact Or.inr ⟨hp,h⟩
  rw [two_mul]
  exact (ncard_le_ncard sub).trans ((ncard_union_le _ _).trans (Nat.add_le_add_right hh _))

omit [Nonempty V] in
lemma miss_row (G : SimpleGraph V) (P C : V → V) {F : V → V → Bool}
    (h : ∀ x, (P '' {y | ¬ (G.Adj x y ↔ F (C x) (C y) = true)}).ncard ≤ m) (a : V) :
    {p : V × V | p ∈ (samples P ∩ piece C a) ×ˢ samples P ∧
      ¬ (G.Adj p.1 p.2 ↔ F a (C p.2) = true)}.ncard ≤ (samples P ∩ piece C a).ncard*m := by
  let E := fun x => {y | ¬ (G.Adj x y ↔ F (C x) (C y) = true)}
  let L := fun x => ({x} : Set V) ×ˢ (samples P ∩ E x)
  have hl : ∀ x, (L x).ncard ≤ m := by
    intro x
    rw [show L x = {x} ×ˢ (samples P ∩ E x) from rfl, ncard_prod,ncard_singleton,one_mul]
    rw [← ((samples_inj P).mono (show samples P ∩ E x ⊆ samples P from inter_subset_left)).ncard_image]
    exact (ncard_le_ncard (image_mono inter_subset_right)).trans (h x)
  apply le_trans _ (size_union (samples P ∩ piece C a) L (fun x _ => hl x))
  refine ncard_le_ncard ?_
  rintro ⟨x,y⟩ ⟨⟨hx,hy⟩,he⟩
  refine mem_biUnion hx ?_
  exact ⟨rfl,hy,fun e => he (by rw [← show C x = a from hx.2]; exact e)⟩

lemma count_disagree (G : SimpleGraph V) {P C : V → V} (hp : Finer P C)
    {F J : V → V → Bool}
    (h : ∀ x, (P '' {y | ¬ (G.Adj x y ↔ F (C x) (C y) = true)}).ncard ≤ m)
    (hj : ∀ a b e, J a b ≠ e → (rect P C a b).ncard ≤ 2*(misses G P C a b e).ncard)
    (v : V) : (P '' {y | J (C v) (C y) ≠ F (C v) (C y)}).ncard ≤ 2*m := by
  classical
  let a := C v
  let X := samples P ∩ piece C a
  let Y := samples P ∩ {y | J a (C y) ≠ F a (C y)}
  let D := {p : V × V | p ∈ X ×ˢ samples P ∧ ¬ (G.Adj p.1 p.2 ↔ F a (C p.2) = true)}
  have hpos : 0 < X.ncard := by
    obtain ⟨x,hx,he⟩ := sample_exists P v
    exact (ncard_pos (toFinite _)).mpr ⟨x,hx,hp x v he⟩
  have he : P '' {y | J (C v) (C y) ≠ F (C v) (C y)} ⊆ P '' Y := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,e⟩ := sample_exists P y
    exact ⟨z,⟨hz,by change J a (C z) ≠ F a (C z); rw [hp _ _ e]; exact hy⟩,e⟩
  apply ((ncard_le_ncard he).trans (ncard_image_le (toFinite _))).trans
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [← ncard_prod, Nat.mul_left_comm]
  apply le_trans _ (Nat.mul_le_mul_left 2 (miss_row G P C h a))
  let T := (toFinite (range C)).toFinset
  let f := fun p : V × V => C p.2
  have ht : ∀ p, f p ∈ T := by intro p; simp [T,f]
  rw [← card_fibers (X ×ˢ Y) f T (fun p _ => ht p),
    ← card_fibers D f T (fun p _ => ht p), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  by_cases hne : J a b ≠ F a b
  · have sub : {p | p ∈ X ×ˢ Y ∧ f p = b} ⊆ rect P C a b :=
      fun p hp' => ⟨hp'.1.1,hp'.1.2.1,hp'.2⟩
    apply (ncard_le_ncard sub).trans
    apply (hj a b _ hne).trans
    apply Nat.mul_le_mul_left
    refine ncard_le_ncard ?_
    rintro p ⟨⟨hx,hy⟩,hw⟩
    have hy' : C p.2 = b := hy.2
    exact ⟨⟨⟨hx,hy.1⟩,by rw [hy']; exact hw⟩,hy'⟩
  · have hem : {p | p ∈ X ×ˢ Y ∧ f p = b} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro p ⟨⟨_,hy⟩,rfl⟩
      exact hne hy.2
    rw [hem,ncard_empty]
    exact Nat.zero_le _

theorem table_flip {P C : V → V} (hp : Finer P C) {F : V → V → Bool}
    (h : ∀ x, (P '' {y | ¬ (G.Adj x y ↔ F (C x) (C y) = true)}).ncard ≤ m) :
    ∃ J, Compatible G C J ∧ ∀ x, (P '' {y | J.Adj x y}).ncard ≤ 3*m := by
  obtain ⟨b,hb,hm⟩ := majority_table G P C
  let J := flipGraph G C b hb
  refine ⟨J,⟨b,fun _ _ he => and_iff_right he⟩,?_⟩
  intro x
  let A := {y | ¬ (G.Adj x y ↔ F (C x) (C y) = true)}
  let B := {y | b (C x) (C y) ≠ F (C x) (C y)}
  have sub : {y | J.Adj x y} ⊆ A ∪ B := by
    intro y hy
    have hh := hy.2
    apply or_iff_not_imp_right.mpr
    intro he
    rw [show b (C x) (C y) = F (C x) (C y) from not_not.mp he] at hh
    change ¬ (G.Adj x y ↔ F (C x) (C y) = true)
    split at hh <;> tauto
  apply (ncard_le_ncard (image_mono (f := P) sub)).trans
  rw [image_union,show 3*m = m+2*m by omega]
  exact (ncard_union_le _ _).trans (Nat.add_le_add (h x) (count_disagree G hp h hm x))


lemma rich_le (G : SimpleGraph V) (A : Set V) {i j : ℕ} (h : i ≤ j) :
    Finer (rich G A j) (rich G A i) := by
  induction j, h using Nat.le_induction with
  | base => exact fun _ _ he => he
  | succ j _ ih => exact fun x y e => ih x y (up_finer _ _ _ _ e)

omit [LinearOrder V] in
lemma up_adj {P : V → V} (hc : Compatible G P H) {x y z : V}
    (he : up G P x = up G P y) (ha : H.Adj x z) :
    ∃ w, H.Adj y w ∧ P w = P z := by
  classical
  obtain ⟨w,hw,he'⟩ := up_move he z
  obtain ⟨b,hb⟩ := hc
  have hn := ha.ne
  simp only [entry, Prod.mk.injEq, decide_eq_decide] at he'
  have hy : y ≠ w := mt he'.1.mp hn
  refine ⟨w,(hb y w hy).mpr ?_,hw⟩
  rw [hw,← up_finer G P _ _ he]
  have hx := (hb x z hn).mp ha
  rw [he'.2]
  exact hx

lemma rich_walk {A : Set V} (hc : Compatible G (seed G A) H) {x y z : V}
    (he : rich G A r x = rich G A r y) (hw : Within H r x z) :
    ∃ w, Within H r y w ∧ seed G A w = seed G A z := by
  induction r generalizing x y with
  | zero =>
    obtain ⟨p,hp⟩ := hw
    have e := SimpleGraph.Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hp)
    subst z
    exact ⟨y,center_mem _ _ _,he.symm⟩
  | succ r ih =>
    obtain ⟨p,hp⟩ := hw
    cases p with
    | nil => exact ⟨y,center_mem _ _ _,rich_seed _ _ _ _ _ he.symm⟩
    | cons e p =>
      obtain ⟨w,hw,he'⟩ := up_adj (hc.finer (rich_seed G A r)) he e
      obtain ⟨a,ha,hs⟩ := ih he'.symm ⟨p,by simpa using hp⟩
      exact ⟨a,within_mono_radius (by omega) (within_trans (direct hw) ha),hs⟩

lemma bound_rich_ball {A : Set V} (hc : Compatible G (seed G A) H)
    (h : ∀ x, (rich G A r '' {y | H.Adj x y}).ncard ≤ m) (x : V) :
    (seed G A '' ball H r x).ncard ≤ (m+1)^r := by
  induction r generalizing x with
  | zero =>
    have hs : ball H 0 x ⊆ {x} := by
      rintro y ⟨p,hp⟩
      exact (SimpleGraph.Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hp)).symm
    exact (ncard_le_ncard (image_mono hs)).trans (by simp)
  | succ r ih =>
    let P := rich G A r
    let S := insert x {y | H.Adj x y}
    let f := Function.invFun P
    let W := fun a => seed G A '' ball H r (f a)
    have h' : ∀ v, (P '' {y | H.Adj v y}).ncard ≤ m := fun v =>
      (finer_count (rich_le G A (Nat.le_succ r)) _).trans (h v)
    have hs : (P '' S).ncard ≤ m+1 := by
      rw [show S = insert x {y | H.Adj x y} from rfl, image_insert_eq]
      exact (ncard_insert_le _ _).trans (Nat.add_le_add_right (h' x) _)
    have sub : seed G A '' ball H (r+1) x ⊆ ⋃ a ∈ P '' S, W a := by
      rintro _ ⟨z,⟨p,hp⟩,rfl⟩
      have ha : ∃ a ∈ S, Within H r a z := by
        cases p with
        | nil => exact ⟨x,Or.inl rfl,center_mem _ _ _⟩
        | cons e p => exact ⟨_,Or.inr e,p,by simpa using hp⟩
      obtain ⟨a,ha,hw⟩ := ha
      have he : P a = P (f (P a)) := (Function.invFun_eq ⟨a,rfl⟩).symm
      obtain ⟨w,h1,h2⟩ := rich_walk hc he hw
      exact mem_biUnion (show P a ∈ P '' S from ⟨a,ha,rfl⟩)
        (show seed G A z ∈ W (P a) from ⟨w,h1,h2⟩)
    rw [pow_succ']
    exact (ncard_le_ncard sub).trans ((size_union _ W (fun _ _ => ih h' _)).trans
      (Nat.mul_le_mul_right _ hs))

lemma tight_step {A B : Set V} {u t L n : ℕ} (hg : HasFlipWidth G 2 k)
    (hba : B ⊆ A) (ht : 0 < t) (h : tight G r u t L A B)
    (hl : 2*(t+2*u) + u*n < L) (hbig : (traceFactor k * (2*L+1))^2 < 2^n) :
    Step G r ((3*proxyCost (t+2*u) L+1)^r) (seed G A) (seed G B) := by
  obtain ⟨F,hF⟩ := directed_table hg hba ht h hl hbig
  have hf := seed_mono (G := G) hba
  have hp : Finer (rich G A r) (seed G B) :=
    fun x y e => hf _ _ (rich_seed _ _ _ x y e)
  obtain ⟨J,hj,hJ⟩ := table_flip hp hF
  refine ⟨hf,fun x => ?_⟩
  have sub : allBall G (seed G B) r x ⊆ ball J r x := fun _ e => e J hj
  exact (ncard_le_ncard (image_mono sub)).trans (bound_rich_ball (hj.finer hf) hJ x)


-- Nested sets of marks are chosen simultaneously. Inserting the same
-- test vertices at levels 0 through i+1 spends only the budget at i.
def feasible (G : SimpleGraph V) (r u t L N : ℕ) (A : ℕ → Set V) :=
  A 0 = univ ∧ A (N+1) = ∅ ∧ (∀ j, A (j+1) ⊆ A j) ∧
    ∀ j < N, u*(A (j+1)).ncard ≤ u*(A (j+2)).ncard + budget G r u t L (A j) (A (j+1))

omit [Finite V] in
lemma feasible_empty (G : SimpleGraph V) (r u t L N : ℕ) :
    feasible G r u t L N (fun j => if j = 0 then univ else ∅) := by
  refine ⟨by simp, by simp,fun j => by simp,fun j _ => by simp⟩

omit [Nonempty V] [LinearOrder V] in
lemma union_cost {A B : Set V} (h : B ⊆ A) (Z : Set V) :
    (A ∪ Z).ncard + B.ncard ≤ (B ∪ Z).ncard + A.ncard := by
  have h1 := ncard_union_add_ncard_inter A Z
  have h2 := ncard_union_add_ncard_inter B Z
  have h3 := ncard_le_ncard (inter_subset_inter h (Subset.refl Z))
  omega

lemma feasible_add {A : ℕ → Set V} {u t L N i : ℕ}
    (hf : feasible G r u t L N A) (hi : i < N) (Z : Set V)
    (hg : budget G r u t L (A i) (A (i+1)) + u*Z.ncard ≤
      budget G r u t L (A i ∪ Z) (A (i+1) ∪ Z)) :
    feasible G r u t L N (fun j => if j ≤ i+1 then A j ∪ Z else A j) := by
  obtain ⟨h0,hn,hs,hb⟩ := hf
  refine ⟨by simp [h0], by simp [hn,show ¬N+1 ≤ i+1 by omega],?_,?_⟩
  · intro j
    dsimp only
    by_cases hj : j+1 ≤ i+1
    · simpa only [if_pos hj, if_pos (show j ≤ i+1 by omega)] using
        union_subset_union (hs j) (Subset.refl Z)
    · rw [if_neg hj]
      split
      · exact (hs _).trans subset_union_left
      · exact hs j
  intro j hj
  dsimp only
  have hh := hb j hj
  rcases lt_trichotomy j i with h|rfl|h
  · rw [if_pos (show j+1 ≤ i+1 by omega), if_pos (show j+2 ≤ i+1 by omega),
      if_pos (show j ≤ i+1 by omega)]
    have h1 := budget_mono (show A j ⊆ A j ∪ Z from subset_union_left)
      (show A (j+1) ⊆ A (j+1) ∪ Z from subset_union_left) G r u t L
    have h2 := Nat.mul_le_mul_left u (union_cost (hs (j+1)) Z)
    rw [Nat.mul_add, Nat.mul_add, show j+1+1 = j+2 from rfl] at h2
    omega
  · rw [if_pos le_rfl, if_neg (show ¬j+2 ≤ j+1 by omega), if_pos (Nat.le_succ j)]
    have h2 := Nat.mul_le_mul_left u (ncard_union_le (A (j+1)) Z)
    rw [Nat.mul_add] at h2
    omega
  · rw [if_neg (show ¬ j+1 ≤ i+1 by omega), if_neg (show ¬j+2 ≤ i+1 by omega)]
    apply hh.trans
    apply Nat.add_le_add_left
    apply budget_mono _ (Subset.refl _)
    split
    · exact subset_union_left
    · exact Subset.refl _

lemma feasible_tight (G : SimpleGraph V) (r u t L N : ℕ) :
    ∃ A, feasible G r u t L N A ∧ ∀ i < N, tight G r u t L (A i) (A (i+1)) := by
  classical
  let F := {A : ℕ → Set V | feasible G r u t L N A}
  let w := fun A : ℕ → Set V => ∑ j ∈ Finset.range (N+1), (A j).ncard
  have hbd : w '' F ⊆ Iic ((N+1)*(univ : Set V).ncard) := by
    rintro _ ⟨A,_,rfl⟩
    change w A ≤ _
    calc
      _ ≤ ∑ _j ∈ Finset.range (N+1), (univ : Set V).ncard :=
        Finset.sum_le_sum fun _ _ => ncard_le_ncard (subset_univ _)
      _ = _ := by simp
  have hex : (w '' F).Nonempty :=
    (show F.Nonempty from ⟨fun j => if j = 0 then univ else ∅,feasible_empty G r u t L N⟩).image w
  obtain ⟨_,⟨A,hA,rfl⟩,hmax⟩ :=
    exists_max_image (w '' F) id ((finite_Iic _).subset hbd) hex
  refine ⟨A,hA,?_⟩
  intro i hi Z hz
  by_contra! h
  let B := fun j => if j ≤ i+1 then A j ∪ Z else A j
  have hb : B ∈ F := feasible_add hA hi Z h
  have hlt : w A < w B := by
    refine Finset.sum_lt_sum (fun j _ => ncard_le_ncard (show A j ⊆ B j from ?_)) ?_
    · unfold B
      split
      · exact subset_union_left
      · exact Subset.refl _
    · refine ⟨i+1,Finset.mem_range.mpr (by omega),?_⟩
      simp only [B, if_pos le_rfl]
      exact ncard_lt_ncard ⟨subset_union_left,fun hs => hz (subset_union_right.trans hs)⟩
  exact (not_lt_of_ge (hmax _ ⟨B,hb,rfl⟩)) hlt

def rate (b : ℕ) := 24*(b+1)

lemma budget_decay {a b c e : ℕ}
    (h : rate b * c ≤ rate b * e + (3*(b*(a+1)) + rate b))
    (hc : 8 < c) (he : 2*e ≤ c) : 2*c ≤ a := by
  by_contra! ha
  have h1 := Nat.mul_le_mul_left b (show a+1 ≤ 2*c by omega)
  have h2 := Nat.mul_le_mul_left (b+1) he
  have h3 := Nat.mul_le_mul_left b (show 9 ≤ c by omega)
  unfold rate at h
  nlinarith

theorem small_last {b L N : ℕ} {A : ℕ → Set V} (hg : HasFlipWidth G 2 k)
    (hb : Growth G r b) (hn : (univ : Set V).ncard < N)
    (ha : feasible G r (rate b) (packLimit k (rate b)) L N A) :
    (A N).ncard ≤ 8 := by
  by_contra! h
  have hh : ∀ j, j ≤ N → 8+j < (A (N-j)).ncard ∧
      2*(A (N-j+1)).ncard ≤ (A (N-j)).ncard := by
    intro j
    induction j with
    | zero => intro _; simpa [ha.2.1] using h
    | succ j ih =>
      intro hj
      obtain ⟨h1,h2⟩ := ih (by omega)
      let i := N-(j+1)
      have hi : i+1 = N-j := by unfold i; omega
      have h3 := ha.2.2.2 i (by unfold i; omega)
      have h4 := h3.trans (Nat.add_le_add_left (budget_bound hg hb (rate b) L _ _) _)
      rw [show i+2 = N-j+1 by omega,hi] at h4
      have he := budget_decay h4 (by omega) h2
      rw [hi]
      unfold i at he
      exact ⟨by omega,he⟩
  have h0 := (hh N le_rfl).1
  rw [Nat.sub_self,ha.1] at h0
  omega


lemma pack_pos (k u : ℕ) : 0 < packLimit k u := by
  unfold packLimit packScale
  positivity

-- The last bounded set of marks allows all remaining parts to be
-- coalesced in one final transition.
lemma close_chain {N b : ℕ} {A : ℕ → Set V} (h0 : A 0 = univ)
    (hs : ∀ i < N, Step G r k (seed G (A i)) (seed G (A (i+1))))
    (hl : (range (seed G (A N))).ncard ≤ b) : PartitionBound G r (max k b) := by
  let a := Classical.arbitrary V
  have hh : PathParts G r (max k b) (seed G (A 0)) (seed G (A N)) := by
    refine ⟨N,fun i => seed G (A i.val),rfl,rfl,?_⟩
    intro i
    exact ⟨(hs i i.isLt).1,fun v => ((hs i i.isLt).2 v).trans (le_max_left _ _)⟩
  have he : Step G r (max k b) (seed G (A N)) (fun _ => a) := by
    refine ⟨fun _ _ _ => rfl,fun v => ?_⟩
    exact (ncard_le_ncard (image_subset_range _ _)).trans (hl.trans (le_max_right _ _))
  obtain ⟨t,P,hi,hf,hstep⟩ := hh.add he
  refine ⟨t,P,?_,?_,hstep⟩
  · rw [hi,h0]
    exact fun x y h => marks_inj (G := G) (seed_marks G _ _ _ h)
  · rw [hf]
    exact fun _ _ => rfl

theorem profile_parts (f : ℕ → ℕ) (r : ℕ) :
    ∃ w : ℕ, ∀ (U : Type) [Nonempty U] [Finite U] [LinearOrder U] (K : SimpleGraph U),
      profile K f → PartitionBound K r w := by
  obtain ⟨b,hb⟩ := rich_growth f r
  let u := rate b
  let t := packLimit (f 2) u
  let m := t + 2*u
  obtain ⟨L,n,_,hl,hbig⟩ := sample_numbers (traceFactor (f 2)) u (m+1)
  have hl' : 2*m + u*n < L := by omega
  refine ⟨max ((3*proxyCost m L+1)^r) (b*9), ?_⟩
  intro U _ _ _ K hf
  let N := (univ : Set U).ncard + 1
  obtain ⟨A,ha,hs⟩ := feasible_tight K r u t L N
  have he : (A N).ncard ≤ 8 := small_last (hf 2) (hb U K hf) (Nat.lt_succ_self _) ha
  have hc := range_finer (rich_seed K (A N) r)
  have hlast := hc.trans (((hb U K hf) (A N)).trans
    (Nat.mul_le_mul_left b (show (A N).ncard + 1 ≤ 9 by omega)))
  apply close_chain ha.1 _ hlast
  intro i hi
  exact tight_step (hf 2) (ha.2.2.1 i) (pack_pos _ _) (hs i hi) hl' hbig

theorem from_strategy : UniformConverse := by
  intro f r
  obtain ⟨w,hw⟩ := profile_parts f (3*r+1)
  refine ⟨w*2^w,?_⟩
  intro n G hf
  exact merge_of_partition (hw _ G hf)

end Width

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/arxiv-2502.18065.R1.lean#L64-L67 (via LTS Wiki)

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_18065.main := by
  have hForward : Width.UniformConverse := by
    exact Width.from_strategy
  have hReverse := Width.from_merge
  intro C
  constructor
  · intro h r
    choose f hf using h
    obtain ⟨k, hk⟩ := hForward f r
    exact ⟨k, fun n G hC => hk n G (fun s => hf s n G hC)⟩
  · intro h r
    obtain ⟨k, hk⟩ := h (2*r)
    exact ⟨k + 2^k, fun n G hC => hReverse n G r k (hk n G hC)⟩
