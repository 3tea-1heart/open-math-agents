import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R2_H3_R1

-- Step LinearArboricityConjecture.linear_arboricity_conjecture.variants.regular.R2.H3.R1.H1
-- Credit: @Inous2018

/-!
Proof of hypothesis H1 of reduction LinearArboricityConjecture.linear_arboricity_conjecture.variants.regular.R2.H3.R1:
every (2*k + 1)-regular simple graph on at most 10 vertices decomposes into k + 1 linear forests.
-/

open Finset SimpleGraph LinearArboricityConjecture

private def decodePos (w : ℕ) (v : ℕ) : ℕ :=
  (w >>> (5 * v)) &&& 31

private def isPathAdj (a b : ℕ) : Bool :=
  (a + 1 == b) || (b + 1 == a)

private def listAllFin : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | i + 1, f => f i && listAllFin i f

private def listAllPairsInner (u : ℕ) (f : ℕ → ℕ → Bool) : ℕ → Bool
  | 0 => true
  | v + 1 => (if u < v then f u v else true) && listAllPairsInner u f v

private def listAllPairsAux (n : ℕ) (f : ℕ → ℕ → Bool) : ℕ → Bool
  | 0 => true
  | u + 1 => listAllPairsInner u f n && listAllPairsAux n f u

private def countHits : ℕ → (ℕ → ℕ) → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | i + 1, ws, u, v =>
      (if isPathAdj (decodePos (ws i) u) (decodePos (ws i) v) then 1 else 0) +
        countHits i ws u v

private def verifyWitness (n m : ℕ) (adj : ℕ → ℕ → Bool) (ws : ℕ → ℕ) : Bool :=
  listAllFin m (fun i =>
    listAllPairsAux n (fun u v => decodePos (ws i) u != decodePos (ws i) v) n) &&
  listAllPairsAux n (fun u v =>
    countHits m ws u v == (if adj u v then 1 else 0)) n

private def pathGraph {n : ℕ} (pos : Fin n → ℕ) : SimpleGraph (Fin n) where
  Adj u v := pos u + 1 = pos v ∨ pos v + 1 = pos u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

private lemma decomp_of_equiv {V W : Type*} (e : V ≃ W)
    {G : SimpleGraph V} {G' : SimpleGraph W} {m : ℕ}
    (hadj : ∀ u v, G.Adj u v ↔ G'.Adj (e u) (e v))
    (h : HasLinearForestDecomposition G' m) :
    HasLinearForestDecomposition G m := by
  obtain ⟨D', hD'f, hD'e⟩ := h
  refine ⟨fun i => (D' i).comap e, fun i => ⟨⟨(hD'f i).1.1.of_comap e.toEmbedding, fun v => ?_⟩,
    fun u v huv => (hadj u v).mpr ((hD'f i).2 huv)⟩,
    fun u v => (hadj u v).trans (hD'e (e u) (e v))⟩
  rw [← Set.ncard_image_of_injective _ e.injective]
  have himg : e '' (((D' i).comap e).neighborSet v) = (D' i).neighborSet (e v) := by
    ext w
    refine ⟨?_, fun hw => ⟨e.symm w, ?_, e.apply_symm_apply w⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · show (D' i).Adj (e v) (e (e.symm w))
      rwa [e.apply_symm_apply]
  rw [himg]
  exact (hD'f i).1.2 (e v)

private lemma card_cases {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hcard : Fintype.card V ≤ 10) (hreg : ∀ v, G.degree v = 2 * k + 1) :
    k = 0 ∨ k = 1 ∨
      (Fintype.card V = 6 ∧ k = 2) ∨
      (Fintype.card V = 8 ∧ k = 2) ∨
      (Fintype.card V = 8 ∧ k = 3) ∨
      (Fintype.card V = 10 ∧ k = 2) ∨
      (Fintype.card V = 10 ∧ k = 3) ∨
      (Fintype.card V = 10 ∧ k = 4) := by
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  simp only [hreg, sum_const, card_univ, smul_eq_mul] at hsum
  have heven : 2 ∣ Fintype.card V := by
    have h2 : 2 ∣ Fintype.card V * (2 * k + 1) := ⟨G.edgeFinset.card, hsum⟩
    rcases Nat.prime_two.dvd_mul.mp h2 with h | h
    · exact h
    · obtain ⟨m, hm⟩ := h; omega
  obtain ⟨n, hn⟩ := heven
  let v₀ : V := Classical.choice ‹Nonempty V›
  have hlt : 2 * k + 1 < Fintype.card V := hreg v₀ ▸ G.degree_lt_card_verts v₀
  omega

private lemma decomp_k0 {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v, G.degree v = 1) :
    HasLinearForestDecomposition G 1 := by
  refine ⟨fun _ => G, fun _ => ⟨⟨fun v c hc => ?_, fun v => ?_⟩, le_rfl⟩,
    fun u v => ⟨fun h => ⟨0, h, fun j _ => Subsingleton.elim j 0⟩, fun ⟨_, h, _⟩ => h⟩⟩
  · have h1 : (G.neighborFinset v).card ≤ 1 := by rw [G.card_neighborFinset_eq_degree, hreg v]
    exact hc.snd_ne_penultimate <| Finset.card_le_one.mp h1 c.snd
      ((G.mem_neighborFinset _ _).mpr (c.adj_snd hc.not_nil))
      c.penultimate ((G.mem_neighborFinset _ _).mpr (c.adj_penultimate hc.not_nil).symm)
  · rw [← G.coe_neighborFinset, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree, hreg v]
    omega

private lemma decomp_k1 {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v, G.degree v = 3) :
    HasLinearForestDecomposition G 2 := by
  have hreg0 (v : V) : (G.neighborSet v).ncard = 3 := by
    rw [← hreg v, ← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]
  suffices ∀ (G' : SimpleGraph V), (∀ v, (G'.neighborSet v).ncard = 3) →
      HasLinearForestDecomposition G' 2 from this G hreg0
  intro G' hreg'
  classical
  let deg (H : SimpleGraph V) (v : V) : ℕ := (H.neighborSet v).ncard
  have hcn (H : SimpleGraph V) (v : V) [Fintype (H.neighborSet v)] : (H.neighborFinset v).card = deg H v := by
    rw [← Set.ncard_coe_finset, H.coe_neighborFinset]
  have hsub {A B : SimpleGraph V} (h : A ≤ B) (v : V) : A.neighborFinset v ⊆ B.neighborFinset v :=
    fun _ hw => (B.mem_neighborFinset _ _).mpr (h ((A.mem_neighborFinset _ _).mp hw))
  have hdle {A B : SimpleGraph V} (h : A ≤ B) (v : V) : deg A v ≤ deg B v := by
    simpa only [hcn] using card_le_card (hsub h v)
  have hdsup (A B : SimpleGraph V) (v : V) : deg (A ⊔ B) v ≤ deg A v + deg B v := by
    rw [← hcn, neighborFinset_sup]; simpa only [hcn] using card_union_le (A.neighborFinset v) (B.neighborFinset v)
  have hdsdiff (A B : SimpleGraph V) (h : B ≤ A) (v : V) : deg (A \ B) v = deg A v - deg B v := by
    rw [← hcn, neighborFinset_sdiff, card_sdiff_of_subset (hsub h v)]; simp only [hcn]
  have hdp (H : SimpleGraph V) {v w : V} (h : H.Adj v w) : 0 < deg H v :=
    hcn H v ▸ card_pos.mpr ⟨w, (H.mem_neighborFinset _ _).mpr h⟩
  have hae (H : SimpleGraph V) (a b v : V) : deg (H ⊔ edge a b) v ≤ deg H v + 1 := by
    refine (hdsup H (edge a b) v).trans (Nat.add_le_add_left ?_ _)
    rw [← hcn, card_le_one]
    intro x hx y hy
    have hx' := (mem_neighborFinset _ v x).mp hx; have hy' := (mem_neighborFinset _ v y).mp hy
    rw [edge_adj] at hx' hy'
    rcases hx'.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy'.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have haeu (H : SimpleGraph V) (a b v : V) (ha : v ≠ a) (hb : v ≠ b) : deg (H ⊔ edge a b) v = deg H v := by
    have he : (edge a b).neighborFinset v = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      have h := (mem_neighborFinset _ v x).mp hx; rw [edge_adj] at h
      exact h.1.elim (fun h => ha h.1) (fun h => hb h.1)
    rw [← hcn, neighborFinset_sup, he, union_empty, hcn]
  have hd2 (H : SimpleGraph V) {v x y : V} (hx : H.Adj v x) (hy : H.Adj v y) (hne : x ≠ y) : 2 ≤ deg H v := by
    have hc := card_le_card (show ({x, y} : Finset V) ⊆ H.neighborFinset v by
      simp only [insert_subset_iff, singleton_subset_iff, mem_neighborFinset, hx, hy, and_self])
    rw [card_insert_of_notMem (by simpa using hne), card_singleton, hcn] at hc; exact hc
  have hneq (H : SimpleGraph V) {v x y : V} (h : deg H v ≤ 1) (hx : H.Adj v x) (hy : H.Adj v y) : x = y :=
    not_not.mp fun hne => by have := hd2 H hx hy hne; omega
  have hcyc (H : SimpleGraph V) {v : V} {p : H.Walk v v} (hc : p.IsCycle) : 2 ≤ deg H v :=
    hd2 H (p.adj_snd hc.not_nil) (p.adj_penultimate hc.not_nil).symm hc.snd_ne_penultimate
  have hmax (P : SimpleGraph V → Prop) (hP : ∃ B ≤ G', P B) :
      ∃ B ≤ G', P B ∧ ∀ C ≤ G', P C → C.edgeSet.ncard ≤ B.edgeSet.ncard := by
    let S : Set ℕ := {m | ∃ B ≤ G', P B ∧ B.edgeSet.ncard = m}
    have hb : BddAbove S := ⟨G'.edgeSet.ncard, by rintro _ ⟨_, hB, _, rfl⟩; exact Set.ncard_le_ncard (edgeSet_mono hB)⟩
    obtain ⟨B, hB, hBP, hBc⟩ := Nat.sSup_mem (by obtain ⟨B, hB, hP⟩ := hP; exact ⟨_, B, hB, hP, rfl⟩) hb
    exact ⟨B, hB, hBP, fun C hC hCP => hBc ▸ le_csSup hb ⟨C, hC, hCP, rfl⟩⟩
  have hinit : ∃ B ≤ G', B.IsAcyclic ∧ (∀ v, deg B v ≤ 2) ∧ (∀ v, deg (G' \ B) v ≤ 2) := by
    obtain ⟨M, hMG, hM, hMm⟩ := hmax (fun M => ∀ v, deg M v ≤ 1) ⟨⊥, bot_le, fun _ => by simp [deg]⟩
    let U : Set V := {v | deg M v = 0}
    have hind {a b : V} (ha : a ∈ U) (hb : b ∈ U) : ¬G'.Adj a b := fun hab => by
      let M' := M ⊔ edge a b
      have hd (v : V) : deg M' v ≤ 1 := by
        by_cases h1 : v = a; · subst v; exact (hae M a b a).trans (by change deg M a + 1 ≤ 1; rw [show deg M a = 0 from ha])
        by_cases h2 : v = b; · subst v; exact (hae M a b b).trans (by change deg M b + 1 ≤ 1; rw [show deg M b = 0 from hb])
        exact (haeu M a b v h1 h2).le.trans (hM v)
      exact (hMm M' (sup_le hMG ((edge_le_iff (G := G')).mpr (Or.inr hab))) hd).not_gt <|
        Set.ncard_lt_ncard (edgeSet_strict_mono (lt_sup_edge M (s := a) (t := b) hab.ne fun h => (hdp M h).ne' ha))
    let t (u : U) := G'.neighborFinset (u : V)
    have hHall (S : Finset U) : S.card ≤ (S.biUnion t).card := by
      let W := S.biUnion t
      have hsum : ∑ u ∈ S, (t u).card = ∑ w ∈ W, (S.filter fun u => w ∈ t u).card := by
        calc _ = ∑ u ∈ S, ∑ w ∈ W, if w ∈ t u then 1 else 0 := sum_congr rfl fun u hu => by
              rw [← card_filter, show W.filter (· ∈ t u) = t u by ext w; exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_biUnion.mpr ⟨u, hu, h⟩, h⟩⟩]
          _ = _ := by rw [sum_comm]; simp only [card_filter]
      have hdeg (w : V) : (S.filter fun u => w ∈ t u).card ≤ 3 := by
        have h := card_le_card (show (S.filter fun u => w ∈ t u).image Subtype.val ⊆ G'.neighborFinset w from
          fun _ hy => by obtain ⟨u, hu, rfl⟩ := mem_image.mp hy; exact (G'.mem_neighborFinset _ _).mpr ((G'.mem_neighborFinset _ _).mp (mem_filter.mp hu).2).symm)
        rwa [card_image_of_injective _ Subtype.val_injective, hcn, show deg G' w = 3 from hreg' w] at h
      have hup : ∑ w ∈ W, (S.filter fun u => w ∈ t u).card ≤ W.card * 3 := by
        simpa [sum_const] using sum_le_sum fun w (_ : w ∈ W) => hdeg w
      have h3 (u : U) : (t u).card = 3 := by simp only [t, hcn, show deg G' u.1 = 3 from hreg' u.1]
      simp only [h3, sum_const, Nat.nsmul_eq_mul] at hsum; change S.card ≤ W.card; omega
    obtain ⟨f, hf, htf⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
    have hfa (u : U) : G'.Adj u.1 (f u) := (G'.mem_neighborFinset _ _).mp (htf u)
    have hout (u : U) : f u ∉ U := fun h => hind u.2 h (hfa u)
    let F := fromRel fun x y : V => ∃ hx : x ∈ U, f ⟨x, hx⟩ = y
    have hFG : F ≤ G' := fun x y h => by
      rw [fromRel_adj] at h
      rcases h.2 with ⟨hx, e⟩ | ⟨hy, e⟩
      · exact e ▸ hfa ⟨x, hx⟩
      · exact (e ▸ hfa ⟨y, hy⟩).symm
    have hFD (x : V) : deg F x ≤ 1 := by
      rw [← hcn, card_le_one]; intro y hy z hz
      have hy' := (F.mem_neighborFinset x y).mp hy; have hz' := (F.mem_neighborFinset x z).mp hz
      rw [fromRel_adj] at hy' hz'
      rcases hy'.2 with ⟨hx, hxy⟩ | ⟨hy, hyx⟩ <;> rcases hz'.2 with ⟨hx', hxz⟩ | ⟨hz, hzx⟩
      · exact hxy.symm.trans hxz
      · exact (hout ⟨z, hz⟩ (hzx.symm ▸ hx)).elim
      · exact (hout ⟨y, hy⟩ (hyx.symm ▸ hx')).elim
      · exact congrArg Subtype.val (hf (hyx.trans hzx.symm))
    let B := M ⊔ F
    have hBG : B ≤ G' := sup_le hMG hFG
    have hB2 (x : V) : deg B x ≤ 2 := by have := hdsup M F x; have := hM x; have := hFD x; change deg B x ≤ _ at *; omega
    have hB1 (x : V) : 1 ≤ deg B x := by
      by_cases hx : x ∈ U
      · exact (hdp F ((fromRel_adj _ _ _).mpr ⟨(hfa ⟨x, hx⟩).ne, Or.inl ⟨hx, rfl⟩⟩)).trans_le (hdle le_sup_right x)
      · exact (Nat.pos_of_ne_zero hx).trans_le (hdle le_sup_left x)
    have hacyc : B.IsAcyclic := fun v p hp => by
      have hu (x : V) (hx : x ∈ p.support) : x ∉ U := fun hxu => by
        have := hcyc B ((Walk.isCycle_rotate hx).mpr hp); have := hdsup M F x; have := hFD x
        have : deg M x = 0 := hxu; change deg B x ≤ _ at *; omega
      have hMa {a b : V} (ha : a ∉ U) (hb : b ∉ U) (hab : B.Adj a b) : M.Adj a b :=
        hab.elim id fun hF => by
          rw [fromRel_adj] at hF
          rcases hF.2 with h | h
          · exact (ha h.1).elim
          · exact (hb h.1).elim
      exact hp.snd_ne_penultimate <| hneq M (hM v)
        (hMa (hu v p.start_mem_support) (hu _ (p.getVert_mem_support 1)) (p.adj_snd hp.not_nil))
        (hMa (hu v p.start_mem_support) (hu _ (p.getVert_mem_support (p.length - 1))) (p.adj_penultimate hp.not_nil).symm)
    exact ⟨B, hBG, hacyc, hB2, fun x => by rw [hdsdiff G' B hBG, show deg G' x = 3 from hreg' x]; have := hB1 x; omega⟩
  obtain ⟨B, hBG, ⟨hBacyc, hB2, hR2⟩, hBm⟩ := hmax (fun H => H.IsAcyclic ∧ (∀ v, deg H v ≤ 2) ∧ ∀ v, deg (G' \ H) v ≤ 2) hinit
  have hRacyc : (G' \ B).IsAcyclic := by
    let R := G' \ B
    by_contra hn
    obtain ⟨u, p, hp⟩ : ∃ (u : V) (p : R.Walk u u), p.IsCycle := by simpa only [IsAcyclic, not_forall, not_not] using hn
    have hcv (x : V) (hx : x ∈ p.support) : deg B x ≤ 1 := by
      have := hcyc R ((Walk.isCycle_rotate hx).mpr hp); change 2 ≤ deg (G' \ B) x at this
      rw [hdsdiff G' B hBG, show deg G' x = 3 from hreg' x] at this; omega
    have hu := hcv u p.start_mem_support
    have hv := hcv _ (p.getVert_mem_support 1)
    have hw := hcv _ (p.getVert_mem_support (p.length - 1))
    have huv : R.Adj u p.snd := p.adj_snd hp.not_nil
    have huw : R.Adj u p.penultimate := (p.adj_penultimate hp.not_nil).symm
    have huniq {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (ha : deg B a ≤ 1) (hb : deg B b ≤ 1) (hc : deg B c ≤ 1)
        (hr1 : B.Reachable a b) (hr2 : B.Reachable a c) : b = c := by
      obtain ⟨q, hq⟩ := hr1.exists_isPath
      have hcl {x y : V} (hx : x ∈ q.support) (hxy : B.Adj x y) : y ∈ q.support := by
        obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
        have hqn : ¬q.Nil := Walk.not_nil_of_ne hab
        rcases i with _ | i
        · simp only [Walk.getVert_zero] at hxy; rw [hneq B ha hxy (q.adj_snd hqn)]; exact q.getVert_mem_support 1
        by_cases hend : i + 1 = q.length
        · rw [show q.getVert (i + 1) = b by rw [hend, Walk.getVert_length]] at hxy
          rw [hneq B hb hxy (q.adj_penultimate hqn).symm]; exact q.getVert_mem_support (q.length - 1)
        have hi1 : i < q.length := by omega
        have hi2 : i + 1 < q.length := by omega
        have hne : q.getVert i ≠ q.getVert (i + 1 + 1) := fun he => by
          have := hq.getVert_injOn (show i ∈ {j | j ≤ q.length} from hi1.le)
            (show i + 1 + 1 ∈ {j | j ≤ q.length} from Nat.succ_le_of_lt hi2) he; omega
        have h2 : y = q.getVert i ∨ y = q.getVert (i + 1 + 1) := by
          by_contra! hn
          have hs := card_le_card (show ({y, q.getVert i, q.getVert (i + 1 + 1)} : Finset V) ⊆ B.neighborFinset (q.getVert (i + 1)) by
            simp only [insert_subset_iff, singleton_subset_iff, mem_neighborFinset, hxy, (q.adj_getVert_succ hi1).symm, q.adj_getVert_succ hi2, and_self])
          rw [card_insert_of_notMem (by simp [hn.1, hn.2]), card_insert_of_notMem (by simpa using hne),
            card_singleton, hcn] at hs
          have := hB2 (q.getVert (i + 1)); omega
        rcases h2 with rfl | rfl
        · exact q.getVert_mem_support i
        · exact q.getVert_mem_support (i + 1 + 1)
      obtain ⟨w⟩ := hr2
      have hmem {x y : V} (w : B.Walk x y) (hx : x ∈ q.support) : y ∈ q.support := by
        induction w with | nil => exact hx | cons h _ ih => exact ih (hcl hx h)
      obtain ⟨i, hci, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (hmem w q.start_mem_support)
      by_cases hi0 : i = 0; · exact (hac (by simpa only [hi0, Walk.getVert_zero] using hci)).elim
      by_cases hie : i = q.length; · simpa only [hie, Walk.getVert_length] using hci
      have hi1 : i - 1 < q.length := by omega
      have hi2 : i < q.length := lt_of_le_of_ne hi hie
      have hp1 := (q.adj_getVert_succ hi1).symm; rw [show i - 1 + 1 = i by omega, hci] at hp1
      have hp2 := q.adj_getVert_succ hi2; rw [hci] at hp2
      have hne : q.getVert (i - 1) ≠ q.getVert (i + 1) := fun he => by
        have := hq.getVert_injOn (show i - 1 ∈ {j | j ≤ q.length} from hi1.le)
          (show i + 1 ∈ {j | j ≤ q.length} from Nat.succ_le_of_lt hi2) he; omega
      have := hd2 B hp1 hp2 hne; omega
    obtain ⟨v, huv, hv, hr⟩ : ∃ v, R.Adj u v ∧ deg B v ≤ 1 ∧ ¬B.Reachable u v := by
      by_cases hr : B.Reachable u p.snd
      · exact ⟨p.penultimate, huw, hw, fun hr' => hp.snd_ne_penultimate (huniq huv.ne huw.ne hu hv hw hr hr')⟩
      · exact ⟨p.snd, huv, hv, hr⟩
    let B' := B ⊔ edge u v
    have hB'2 (x : V) : deg B' x ≤ 2 := by
      by_cases h1 : x = u; · subst x; exact (hae B u v u).trans (by omega)
      by_cases h2 : x = v; · subst x; exact (hae B u v v).trans (by omega)
      exact (haeu B u v x h1 h2).le.trans (hB2 x)
    exact (hBm B' (sup_le hBG ((edge_le_iff (G := G')).mpr (Or.inr huv.1)))
      ⟨hBacyc.sup_edge_of_not_reachable hr, hB'2, fun x => (hdle (show G' \ B' ≤ G' \ B from fun _ _ e => ⟨e.1, fun hb => e.2 (Or.inl hb)⟩) x).trans (hR2 x)⟩).not_gt <|
      Set.ncard_lt_ncard (edgeSet_strict_mono (lt_sup_edge B (s := u) (t := v) huv.1.ne huv.2))
  let D (i : Fin 2) : SimpleGraph V := if i = 0 then B else G' \ B
  have hsub (i : Fin 2) : D i ≤ G' := by
    dsimp only [D]; split_ifs
    · exact hBG
    · exact fun _ _ e => e.1
  refine ⟨D, fun i => ⟨by dsimp only [D]; split_ifs; exact ⟨hBacyc, hB2⟩; exact ⟨hRacyc, hR2⟩, hsub i⟩, fun u v => ⟨fun hu => ?_, fun ⟨i, hi, _⟩ => hsub i hi⟩⟩
  by_cases h : B.Adj u v
  · exact ⟨0, by simpa only [D, if_pos rfl] using h, fun j hj => not_not.mp fun hn => (by simpa only [D, if_neg hn] using hj : (G' \ B).Adj u v).2 h⟩
  · have hR : (G' \ B).Adj u v := ⟨hu, h⟩
    refine ⟨1, by simpa only [D, if_neg (by decide : (1 : Fin 2) ≠ 0)] using hR, fun j hj => ?_⟩
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j with rfl | rfl
    · exact (h (by simpa only [D, if_pos rfl] using hj)).elim
    · rfl

private lemma isLinearForest_pathGraph {n : ℕ} (pos : Fin n → ℕ)
    (hinj : Function.Injective pos) :
    IsLinearForest (pathGraph pos) := by
  constructor
  · intro v₀ c hc
    have hne : c.support.toFinset.Nonempty := ⟨v₀, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨u, hu_fin, hmax⟩ := Finset.exists_max_image c.support.toFinset pos hne
    have hu : u ∈ c.support := List.mem_toFinset.mp hu_fin
    let c' := c.rotate u hu
    have hc' : c'.IsCycle := (Walk.isCycle_rotate hu).mpr hc
    have hsnd_mem : c'.snd ∈ c.support :=
      (Walk.mem_support_rotate_iff c u hu).mp (c'.getVert_mem_support 1)
    have hpen_mem : c'.penultimate ∈ c.support :=
      (Walk.mem_support_rotate_iff c u hu).mp (c'.getVert_mem_support (c'.length - 1))
    have hsnd_le : pos c'.snd ≤ pos u := hmax c'.snd (List.mem_toFinset.mpr hsnd_mem)
    have hpen_le : pos c'.penultimate ≤ pos u := hmax c'.penultimate (List.mem_toFinset.mpr hpen_mem)
    have hsnd_adj : (pathGraph pos).Adj u c'.snd := c'.adj_snd hc'.not_nil
    have hpen_adj : (pathGraph pos).Adj c'.penultimate u := c'.adj_penultimate hc'.not_nil
    have hpos_eq : pos c'.snd = pos c'.penultimate := by
      rcases hsnd_adj with h1 | h1 <;> rcases hpen_adj with h2 | h2 <;> omega
    exact hc'.snd_ne_penultimate (hinj hpos_eq)
  · intro v
    have hsub : (pathGraph pos).neighborSet v ⊆
        {w : Fin n | pos w = pos v + 1} ∪ {w : Fin n | pos w + 1 = pos v} := by
      intro w hw
      rcases hw with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    have h1 : ({w : Fin n | pos w = pos v + 1}).ncard ≤ 1 :=
      Set.ncard_le_one (Set.toFinite _) |>.mpr fun _ ha _ hb =>
        hinj (ha.trans hb.symm)
    have h2 : ({w : Fin n | pos w + 1 = pos v}).ncard ≤ 1 :=
      Set.ncard_le_one (Set.toFinite _) |>.mpr fun _ ha _ hb =>
        hinj (Nat.add_right_cancel (ha.trans hb.symm))
    calc ((pathGraph pos).neighborSet v).ncard
        ≤ ({w : Fin n | pos w = pos v + 1} ∪ {w : Fin n | pos w + 1 = pos v}).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ ({w : Fin n | pos w = pos v + 1}).ncard + ({w : Fin n | pos w + 1 = pos v}).ncard :=
          Set.ncard_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add h1 h2

private lemma listAllFin_spec : ∀ {m : ℕ} {f : ℕ → Bool},
    listAllFin m f = true → ∀ i < m, f i = true
  | 0, _, _, _, hi => by omega
  | m + 1, f, h, i, hi => by
      simp only [listAllFin, Bool.and_eq_true] at h
      by_cases him : i = m
      · subst him; exact h.1
      · exact listAllFin_spec h.2 i (by omega)

private lemma listAllPairsInner_spec {u : ℕ} {f : ℕ → ℕ → Bool} :
    ∀ {k : ℕ}, listAllPairsInner u f k = true → ∀ v, u < v → v < k → f u v = true
  | 0, _, _, _, hvk => by omega
  | k + 1, h, v, huv, hvk => by
      simp only [listAllPairsInner, Bool.and_eq_true] at h
      by_cases hvk' : v = k
      · subst hvk'
        simpa [huv] using h.1
      · exact listAllPairsInner_spec h.2 v huv (by omega)

private lemma listAllPairsAux_spec {n : ℕ} {f : ℕ → ℕ → Bool} :
    ∀ {k : ℕ}, listAllPairsAux n f k = true → ∀ u v, u < v → u < k → v < n → f u v = true
  | 0, _, _, _, _, huk, _ => by omega
  | k + 1, h, u, v, huv, huk, hvn => by
      simp only [listAllPairsAux, Bool.and_eq_true] at h
      by_cases huk' : u = k
      · subst huk'
        exact listAllPairsInner_spec h.1 v huv hvn
      · exact listAllPairsAux_spec h.2 u v huv (by omega) hvn

private lemma countHits_eq_zero : ∀ {m : ℕ} {ws : ℕ → ℕ} {u v : ℕ},
    countHits m ws u v = 0 →
      ∀ i < m, isPathAdj (decodePos (ws i) u) (decodePos (ws i) v) = false
  | 0, _, _, _, _, _, hi => by omega
  | m + 1, ws, u, v, h, i, hi => by
      simp only [countHits] at h
      have h1 : (if isPathAdj (decodePos (ws m) u) (decodePos (ws m) v) then 1 else 0) = 0 := by
        omega
      have h2 : countHits m ws u v = 0 := by omega
      by_cases him : i = m
      · subst him
        simpa using h1
      · exact countHits_eq_zero h2 i (by omega)

private lemma countHits_eq_one : ∀ {m : ℕ} {ws : ℕ → ℕ} {u v : ℕ},
    countHits m ws u v = 1 →
      ∃! i : Fin m, isPathAdj (decodePos (ws i.val) u) (decodePos (ws i.val) v) = true
  | 0, _, _, _, h => by simp [countHits] at h
  | m + 1, ws, u, v, h => by
      simp only [countHits] at h
      cases hp : isPathAdj (decodePos (ws m) u) (decodePos (ws m) v)
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, zero_add] at h
        obtain ⟨j, hj, huniq⟩ := countHits_eq_one h
        refine ⟨⟨j.val, by omega⟩, hj, fun i hi => ?_⟩
        ext
        by_cases him : i.val = m
        · simp [him, hp] at hi
        · have hj' : (⟨i.val, by omega⟩ : Fin m) = j := huniq ⟨i.val, by omega⟩ hi
          exact congrArg (fun x : Fin m => x.val) hj'
      · simp only [hp, ↓reduceIte] at h
        have h0 : countHits m ws u v = 0 := by omega
        refine ⟨⟨m, by omega⟩, hp, fun i hi => ?_⟩
        ext
        by_cases him : i.val = m
        · exact him
        · have hf := countHits_eq_zero h0 i.val (by omega)
          simp [hf] at hi

private lemma isPathAdj_iff (a b : ℕ) :
    isPathAdj a b = true ↔ a + 1 = b ∨ b + 1 = a := by
  simp [isPathAdj]

private lemma decomp_of_verifyWitness {n m : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (adj : ℕ → ℕ → Bool) (ws : ℕ → ℕ)
    (hadj : ∀ (u v : Fin n), u.val < v.val → (adj u.val v.val = true ↔ G.Adj u v))
    (hok : verifyWitness n m adj ws = true) :
    HasLinearForestDecomposition G m := by
  simp only [verifyWitness, Bool.and_eq_true] at hok
  have hinj_all := listAllFin_spec hok.1
  have hcnt_all := listAllPairsAux_spec hok.2
  let D : Fin m → SimpleGraph (Fin n) :=
    fun i => pathGraph (fun v : Fin n => decodePos (ws i.val) v.val)
  have hD_inj : ∀ i : Fin m, Function.Injective (fun v : Fin n => decodePos (ws i.val) v.val) := by
    intro i u v huv
    rcases lt_trichotomy u.val v.val with hlt | heq | hgt
    · have hne := listAllPairsAux_spec (hinj_all i.val i.isLt) u.val v.val hlt u.isLt v.isLt
      simp [huv] at hne
    · exact Fin.ext heq
    · have hne := listAllPairsAux_spec (hinj_all i.val i.isLt) v.val u.val hgt v.isLt u.isLt
      simp [huv] at hne
  have hedge_lt : ∀ (u v : Fin n), u.val < v.val →
      (G.Adj u v → ∃! i : Fin m, (D i).Adj u v) ∧
      (¬ G.Adj u v → ∀ i : Fin m, ¬ (D i).Adj u v) := by
    intro u v huv
    have hcnt := hcnt_all u.val v.val huv u.isLt v.isLt
    simp only [beq_iff_eq] at hcnt
    constructor
    · intro hg
      have ha : adj u.val v.val = true := (hadj u v huv).mpr hg
      simp only [ha, ↓reduceIte] at hcnt
      obtain ⟨i, hi, huniq⟩ := countHits_eq_one hcnt
      exact ⟨i, (isPathAdj_iff _ _).mp hi, fun j hj => huniq j ((isPathAdj_iff _ _).mpr hj)⟩
    · intro hng i hi
      have ha : adj u.val v.val = false := by
        cases hval : adj u.val v.val
        · rfl
        · exact False.elim (hng ((hadj u v huv).mp hval))
      simp only [ha, Bool.false_eq_true, ↓reduceIte] at hcnt
      have hf := countHits_eq_zero hcnt i.val i.isLt
      have ht := (isPathAdj_iff _ _).mpr hi
      simp [hf] at ht
  have hsub : ∀ i : Fin m, D i ≤ G := by
    intro i u v hduv
    rcases lt_trichotomy u.val v.val with hlt | heq | hgt
    · by_contra hng
      exact (hedge_lt u v hlt).2 hng i hduv
    · have hEq : u = v := Fin.ext heq
      subst hEq
      exact False.elim ((D i).ne_of_adj hduv rfl)
    · by_contra hng
      exact (hedge_lt v u hgt).2 (fun h => hng h.symm) i hduv.symm
  refine ⟨D, fun i => ⟨isLinearForest_pathGraph _ (hD_inj i), hsub i⟩, fun u v => ?_⟩
  constructor
  · intro hg
    rcases lt_trichotomy u.val v.val with hlt | heq | hgt
    · exact (hedge_lt u v hlt).1 hg
    · have hEq : u = v := Fin.ext heq
      subst hEq
      exact False.elim (G.ne_of_adj hg rfl)
    · obtain ⟨i, hi, huniq⟩ := (hedge_lt v u hgt).1 hg.symm
      exact ⟨i, hi.symm, fun j hj => huniq j hj.symm⟩
  · rintro ⟨i, hi, _⟩
    exact hsub i hi

private def wK6 : Fin 3 → ℕ | 0 => 0xa020462 | 1 => 0x4328024 | 2 => 0x24188a0
private def wK8 : Fin 4 → ℕ | 0 => 0x3802611464 | 1 => 0x314e201061 | 2 => 0x1188708065 | 3 => 0x9864288e0
private def wK10 : Fin 5 → ℕ | 0 => 0x1270810611464 | 1 => 0xc849c0328444 | 2 => 0x10938ca0088c4 | 3 => 0xa119d04480c2 | 4 => 0x281988538920

private lemma decomp_complete {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hk : k = 2 ∨ k = 3 ∨ k = 4)
    (hcard : Fintype.card V = 2 * k + 2)
    (hreg : ∀ v, G.degree v = 2 * k + 1) :
    HasLinearForestDecomposition G (k + 1) := by
  classical
  have hcomplete : ∀ u v : V, G.Adj u v ↔ u ≠ v := by
    intro u v
    constructor
    · exact G.ne_of_adj
    · intro huv
      have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
        intro w hw
        exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset u w).mp hw).ne', Finset.mem_univ w⟩
      have hle : (Finset.univ.erase u).card ≤ (G.neighborFinset u).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard,
          SimpleGraph.card_neighborFinset_eq_degree, hreg u]
        omega
      have heq : G.neighborFinset u = Finset.univ.erase u :=
        Finset.eq_of_subset_of_card_le hsub hle
      exact (G.mem_neighborFinset u v).mp (heq ▸ Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)
  let e : V ≃ Fin (2 * k + 2) := Fintype.equivFinOfCardEq hcard
  have hadj_e : ∀ u v : V, G.Adj u v ↔ (⊤ : SimpleGraph (Fin (2 * k + 2))).Adj (e u) (e v) := by
    intro u v
    rw [hcomplete u v, SimpleGraph.top_adj, e.injective.ne_iff]
  apply decomp_of_equiv e hadj_e
  rcases hk with rfl | rfl | rfl
  · exact decomp_of_verifyWitness (⊤ : SimpleGraph (Fin 6)) (fun _ _ => true)
      (fun i => if h : i < 3 then wK6 ⟨i, h⟩ else 0)
      (fun _ _ huv => ⟨fun _ => Fin.ne_of_lt huv, fun _ => rfl⟩)
      (by decide +kernel)
  · exact decomp_of_verifyWitness (⊤ : SimpleGraph (Fin 8)) (fun _ _ => true)
      (fun i => if h : i < 4 then wK8 ⟨i, h⟩ else 0)
      (fun _ _ huv => ⟨fun _ => Fin.ne_of_lt huv, fun _ => rfl⟩)
      (by decide +kernel)
  · exact decomp_of_verifyWitness (⊤ : SimpleGraph (Fin 10)) (fun _ _ => true)
      (fun i => if h : i < 5 then wK10 ⟨i, h⟩ else 0)
      (fun _ _ huv => ⟨fun _ => Fin.ne_of_lt huv, fun _ => rfl⟩)
      (by decide +kernel)

private inductive WTree3 where
  | empty : WTree3
  | node : ℕ → ℕ → ℕ → ℕ → WTree3 → WTree3 → WTree3

private def lookupW3 : WTree3 → ℕ → ℕ × ℕ × ℕ
  | WTree3.empty, _ => (0, 0, 0)
  | WTree3.node k a b c l r, x =>
      if x == k then (a, b, c) else if x < k then lookupW3 l x else lookupW3 r x

private def canon4List : List ℕ := [0, 1, 3, 7, 11, 12, 13, 15, 30, 31, 63]

private def tree85 : WTree3 := (WTree3.node 1048355 0x3802611464 0x30ce011481 0x38c22410c0 (WTree3.node 1048005 0x380c209464 0x198e0110a1 0x29c2612080 (WTree3.node 1047868 0x29cc400462 0x3880430c25 0x38c24120c0 (WTree3.node 1047786 0x3840611464 0x19ca0110c1 0x1182741460 (WTree3.node 1047772 0x3840610ca4 0x19ca0110c1 0x1182741460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 1047977 0x380c208ca4 0x198e0110a1 0x29c2612080 (WTree3.node 1047910 0x29cc400c22 0x3880430465 0x38c24120c0 WTree3.empty WTree3.empty) WTree3.empty)) (WTree3.node 1048217 0x3802629043 0x30ce011481 0x38c22410c0 (WTree3.node 1048150 0x9c4030ca4 0x3840329844 0x38c22410c0 (WTree3.node 1048122 0x29cc020462 0x3880620c25 0x38c22220c0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 1048341 0x3802610ca4 0x30ce011481 0x38c22410c0 (WTree3.node 1048259 0x3802628883 0x30ce011481 0x38c22410c0 WTree3.empty WTree3.empty) WTree3.empty))) (WTree3.node 2090555 0x3840611464 0x31ca010c81 0x38c2241880 (WTree3.node 2090219 0x394c020462 0x19c0620825 0x3142740880 (WTree3.node 2090205 0x394c020c22 0x19c0620825 0x3142740880 (WTree3.node 2090110 0x394c020462 0x31c0221423 0x3942640880 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 2090343 0x394c020462 0x31c0328444 0x3942612080 (WTree3.node 2090301 0x394c020c22 0x31c0328824 0x3942612080 WTree3.empty WTree3.empty) WTree3.empty)) (WTree3.node 2093359 0x398a020462 0x9c04118a3 0x29c2641040 (WTree3.node 2093263 0x398a009043 0x9c04118a3 0x29c2641040 (WTree3.node 2090583 0x380a609043 0x298e201061 0x11c28190c0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 2093599 0x390a600c22 0x9c0430865 0x31c2829040 WTree3.empty WTree3.empty))))

set_option maxRecDepth 200000 in
private def tree105 : WTree3 := (WTree3.node 34127077268 0x12200468214e6 0x8929c011a0c2 0x4638c2b520a0 (WTree3.node 17107913785 0x120384c810ca4 0x284880539066 0x14231c235a4a0 (WTree3.node 15027558421 0x12009d0231464 0xa14980411d03 0x14610c275a4a0 (WTree3.node 12813001798 0x4902061390c5 0x1211100640ca7 0xca10c2b49ca0 (WTree3.node 8518292995 0x1201a02221ca6 0x2549802220e3 0x14610c275a4a0 (WTree3.node 8518016289 0x1201a044094e6 0xc4480a309d02 0x1443142b49c60 (WTree3.node 8517770434 0x127020c111464 0xa908c0641047 0x4652c271a4a0 (WTree3.node 4290473089 0x69014820a0c7 0x1212880640c87 0xca10c2b49ca0 (WTree3.node 4290472980 0xc9020e508883 0x12128c0640887 0xca10c2b49ca0 (WTree3.node 2147464193 0x12138c0811885 0xc9010a309d02 0xca10c2b3a4a0 (WTree3.node 1073740800 0xe90950030883 0x1232840830887 0xa912c2a41880 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 4290472994 0xc9020e509043 0x12128c0640887 0xca10c2b49ca0 WTree3.empty WTree3.empty)) (WTree3.node 4294681603 0x12120803414e6 0x89018a30a0e2 0xca10c2b49ca0 (WTree3.node 4294666243 0xe90150609043 0x1222840640c87 0xca10c2b49ca0 (WTree3.node 4294650897 0xe90150608883 0x1222840640c87 0xca10c2b49ca0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 8517770392 0x127020c110ca4 0xa908c0641047 0x4652c271a4a0 WTree3.empty WTree3.empty))) (WTree3.node 8518016056 0x490206139885 0x12132004114e3 0x14610c275a4a0 (WTree3.node 8517770625 0x12022023114e6 0x254980221d03 0x14610c275a4a0 (WTree3.node 8517770530 0x127020c128883 0xa908c0641047 0x4652c271a4a0 (WTree3.node 8517770516 0x127020c129043 0xa908c0641047 0x4652c271a4a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 8517770770 0x1230204121ca6 0x2932002214e3 0x14610c275a4a0 WTree3.empty WTree3.empty)) (WTree3.node 8518016098 0x1270190128883 0xa91100640467 0x14610c275a4a0 (WTree3.node 8518016084 0x1270190129043 0xa91100640467 0x14610c275a4a0 WTree3.empty WTree3.empty) (WTree3.node 8518016193 0x1201a082094e6 0xc4480a309d02 0x1443142b49c60 WTree3.empty WTree3.empty)))) (WTree3.node 8518261858 0x6148804414e6 0x1202190309ca2 0x14610c275a4a0 (WTree3.node 8518031497 0x1201a08209ca6 0xc4480a309d02 0x1443142b49c60 (WTree3.node 8518031402 0x1270190128883 0xa91100640c27 0x14610c275a4a0 (WTree3.node 8518031388 0x1270190129043 0xa91100640c27 0x14610c275a4a0 (WTree3.node 8518016529 0x690104141ca6 0x124300a30a0e2 0x1443142b49c60 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 8518031430 0x4902061390c5 0x1213200411ca3 0x14610c275a4a0 WTree3.empty WTree3.empty)) (WTree3.node 8518261816 0xe92a00620c22 0x1270090430c25 0x14610c275a4a0 (WTree3.node 8518031875 0x6901041414e6 0x124300a30a0e2 0x1443142b49c60 (WTree3.node 8518031621 0x1201a04409ca6 0xc4480a309d02 0x1443142b49c60 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 8518261844 0x614880441ca6 0x1202190309ca2 0x14610c275a4a0 WTree3.empty WTree3.empty))) (WTree3.node 8518292522 0x6148804414e6 0x12021903094e2 0x14610c275a4a0 (WTree3.node 8518262289 0x1201a022214e6 0x254980221d03 0x14610c275a4a0 (WTree3.node 8518262049 0x1201a024114e6 0x254980221d03 0x14610c275a4a0 (WTree3.node 8518261953 0x6902082094e6 0x1212a00411cc3 0x14610c275a4a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 8518292508 0x614880441ca6 0x12021903094e2 0x14610c275a4a0 WTree3.empty WTree3.empty)) (WTree3.node 8518292617 0x690208209ca6 0x1212a004118e3 0x14610c275a4a0 (WTree3.node 8518292550 0xe92a00620462 0x1270090430465 0x14610c275a4a0 WTree3.empty WTree3.empty) (WTree3.node 8518292741 0x1201a02411ca6 0x2549802220e3 0x14610c275a4a0 WTree3.empty WTree3.empty))))) (WTree3.node 8585415701 0x12018448214e6 0x254880831067 0x14231c235a4a0 (WTree3.node 8584878211 0x1201202321ca6 0xc24840519d04 0x4652c271a4a0 (WTree3.node 8518323461 0x1201a02411ca6 0xe34810620825 0x146214275a460 (WTree3.node 8518323270 0x293804830ca4 0x1220102640ca7 0x1462142b3a460 (WTree3.node 8518323242 0x293810230ca4 0x12401901194e2 0x146214275a460 (WTree3.node 8518323228 0x293810231464 0x12401901194e2 0x146214275a460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 8518323337 0x120304a838883 0x254880831067 0x14231c235a4a0 WTree3.empty WTree3.empty)) (WTree3.node 8584862865 0x12012023214e6 0xc24840519d04 0x4652c271a4a0 (WTree3.node 8584862770 0x126020e128883 0x2932002214e3 0x14610c275a4a0 (WTree3.node 8518323715 0x1201a02221ca6 0xe34810620825 0x146214275a460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 8584878102 0x12201d0119885 0x2938105188c4 0x1443142b49c60 WTree3.empty WTree3.empty))) (WTree3.node 8585369635 0xc9020e509043 0x1212a00411cc3 0x14610c275a4a0 (WTree3.node 8585354289 0x1203882831464 0x234880621d05 0x14610c275a4a0 (WTree3.node 8585123875 0x12012023390c5 0xc24840519d04 0x4652c271a4a0 (WTree3.node 8585123861 0x1201202339885 0xc24840519d04 0x4652c271a4a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 8585369621 0xc9020e508883 0x1212a00411cc3 0x14610c275a4a0 WTree3.empty WTree3.empty)) (WTree3.node 8585384995 0xc9020e509043 0x1212a004118e3 0x14610c275a4a0 (WTree3.node 8585384981 0xc9020e508883 0x1212a004118e3 0x14610c275a4a0 WTree3.empty WTree3.empty) (WTree3.node 8585400327 0x1203882830ca4 0x2348806220e5 0x14610c275a4a0 WTree3.empty WTree3.empty)))) (WTree3.node 12808547858 0x12101043414e6 0x2932002214e3 0xca10c2b49ca0 (WTree3.node 12808547480 0x12100903214e6 0xa908c0641047 0xc252c233a4a0 (WTree3.node 8585446407 0x4920023414e6 0x1270a004118a3 0x142398235a4a0 (WTree3.node 8585431047 0x12011d0119885 0x2748104118a3 0x1462142b3a460 (WTree3.node 8585415715 0x1201844821ca6 0x254880831067 0x14231c235a4a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 8589056019 0x12029d0609043 0x614880431d05 0x14610c275a4a0 WTree3.empty WTree3.empty)) (WTree3.node 12808547618 0x12100903390c5 0xa908c0641047 0xc252c233a4a0 (WTree3.node 12808547604 0x1210090339885 0xa908c0641047 0xc252c233a4a0 (WTree3.node 12808547522 0x1210090321ca6 0xa908c0641047 0xc252c233a4a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 12808547713 0x125010c838462 0x2941404118e3 0xca10c2b49ca0 WTree3.empty WTree3.empty))) (WTree3.node 12808808709 0x12009048194e6 0xc4480a119d02 0x8a4242b29c60 (WTree3.node 12808808518 0x12101c4830ca4 0x293200411ca3 0xca10c2b49ca0 (WTree3.node 12808808490 0x2849c0230ca4 0x1201942641047 0xca10c2b49ca0 (WTree3.node 12808808476 0x2849c0231464 0x1201942641047 0xca10c2b49ca0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 12808808585 0x1200984839464 0xc4480a119d02 0x8a4242b29c60 WTree3.empty WTree3.empty)) (WTree3.node 12813001756 0x2849c0231464 0x12028c2641047 0xca10c2b49ca0 (WTree3.node 12808808963 0x1210190711464 0x8938103094c2 0x8a4242b29c60 WTree3.empty WTree3.empty) (WTree3.node 12813001770 0x2849c0230ca4 0x12028c2641047 0xca10c2b49ca0 WTree3.empty WTree3.empty)))))) (WTree3.node 14956273169 0x1210190710ca4 0x890940830c47 0x14231c2b49460 (WTree3.node 13953850402 0x12009d0230ca4 0xa149c0411903 0x14612c2748ca0 (WTree3.node 12879848470 0xc94040728883 0x12701904104a3 0xca10c2b49ca0 (WTree3.node 12871462050 0x1231002821ca6 0xa149c0221903 0x4831c2b51460 (WTree3.node 12813002243 0x12301041414e6 0x294140221cc3 0xca10c2b49ca0 (WTree3.node 12813001989 0x12101048194e6 0x292a004118e3 0xca10c2b49ca0 (WTree3.node 12813001865 0x1210184839464 0x292a004118e3 0xca10c2b49ca0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 12871462036 0x12310028214e6 0xa149c0221903 0x4831c2b51460 WTree3.empty WTree3.empty)) (WTree3.node 12875900949 0x12008c48214e6 0xc4480a119d02 0x8a4242b29c60 (WTree3.node 12875655299 0x12008c48390c5 0xc4480a119d02 0x8a4242b29c60 (WTree3.node 12875655190 0x12201c2819885 0x494002620ce5 0x8a4242b29c60 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 12875900963 0x12008c4821ca6 0xc4480a119d02 0x8a4242b29c60 WTree3.empty WTree3.empty))) (WTree3.node 12880339989 0x12018448214e6 0x654808830827 0x8a4a02b29c60 (WTree3.node 12880094243 0x12100c4821ca6 0x292a004118e3 0xca10c2b49ca0 (WTree3.node 12880094229 0x12100c48214e6 0x292a004118e3 0xca10c2b49ca0 (WTree3.node 12879848579 0x12100c48390c5 0x292a004118e3 0xca10c2b49ca0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 12880109575 0xc94040728883 0x1270190328444 0xca10c2b49ca0 WTree3.empty WTree3.empty)) (WTree3.node 12884026387 0x12020823414e6 0x2849c02214c3 0xca10c2b49ca0 (WTree3.node 12880340003 0x1201844821ca6 0x654808830827 0x8a4a02b29c60 WTree3.empty WTree3.empty) (WTree3.node 13953850388 0x12009d0231464 0xa149c0411903 0x14612c2748ca0 WTree3.empty WTree3.empty)))) (WTree3.node 14956027156 0x1200a047190c5 0xa149c0411903 0x4652c271a4a0 (WTree3.node 13958274065 0x1203890131464 0xa14980411d03 0x145308275a480 (WTree3.node 13958028305 0x1203950608883 0xc14940221d03 0x1453082b49c80 (WTree3.node 13957782546 0x12201c2819885 0x292080831467 0x145308275a480 (WTree3.node 13953850497 0x12038d0111885 0xa14980411d03 0x145308275a480 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 13958043651 0x1203950609043 0xc14940221d03 0x1453082b49c80 WTree3.empty WTree3.empty)) (WTree3.node 14956027032 0x1200a04731464 0xa149c0411903 0x4652c271a4a0 (WTree3.node 13958335491 0x12011c2819885 0x254880831067 0x146288275a480 (WTree3.node 13958304771 0x1203890130ca4 0xa149804120e3 0x145308275a480 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 14956027074 0x1200a04730ca4 0xa149c0411903 0x4652c271a4a0 WTree3.empty WTree3.empty))) (WTree3.node 14956272724 0x1220202339885 0xa91008640c27 0x144298275a460 (WTree3.node 14956027410 0x1230202221ca6 0xe91010620c25 0x144298275a460 (WTree3.node 14956027265 0x1200950638883 0xa14980411d03 0x14610c275a4a0 (WTree3.node 14956027170 0x1200a04719885 0xa149c0411903 0x4652c271a4a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 14956272696 0x12101c4831464 0x292080641467 0x14610c275a4a0 WTree3.empty WTree3.empty)) (WTree3.node 14956272833 0x1210110219ca6 0x890940640c47 0x14231c2b49460 (WTree3.node 14956272738 0x12202023390c5 0xa91008640c27 0x144298275a460 WTree3.empty WTree3.empty) (WTree3.node 14956272929 0x1210190238ca4 0x890940640c47 0x14231c2b49460 WTree3.empty WTree3.empty))))) (WTree3.node 14960512028 0x2940807190c5 0x12500c2831047 0x14231c235a4a0 (WTree3.node 14960450753 0x1200910219ca6 0xa14980411d03 0x14610c275a4a0 (WTree3.node 14956288261 0x1210190239464 0x890940640c47 0x14231c2b49460 (WTree3.node 14956288070 0x12101c4830ca4 0x292080640ca7 0x14610c275a4a0 (WTree3.node 14956288042 0x12202023390c5 0xa91008640467 0x144298275a460 (WTree3.node 14956288028 0x1220202339885 0xa91008640467 0x144298275a460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 14956288137 0x12101102194e6 0x890940640c47 0x14231c2b49460 WTree3.empty WTree3.empty)) (WTree3.node 14960450644 0xe90190129043 0x1252080830467 0x14610c275a4a0 (WTree3.node 14960450616 0xc94140720c22 0x1270090430c25 0x14610c275a4a0 (WTree3.node 14956288515 0x1210190711464 0x890940830c47 0x14231c2b49460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 14960450658 0xe90190128883 0x1252080830467 0x14610c275a4a0 WTree3.empty WTree3.empty))) (WTree3.node 14960481350 0xc94140720462 0x1270090430465 0x14610c275a4a0 (WTree3.node 14960481308 0xe90190129043 0x1252080830c27 0x14610c275a4a0 (WTree3.node 14960451089 0x12302041214e6 0x2941402218e3 0x14610c275a4a0 (WTree3.node 14960450849 0x1200990238ca4 0xa14980411d03 0x14610c275a4a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 14960481322 0xe90190128883 0x1252080830c27 0x14610c275a4a0 WTree3.empty WTree3.empty)) (WTree3.node 14960481541 0x1200990239464 0xa149804120e3 0x14610c275a4a0 (WTree3.node 14960481417 0x12009102194e6 0xa149804120e3 0x14610c275a4a0 WTree3.empty WTree3.empty) (WTree3.node 14960481795 0x1230204121ca6 0x294140221cc3 0x14610c275a4a0 WTree3.empty WTree3.empty)))) (WTree3.node 15023134742 0x12201c2819885 0x494002620ce5 0x1444242559c60 (WTree3.node 14960512515 0x6901041414e6 0x1220940830c87 0x14231c235a4a0 (WTree3.node 14960512137 0x1200984839464 0x254880831067 0x14231c235a4a0 (WTree3.node 14960512070 0x12012061390c5 0x284980411ca3 0x14231c2b1a4a0 (WTree3.node 14960512042 0x294080719885 0x12500c2831047 0x14231c235a4a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 14960512261 0x12009048194e6 0x254880831067 0x14231c235a4a0 WTree3.empty WTree3.empty)) (WTree3.node 15023119410 0x2848803390c5 0x1202082831467 0x14610c275a4a0 (WTree3.node 15018941602 0x1231002821ca6 0xa149c0221903 0x4820c2b514e0 (WTree3.node 15018941588 0x12310028214e6 0xa149c0221903 0x4820c2b514e0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 15023119505 0x12101d02190c5 0x890940640c47 0x14231c2b49460 WTree3.empty WTree3.empty))) (WTree3.node 15027297425 0x12009d02190c5 0xa14980411d03 0x14610c275a4a0 (WTree3.node 15023380515 0x12101d0230ca4 0x890940640c47 0x14231c2b49460 (WTree3.node 15023380501 0x12101d0231464 0x890940640c47 0x14231c2b49460 (WTree3.node 15023134851 0x12101d0219885 0x890940640c47 0x14231c2b49460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 15027297330 0x126020e128883 0x2941802214e3 0x14610c275a4a0 WTree3.empty WTree3.empty)) (WTree3.node 15027328131 0x12009d0219885 0xa149804120e3 0x14610c275a4a0 (WTree3.node 15027328022 0x4901061414e6 0x1211200620ce5 0x14610c275a4a0 WTree3.empty WTree3.empty) (WTree3.node 15027543089 0x490106141ca6 0x1211200539066 0x14610c275a4a0 WTree3.empty WTree3.empty))))))) (WTree3.node 17099312284 0x12308048214e6 0xa90088830467 0xe52182b52060 (WTree3.node 17031928005 0x1210204638ca4 0x492802830c87 0x1443142b49c60 (WTree3.node 16964820673 0x1210110219ca6 0x292010728866 0x1443142b49c60 (WTree3.node 15027880967 0x12011d0119885 0x2748104118a3 0x1462902b3a460 (WTree3.node 15027604501 0x2940807190c5 0x1250082831067 0x14231c235a4a0 (WTree3.node 15027573795 0x12009d0230ca4 0xa149804120e3 0x14610c275a4a0 (WTree3.node 15027573781 0x12009d0231464 0xa149804120e3 0x14610c275a4a0 (WTree3.node 15027558435 0x12009d0230ca4 0xa14980411d03 0x14610c275a4a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 15027589127 0x4901061414e6 0x1211200538c86 0x14610c275a4a0 WTree3.empty WTree3.empty)) (WTree3.node 15027819541 0x120320e129043 0x654808830827 0x1442982b49c60 (WTree3.node 15027619847 0x120394c809043 0x284880519cc4 0x14231c235a4a0 (WTree3.node 15027604515 0x294080719885 0x1250082831067 0x14231c235a4a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 15027819555 0x120320e128883 0x654808830827 0x1442982b49c60 WTree3.empty WTree3.empty))) (WTree3.node 16964820324 0x121020c239464 0xe91010430c25 0x1443142b3a460 (WTree3.node 15031536659 0x89008612a0c7 0x1220a003298e4 0x14231c2b1a4a0 (WTree3.node 15031505939 0x2920803414e6 0x12100c4831487 0x14610c275a4a0 (WTree3.node 15031490579 0x1270090130ca4 0x4940403298e4 0x14610c275a4a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 16964820200 0x1210204639464 0xa91008830c27 0x1443142b3a460 WTree3.empty WTree3.empty)) (WTree3.node 16964820564 0x1210204339885 0xa91008830c27 0x1443142b3a460 (WTree3.node 16964820536 0x1210206239885 0xe91010430c25 0x1443142b3a460 WTree3.empty WTree3.empty) (WTree3.node 16964820578 0x12102043390c5 0xa91008830c27 0x1443142b3a460 WTree3.empty WTree3.empty)))) (WTree3.node 17031666900 0x126020e508883 0x6932080114e1 0x1242982a5a060 (WTree3.node 16964835882 0x12102043390c5 0xa91008830467 0x1443142b3a460 (WTree3.node 16964835628 0x1210190239464 0x2930104114e3 0x1443142b3a460 (WTree3.node 16964835532 0x1210204638ca4 0xa91008830467 0x1443142b3a460 (WTree3.node 16964820769 0x1210190238ca4 0x292010728866 0x1443142b49c60 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 16964835868 0x1210204339885 0xa91008830467 0x1443142b3a460 WTree3.empty WTree3.empty)) (WTree3.node 16964836101 0x1210190239464 0x292010728866 0x1443142b49c60 (WTree3.node 16964835977 0x12101102194e6 0x292010728866 0x1443142b49c60 (WTree3.node 16964835910 0x12102062390c5 0xe91010430465 0x1443142b3a460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 17031666872 0x121020e2190c5 0xe91010430c25 0x1443142b3a460 WTree3.empty WTree3.empty))) (WTree3.node 17031667345 0x12102043214e6 0x492802830c87 0x1443142b49c60 (WTree3.node 17031667105 0x12102044194e6 0x492802830c87 0x1443142b49c60 (WTree3.node 17031666996 0x121020e231464 0xe91010430c25 0x1443142b3a460 (WTree3.node 17031666914 0x126020e509043 0x6932080114e1 0x1242982a5a060 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 17031667250 0x2940043390c5 0x1212080831467 0x146188275a4a0 WTree3.empty WTree3.empty)) (WTree3.node 17031927910 0x12101d0230ca4 0x293010411ca3 0x1443142b3a460 (WTree3.node 17031927868 0x12101d0231464 0x2930104114e3 0x1443142b3a460 WTree3.empty WTree3.empty) (WTree3.node 17031927977 0x1210204639464 0x492802830c87 0x1443142b49c60 WTree3.empty WTree3.empty))))) (WTree3.node 17099005153 0xe90190208ca4 0x1241940830447 0x14610c275a4a0 (WTree3.node 17035860499 0x694004121ca6 0x126020e518824 0x1443142b3a460 (WTree3.node 17035860054 0x126020a709043 0x494002620ce5 0x1443142b49c60 (WTree3.node 17031928355 0x12102043390c5 0x492802830c87 0x1443142b49c60 (WTree3.node 17031928341 0x1210204339885 0x492802830c87 0x1443142b49c60 (WTree3.node 17031928101 0x125020c438462 0x4940025198e4 0x1443142b3a460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 17035860026 0x1273010128883 0xe91200620c25 0x146188275a4a0 WTree3.empty WTree3.empty)) (WTree3.node 17035860245 0x12102047190c5 0x492802830c87 0x1443142b49c60 (WTree3.node 17035860163 0x1210204730ca4 0x492802830c87 0x1443142b49c60 (WTree3.node 17035860121 0x1210204731464 0x492802830c87 0x1443142b49c60 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 17035860259 0x1210204719885 0x492802830c87 0x1443142b49c60 WTree3.empty WTree3.empty))) (WTree3.node 17098759585 0x12102044194e6 0x292a00221cc3 0x14610c275a4a0 (WTree3.node 17098759394 0x1270a00611464 0x6941880114e1 0xc25a82741460 (WTree3.node 17098759380 0x1270a00610ca4 0x6941880114e1 0xc25a82741460 (WTree3.node 17098759352 0x1270202629043 0x2941804114e3 0xc252c2749460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 17098759476 0x1270202610ca4 0x2941804114e3 0xc252c2749460 WTree3.empty WTree3.empty)) (WTree3.node 17098759825 0x12102043214e6 0x292a00221cc3 0x14610c275a4a0 (WTree3.node 17098759730 0x127020c509043 0x2941802214e3 0x14610c275a4a0 WTree3.empty WTree3.empty) (WTree3.node 17099005044 0x2849c0231464 0x12032023288e4 0x14610c275a4a0 WTree3.empty WTree3.empty)))) (WTree3.node 17099035750 0x2849c0230ca4 0x1201a026208e5 0x14610c275a4a0 (WTree3.node 17099020485 0x1210204638ca4 0x292a00221cc3 0x14610c275a4a0 (WTree3.node 17099020390 0x12202023390c5 0x6940046204e5 0x1443142b3a460 (WTree3.node 17099020348 0x2849c0231464 0x1201a02621c45 0x14610c275a4a0 (WTree3.node 17099005489 0x126014e808883 0x2940805198e4 0x14610c275a4a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 17099020457 0x1210204639464 0x292a00221cc3 0x14610c275a4a0 WTree3.empty WTree3.empty)) (WTree3.node 17099020835 0x12102043390c5 0x292a00221cc3 0x14610c275a4a0 (WTree3.node 17099020821 0x1210204339885 0x292a00221cc3 0x14610c275a4a0 (WTree3.node 17099020581 0x1210190239464 0x2938104114c3 0x1443142b3a460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 17099035708 0x1220202339885 0x694004621c25 0x1443142b3a460 WTree3.empty WTree3.empty))) (WTree3.node 17099036195 0x12102043390c5 0x292a002218e3 0x14610c275a4a0 (WTree3.node 17099035941 0xa9020c438462 0x12112005198e4 0x14610c275a4a0 (WTree3.node 17099035845 0x1210204638ca4 0x292a002218e3 0x14610c275a4a0 (WTree3.node 17099035817 0x1210204639464 0x292a002218e3 0x14610c275a4a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 17099036181 0x1210204339885 0x292a002218e3 0x14610c275a4a0 WTree3.empty WTree3.empty)) (WTree3.node 17099051149 0xe90190209464 0x1241940830827 0x14610c275a4a0 (WTree3.node 17099051054 0x2849c0230ca4 0x1203202329c44 0x14610c275a4a0 WTree3.empty WTree3.empty) (WTree3.node 17099051527 0x126014e809043 0x294080519cc4 0x14610c275a4a0 WTree3.empty WTree3.empty)))))) (WTree3.node 17103505547 0xc9400e520462 0x1240206728446 0x146214275a460 (WTree3.node 17102967961 0x1210204731464 0x292a002218e3 0x14610c275a4a0 (WTree3.node 17102952506 0xe90190509043 0x1231100831427 0x14610c275a4a0 (WTree3.node 17099312662 0x6901022414e6 0x1273010221423 0x146214275a460 (WTree3.node 17099312422 0x29400e230ca4 0x1270090430465 0x146214275a460 (WTree3.node 17099312326 0x29400e219885 0x1270090430465 0x146214275a460 (WTree3.node 17099312298 0x1230804821ca6 0xa90088830467 0xe52182b52060 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 17099312517 0x1200a04419ca6 0x2549802220e3 0x14231c235a4a0 WTree3.empty WTree3.empty)) (WTree3.node 17102937297 0x2849c02190c5 0x1202202728866 0x14610c275a4a0 (WTree3.node 17102937202 0x1270190509043 0xa941804104e3 0x14610c275a4a0 (WTree3.node 17099312771 0x1200a04321ca6 0x2549802220e3 0x14231c235a4a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 17102937393 0x12100d0239885 0x2938104114c3 0x1443142b3a460 WTree3.empty WTree3.empty))) (WTree3.node 17102952739 0x1210204719885 0x292a00221cc3 0x14610c275a4a0 (WTree3.node 17102952643 0x1210204730ca4 0x292a00221cc3 0x14610c275a4a0 (WTree3.node 17102952601 0x1210204731464 0x292a00221cc3 0x14610c275a4a0 (WTree3.node 17102952534 0x12601ca809043 0x294080620ce5 0x14610c275a4a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 17102952725 0x12102047190c5 0x292a00221cc3 0x14610c275a4a0 WTree3.empty WTree3.empty)) (WTree3.node 17102967866 0x1270190509043 0x694080431c25 0x14610c275a4a0 (WTree3.node 17102952979 0x1200990711464 0x614880431d05 0x14610c275a4a0 WTree3.empty WTree3.empty) (WTree3.node 17102967894 0x12601ca809043 0x294080431c65 0x14610c275a4a0 WTree3.empty WTree3.empty)))) (WTree3.node 17103228999 0x12100d0221ca6 0x2938104118a3 0x1443142b3a460 (WTree3.node 17103198265 0x12100d02214e6 0x2938104114c3 0x1443142b3a460 (WTree3.node 17102968099 0x1210204719885 0x292a002218e3 0x14610c275a4a0 (WTree3.node 17102968085 0x12102047190c5 0x292a002218e3 0x14610c275a4a0 (WTree3.node 17102968003 0x1210204730ca4 0x292a002218e3 0x14610c275a4a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 17102968339 0x12020462414e6 0x284880729066 0xc252c2749460 WTree3.empty WTree3.empty)) (WTree3.node 17103228957 0x2849c0231464 0x1202202728c46 0x14610c275a4a0 (WTree3.node 17103198307 0x2849c0230ca4 0x1202202728866 0x14610c275a4a0 (WTree3.node 17103198293 0x2849c0231464 0x1202202728866 0x14610c275a4a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 17103228971 0x2849c0230ca4 0x1202202728c46 0x14610c275a4a0 WTree3.empty WTree3.empty))) (WTree3.node 17103490325 0x1200a047190c5 0x2549802220e3 0x14231c235a4a0 (WTree3.node 17103490201 0x1200a04731464 0x2549802220e3 0x14231c235a4a0 (WTree3.node 17103490134 0x12601c2828883 0x294080431c65 0x14231c235a4a0 (WTree3.node 17103490106 0x1220202719885 0x694004431c25 0x146214275a460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 17103490243 0x1200a04730ca4 0x2549802220e3 0x14231c235a4a0 WTree3.empty WTree3.empty)) (WTree3.node 17103490579 0x1202a0c709043 0xc8480e518824 0x146214275a460 (WTree3.node 17103490339 0x1200a04719885 0x2549802220e3 0x14231c235a4a0 WTree3.empty WTree3.empty) (WTree3.node 17103505438 0x12201c2819885 0x294004431c65 0x146214275a460 WTree3.empty WTree3.empty))))) (WTree3.node 17107146005 0x127020c129043 0x692808830827 0x1442982b49c60 (WTree3.node 17106884761 0x127020c110ca4 0x2941402218e3 0x14610c275a4a0 (WTree3.node 17106869362 0x1270190128883 0xa941804104e3 0x14610c275a4a0 (WTree3.node 17103751211 0xc9400e509043 0x1240206728446 0x146214275a460 (WTree3.node 17103751197 0xc9400e508883 0x1240206728446 0x146214275a460 (WTree3.node 17103505671 0x12009c4819885 0x2348046220e5 0x146214275a460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 17103751239 0x12009c4830ca4 0x2348046220e5 0x146214275a460 WTree3.empty WTree3.empty)) (WTree3.node 17106884666 0xe90190128883 0x1231100831427 0x14610c275a4a0 (WTree3.node 17106869553 0x4902061214e6 0x1211200539066 0x14610c275a4a0 (WTree3.node 17106869457 0xe90190110ca4 0x1241940830447 0x14610c275a4a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 17106884694 0x4902061390c5 0x1211200431c65 0x14610c275a4a0 WTree3.empty WTree3.empty))) (WTree3.node 17107145786 0x6148804414e6 0x12009902214e3 0x14610c275a4a0 (WTree3.node 17106884899 0x127020c128883 0x2941402218e3 0x14610c275a4a0 (WTree3.node 17106884885 0x127020c129043 0x2941402218e3 0x14610c275a4a0 (WTree3.node 17106884803 0x127020c111464 0x2941402218e3 0x14610c275a4a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 17106885139 0x12301041414e6 0x291804831487 0x1442982b3a460 WTree3.empty WTree3.empty)) (WTree3.node 17107145881 0x127020c110ca4 0x692808830827 0x1442982b49c60 (WTree3.node 17107145814 0x293804830ca4 0x12200c253a086 0x1442982b49c60 WTree3.empty WTree3.empty) (WTree3.node 17107145923 0x127020c111464 0x692808830827 0x1442982b49c60 WTree3.empty WTree3.empty)))) (WTree3.node 17107668054 0x274804830ca4 0x12010c253a086 0x1452182b49c60 (WTree3.node 17107391587 0x1270190128883 0x8940c0538446 0x14610c275a4a0 (WTree3.node 17107391545 0x490206139885 0x12112005198e4 0x14610c275a4a0 (WTree3.node 17107146259 0x1201a02221ca6 0x2849c02214c3 0x14610c275a4a0 (WTree3.node 17107146019 0x127020c128883 0x692808830827 0x1442982b49c60 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 17107391573 0x1270190129043 0x8940c0538446 0x14610c275a4a0 WTree3.empty WTree3.empty)) (WTree3.node 17107406919 0x4902061390c5 0x1211200519cc4 0x14610c275a4a0 (WTree3.node 17107406891 0x1270190128883 0x8940c0538826 0x14610c275a4a0 (WTree3.node 17107406877 0x1270190129043 0x8940c0538826 0x14610c275a4a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 17107668026 0x2918044414e6 0x1210104831467 0x146214275a460 WTree3.empty WTree3.empty))) (WTree3.node 17107668499 0x1230204121ca6 0xc9400e518824 0x146214275a460 (WTree3.node 17107668245 0x1203a02610ca4 0xc20a40519d04 0x4a3242b1a0a0 (WTree3.node 17107668163 0x1203a02628883 0xc20a40519d04 0x4a3242b1a0a0 (WTree3.node 17107668121 0x1203a02629043 0xc20a40519d04 0x4a3242b1a0a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 17107668259 0x1203a02611464 0xc20a40519d04 0x4a3242b1a0a0 WTree3.empty WTree3.empty)) (WTree3.node 17107698827 0x1201202321ca6 0xa1480c4120e3 0x146290275a460 (WTree3.node 17107698718 0x125380c820462 0xe9020c4104a3 0x146290275a460 WTree3.empty WTree3.empty) (WTree3.node 17107698951 0x120384c828883 0x2348046220e5 0x146290275a460 WTree3.empty WTree3.empty)))))))) (WTree3.node 33192007974 0x1210204719885 0x293200411ca3 0x6712c24520c0 (WTree3.node 33128832404 0x12040447190c5 0x6549c8011901 0x1442ac2941860 (WTree3.node 33061985986 0x127020c111464 0x8929c011a0c2 0x463ac23520a0 (WTree3.node 17165882531 0x120320e128883 0x6549880120e1 0x1242982a5a060 (WTree3.node 17108190237 0x293810231464 0x12401501198e2 0x146290275a460 (WTree3.node 17107929159 0x120384c811464 0x284880538c86 0x14231c235a4a0 (WTree3.node 17107929117 0x1201202339885 0x884806538446 0x146214275a460 (WTree3.node 17107913827 0x12012023390c5 0x884806538826 0x146214275a460 (WTree3.node 17107913813 0x1201202339885 0x884806538826 0x146214275a460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 17107929131 0x12012023390c5 0x884806538446 0x146214275a460 WTree3.empty WTree3.empty)) (WTree3.node 17107944519 0x120384c811464 0x2348046220e5 0x146290275a460 (WTree3.node 17107944491 0x12012023390c5 0xa1480c4120e3 0x146290275a460 (WTree3.node 17107944477 0x1201202339885 0xa1480c4120e3 0x146290275a460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 17107959823 0x125380c820462 0x294080519cc4 0xa95a82831040 WTree3.empty WTree3.empty))) (WTree3.node 17165867157 0x120320e129043 0x654988011d01 0x1242982a5a060 (WTree3.node 17165851825 0x12101d02190c5 0x2938104114c3 0x1443142b3a460 (WTree3.node 17108190279 0x1213804830ca4 0x4900c26410a7 0x146290275a460 (WTree3.node 17108190251 0x293810230ca4 0x12401501198e2 0x146290275a460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 17165867062 0xc9020e509043 0x1211200431c65 0x14610c275a4a0 WTree3.empty WTree3.empty)) (WTree3.node 17165882422 0xc9020e509043 0x1211200620ce5 0x14610c275a4a0 (WTree3.node 17165867171 0x120320e128883 0x654988011d01 0x1242982a5a060 WTree3.empty WTree3.empty) (WTree3.node 17165882517 0x120320e129043 0x6549880120e1 0x1242982a5a060 WTree3.empty WTree3.empty)))) (WTree3.node 17173977139 0x12009d0230ca4 0x614880431d05 0x14610c275a4a0 (WTree3.node 17166404771 0x1231002821ca6 0xa149802220e3 0x4831c2b50ca0 (WTree3.node 17166404662 0x6900824414e6 0x1273010221423 0x146214275a460 (WTree3.node 17166143527 0x12101d0230ca4 0x2938104118a3 0x1443142b3a460 (WTree3.node 17166112821 0x12101d0231464 0x2938104114c3 0x1443142b3a460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 17166404757 0x12310028214e6 0xa149802220e3 0x4831c2b50ca0 WTree3.empty WTree3.empty)) (WTree3.node 17170075671 0x12020861414e6 0x6148046410a7 0xe4298285a860 (WTree3.node 17170044979 0x12009d0611464 0x614880431d05 0x14610c275a4a0 (WTree3.node 17166420103 0x12008c48390c5 0x2348046220e5 0x146214275a460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 17170597911 0x12501d0620462 0xa93990201061 0x1452182b4a060 WTree3.empty WTree3.empty))) (WTree3.node 17174791191 0x1223802819885 0xa93a0c201061 0xaa5902931c60 (WTree3.node 17174760499 0x120320e509043 0xc8480e518824 0x146214275a460 (WTree3.node 17174253591 0x12011d0119885 0xa74990201061 0x1442982b4a060 (WTree3.node 17174238259 0xc9020e509043 0x12112003298e4 0x14610c275a4a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 17174775831 0x12201d0119885 0xa93990201061 0x1452182b4a060 WTree3.empty WTree3.empty)) (WTree3.node 33061985732 0x1210204638ca4 0x8929c030a0c2 0x4651c2b1a4a0 (WTree3.node 33061985704 0x1210204639464 0x8929c030a0c2 0x4651c2b1a4a0 WTree3.empty WTree3.empty) (WTree3.node 33061985944 0x127020c110ca4 0x8929c011a0c2 0x463ac23520a0 WTree3.empty WTree3.empty))))) (WTree3.node 33066440218 0xc90150709043 0x1252190010ce1 0x1044ac2a39460 (WTree3.node 33066178886 0x28488e019885 0x1201850538886 0x1044ac2a39460 (WTree3.node 33065917890 0x1210204730ca4 0x8929c030a0c2 0x4651c2b1a4a0 (WTree3.node 33061986177 0x6922002094e6 0x12730d00110a1 0x1461ac2249ca0 (WTree3.node 33061986082 0x127020c128883 0x8929c011a0c2 0x463ac23520a0 (WTree3.node 33061986068 0x127020c129043 0x8929c011a0c2 0x463ac23520a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33065917848 0x1210204731464 0x8929c030a0c2 0x4651c2b1a4a0 WTree3.empty WTree3.empty)) (WTree3.node 33066178844 0xc849ca020c22 0x1201942831047 0x1044ac2a39460 (WTree3.node 33066178762 0xc849ca009043 0x1201942831047 0x1044ac2a39460 (WTree3.node 33065918226 0x121008e830ca4 0xe92190010ca1 0x1044ac2a39460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33066178858 0xc849ca020462 0x1201942831047 0x1044ac2a39460 WTree3.empty WTree3.empty))) (WTree3.node 33066439964 0xc849ca020c22 0x12028c2831047 0x1044ac2a39460 (WTree3.node 33066179331 0x120404c728883 0x86480a309d02 0x1242a82b41860 (WTree3.node 33066179098 0x12101043414e6 0xe91200620c25 0x471ac24520c0 (WTree3.node 33066178953 0x120404a730883 0x86480a309d02 0x1242a82b41860 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33066439882 0xc849ca009043 0x12028c2831047 0x1044ac2a39460 WTree3.empty WTree3.empty)) (WTree3.node 33066440006 0x2348880414e6 0x12008d0538886 0x1044ac2a39460 (WTree3.node 33066439978 0xc849ca020462 0x12028c2831047 0x1044ac2a39460 WTree3.empty WTree3.empty) (WTree3.node 33066440073 0x121008c838ca4 0xe919900110a1 0x1044ac2a39460 WTree3.empty WTree3.empty)))) (WTree3.node 33066701069 0x12101048194e6 0xe91a0c0110a1 0x1044ac2a39460 (WTree3.node 33066685737 0x1210088819ca6 0xe919900110a1 0x1044ac2a39460 (WTree3.node 33066685546 0xc8494e020462 0x1202846831047 0x1044ac2a39460 (WTree3.node 33066685532 0xc8494e020c22 0x1202846831047 0x1044ac2a39460 (WTree3.node 33066440451 0x121008e830ca4 0xe919900110a1 0x1044ac2a39460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33066685641 0x6920102094e6 0x1241950011cc1 0x1045a42a39460 WTree3.empty WTree3.empty)) (WTree3.node 33066686019 0x121008e819885 0xe919900110a1 0x1044ac2a39460 (WTree3.node 33066685977 0x121008e8190c5 0xe919900110a1 0x1044ac2a39460 (WTree3.node 33066685765 0x12100888194e6 0xe919900110a1 0x1044ac2a39460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33066700878 0x28488e019885 0x12018506208e5 0x1044ac2a39460 WTree3.empty WTree3.empty))) (WTree3.node 33070894634 0x284880719885 0x12028c2831047 0xca2ac223a480 (WTree3.node 33070894380 0x2901048194e6 0x1232004641427 0x1482242b29c60 (WTree3.node 33070894284 0x127400c209464 0xa90088830467 0x1482242b29c60 (WTree3.node 33066701323 0x126014e809043 0x8940ca011cc1 0x1044ac2a39460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33070894620 0x2848807190c5 0x12028c2831047 0xca2ac223a480 WTree3.empty WTree3.empty)) (WTree3.node 33070894729 0x290184839464 0x1212880831067 0x1462ac2249c80 (WTree3.node 33070894662 0x127400a609043 0xe90090430465 0x1482242b29c60 WTree3.empty WTree3.empty) (WTree3.node 33070894853 0x2901048194e6 0x1212880831067 0x1462ac2249c80 WTree3.empty WTree3.empty)))))) (WTree3.node 33133793323 0x6112404414e6 0x12028502218e3 0x675882a220c0 (WTree3.node 33133025667 0x1270190111464 0xa9310030a0e2 0x1453082b49c80 (WTree3.node 33129354396 0x283a40231464 0x12028c2641047 0x672082b520c0 (WTree3.node 33129093318 0x294004730ca4 0x1212080640ca7 0x1465882919ca0 (WTree3.node 33129093276 0x1211200339885 0x693208011ca1 0x1455882941880 (WTree3.node 33128832658 0x1210204321ca6 0x2932002214e3 0x1255082b41880 (WTree3.node 33128832418 0x1204044719885 0x6549c8011901 0x1442ac2941860 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33129093290 0x12112003390c5 0x693208011ca1 0x1455882941880 WTree3.empty WTree3.empty)) (WTree3.node 33129093654 0x12009062414e6 0x234804729106 0x1444942b32060 (WTree3.node 33129093509 0x127400c428462 0x29308051a0e4 0x1433882b49880 (WTree3.node 33129093414 0x294004719885 0x1212080640ca7 0x1465882919ca0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33129093763 0x127400c520462 0x29308051a0e4 0x1433882b49880 WTree3.empty WTree3.empty))) (WTree3.node 33129354774 0x126014e809043 0x294080431c65 0x1255082b41880 (WTree3.node 33129354534 0x127020c128883 0x294180411ca3 0x1454882b41880 (WTree3.node 33129354438 0x127020c111464 0x294180411ca3 0x1454882b41880 (WTree3.node 33129354410 0x283a40230ca4 0x12028c2641047 0x672082b520c0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33129354629 0x1210204419ca6 0x292a002218e3 0x1255082b41880 WTree3.empty WTree3.empty)) (WTree3.node 33133025434 0x61124042a0c7 0x12030502214e3 0x675882a220c0 (WTree3.node 33129354883 0x1210204321ca6 0x292a002218e3 0x1255082b41880 WTree3.empty WTree3.empty) (WTree3.node 33133025558 0x1204182711464 0x234880729106 0x1453082b49c80 WTree3.empty WTree3.empty)))) (WTree3.node 33133532313 0x1210204731464 0x292a002218e3 0x1255082b41880 (WTree3.node 33133271317 0x127400c129043 0x29308051a0e4 0x1433882b49880 (WTree3.node 33133271193 0x127400c110ca4 0x29308051a0e4 0x1433882b49880 (WTree3.node 33133271126 0x1204182728883 0x234880729106 0x1453082b49c80 (WTree3.node 33133271098 0x6112404414e6 0x12030502214e3 0x675882a220c0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33133271235 0x127400c111464 0x29308051a0e4 0x1433882b49880 WTree3.empty WTree3.empty)) (WTree3.node 33133532218 0x1270190509043 0x694080431c25 0x1255082b41880 (WTree3.node 33133271571 0x12040c2221ca6 0x283a402214c3 0x675882a220c0 (WTree3.node 33133271331 0x127400c128883 0x29308051a0e4 0x1433882b49880 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33133532246 0x12601ca809043 0x294080431c65 0x1255082b41880 WTree3.empty WTree3.empty))) (WTree3.node 33133547550 0xe90150609043 0x1273200221423 0x1255082b41880 (WTree3.node 33133532451 0x1210204719885 0x292a002218e3 0x1255082b41880 (WTree3.node 33133532437 0x12102047190c5 0x292a002218e3 0x1255082b41880 (WTree3.node 33133532355 0x1210204730ca4 0x292a002218e3 0x1255082b41880 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33133532691 0x12320041414e6 0x2912003298e4 0x6758824520c0 WTree3.empty WTree3.empty)) (WTree3.node 33133547783 0x1204182711464 0x283a404118a3 0x6758824520c0 (WTree3.node 33133547659 0x61124042a0c7 0x12028502218e3 0x675882a220c0 WTree3.empty WTree3.empty) (WTree3.node 33133793309 0x611240441ca6 0x12028502218e3 0x675882a220c0 WTree3.empty WTree3.empty))))) (WTree3.node 33141918778 0x1270190509043 0x692080831427 0x1462882b49c80 (WTree3.node 33137986662 0x10149c0230ca4 0x1203050329c44 0x1462882b49c80 (WTree3.node 33137741094 0x1274002611464 0xe90090430465 0x1482242b29c60 (WTree3.node 33137740970 0x126020e509043 0x694188011ca1 0xaa22c263a460 (WTree3.node 33137740956 0x126020e508883 0x694188011ca1 0xaa22c263a460 (WTree3.node 33133793351 0x1204182728883 0x283a404118a3 0x6758824520c0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33137740998 0x1274002628883 0xe90090430465 0x1482242b29c60 WTree3.empty WTree3.empty)) (WTree3.node 33137741443 0x127400c520462 0x292880831067 0x1433882b490c0 (WTree3.node 33137741334 0xc9014e809043 0x1214080431c65 0x1462882b49c80 (WTree3.node 33137741189 0x127400c428462 0x292880831067 0x1433882b490c0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33137986620 0x2900c48214e6 0x1232004641427 0x1482242b29c60 WTree3.empty WTree3.empty))) (WTree3.node 33137987107 0x127400c509043 0x292880831067 0x1433882b490c0 (WTree3.node 33137986853 0x125020c438462 0x2912005198e4 0x1462882b49c80 (WTree3.node 33137986757 0x127400c209464 0x292880831067 0x1433882b490c0 (WTree3.node 33137986729 0x127400c208ca4 0x292880831067 0x1433882b490c0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33137987093 0x127400c508883 0x292880831067 0x1433882b490c0 WTree3.empty WTree3.empty)) (WTree3.node 33138002061 0x1270190209464 0x891940830827 0x1462882b49c80 (WTree3.node 33138001966 0x10149c0230ca4 0x12018506208e5 0x1462882b49c80 WTree3.empty WTree3.empty) (WTree3.node 33138002439 0xc9014e809043 0x1214080519cc4 0x1462882b49c80 WTree3.empty WTree3.empty)))) (WTree3.node 33142179869 0x10149c0231464 0x12028502218e3 0x1462882b49c80 (WTree3.node 33141919011 0x127400c128883 0x292880831067 0x1433882b490c0 (WTree3.node 33141918915 0x127400c111464 0x292880831067 0x1433882b490c0 (WTree3.node 33141918873 0x127400c110ca4 0x292880831067 0x1433882b490c0 (WTree3.node 33141918806 0x126020a709043 0x291200620ce5 0x1462882b49c80 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33141918997 0x127400c129043 0x292880831067 0x1433882b490c0 WTree3.empty WTree3.empty)) (WTree3.node 33141934219 0x10149c0219885 0x12028502218e3 0x1462882b49c80 (WTree3.node 33141934110 0x1270150609043 0xe93200221423 0x1462882b49c80 (WTree3.node 33141919251 0x12320041414e6 0x2900c4831487 0x1482242b29c60 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33141934343 0x2901c4819885 0x12218026410a7 0x1482242b29c60 WTree3.empty WTree3.empty))) (WTree3.node 33191747218 0x1210204321ca6 0x2932002214e3 0x6712c2a220c0 (WTree3.node 33191746964 0x120404e231464 0x6549c8011901 0x1442ac2941860 (WTree3.node 33142179911 0x2901c4830ca4 0x12218026410a7 0x1482242b29c60 (WTree3.node 33142179883 0x10149c0230ca4 0x12028502218e3 0x1462882b49c80 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33191746978 0x120404e230ca4 0x6549c8011901 0x1442ac2941860 WTree3.empty WTree3.empty)) (WTree3.node 33192007850 0x2849c0230ca4 0x1201942641047 0x671102b520c0 (WTree3.node 33192007836 0x2849c0231464 0x1201942641047 0x671102b520c0 WTree3.empty WTree3.empty) (WTree3.node 33192007878 0x1210204730ca4 0x293200411ca3 0x6712c24520c0 WTree3.empty WTree3.empty))))))) (WTree3.node 33209257059 0x10149c0230ca4 0x1200950411cc3 0x14611c2b49460 (WTree3.node 33204587909 0x1210204419ca6 0x291140830c87 0x14611c2b49460 (WTree3.node 33200379171 0x290204719885 0x1211140830c87 0x14612c2349ca0 (WTree3.node 33196201603 0x290204321ca6 0x1211140830c87 0x14612c2349ca0 (WTree3.node 33196201130 0x1214080719885 0x694188011ca1 0x14512c2941880 (WTree3.node 33192008323 0x120404e628883 0x86480a309d02 0x1242a82b41860 (WTree3.node 33192008214 0x12009043414e6 0x234804729106 0x1444942b32060 (WTree3.node 33192008069 0x120404e530883 0x86480a309d02 0x1242a82b41860 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33196201116 0x12140807190c5 0x694188011ca1 0x14512c2941880 WTree3.empty WTree3.empty)) (WTree3.node 33196201349 0x290204419ca6 0x1211140830c87 0x14612c2349ca0 (WTree3.node 33196201254 0x127020c128883 0x294180411ca3 0x6712c24520c0 (WTree3.node 33196201158 0x127020c111464 0x294180411ca3 0x6712c24520c0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33196201494 0x12301041414e6 0x294080431c65 0x6712c24520c0 WTree3.empty WTree3.empty))) (WTree3.node 33200378966 0x12101c4830ca4 0x291200620ce5 0x14612c2349ca0 (WTree3.node 33200133507 0x1014880730ca4 0x1200910538866 0x14612c2349ca0 (WTree3.node 33200133398 0x12101c4819885 0x291200620ce5 0x14612c2349ca0 (WTree3.node 33200133274 0x1014880730ca4 0x12009905188e4 0x14612c2349ca0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33200378938 0x1014880719885 0x12009905188e4 0x14612c2349ca0 WTree3.empty WTree3.empty)) (WTree3.node 33200379075 0x290204730ca4 0x1211140830c87 0x14612c2349ca0 (WTree3.node 33200379033 0x290204731464 0x1211140830c87 0x14612c2349ca0 WTree3.empty WTree3.empty) (WTree3.node 33200379157 0x2902047190c5 0x1211140830c87 0x14612c2349ca0 WTree3.empty WTree3.empty)))) (WTree3.node 33200624931 0x120404e230ca4 0xa34808640827 0x1442a4265a060 (WTree3.node 33200624698 0x1270190509043 0xe94080620c25 0x14612c2349ca0 (WTree3.node 33200394379 0xe90190111464 0x1241940830827 0x6712c2a220c0 (WTree3.node 33200394270 0xe90090130ca4 0x1273200221423 0x6712c24520c0 (WTree3.node 33200379411 0x12040c2221ca6 0x2849c02214c3 0x14612c2349ca0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33200394503 0x12101c4819885 0x291200538c86 0x14612c2349ca0 WTree3.empty WTree3.empty)) (WTree3.node 33200624835 0x120404e219885 0xa34808640827 0x1442a4265a060 (WTree3.node 33200624793 0x120404e2190c5 0xa34808640827 0x1442a4265a060 (WTree3.node 33200624726 0x1203202728883 0x231240729106 0x1451182b49c80 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33200624917 0x120404e231464 0xa34808640827 0x1442a4265a060 WTree3.empty WTree3.empty))) (WTree3.node 33204587676 0x1220202339885 0x694188011ca1 0xaa22c263a460 (WTree3.node 33200885803 0x1014880719885 0x12009504118e3 0x14612c2349ca0 (WTree3.node 33200885789 0x10148807190c5 0x12009504118e3 0x14612c2349ca0 (WTree3.node 33200625171 0x12040c22390c5 0x2849c02214c3 0x14612c2349ca0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33200885831 0x12101c4830ca4 0x291200519cc4 0x14612c2349ca0 WTree3.empty WTree3.empty)) (WTree3.node 33204587718 0x121400e219885 0xe90090430465 0x1452242b41860 (WTree3.node 33204587690 0x12202023390c5 0x694188011ca1 0xaa22c263a460 WTree3.empty WTree3.empty) (WTree3.node 33204587814 0x121400e230ca4 0xe90090430465 0x1452242b41860 WTree3.empty WTree3.empty))))) (WTree3.node 33208765635 0x1210204730ca4 0x291140830c87 0x14611c2b49460 (WTree3.node 33205109806 0x10149c0230ca4 0x12018506208e5 0x14311c2b490c0 (WTree3.node 33205079209 0x120404e3110c5 0x254880641067 0x14219c2b49880 (WTree3.node 33205079100 0x10149c0231464 0x12009904114e3 0x14611c2b49460 (WTree3.node 33204588163 0x1210204321ca6 0x291140830c87 0x14611c2b49460 (WTree3.node 33204588054 0x12301022414e6 0xe93010221423 0x1452242b41860 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33205079142 0x10149c0230ca4 0x1200990411ca3 0x14611c2b49460 WTree3.empty WTree3.empty)) (WTree3.node 33205079573 0x120404e610ca4 0x254880641067 0x14219c2b49880 (WTree3.node 33205079333 0x2901048194e6 0x12112005198e4 0x14611c2b49460 (WTree3.node 33205079237 0x120404e311885 0x254880641067 0x14219c2b49880 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33205079587 0x120404e611464 0x254880641067 0x14219c2b49880 WTree3.empty WTree3.empty))) (WTree3.node 33208520067 0x10149c0219885 0x1200910538866 0x14611c2b49460 (WTree3.node 33208519834 0x10149c0219885 0x12009905188e4 0x14611c2b49460 (WTree3.node 33205110279 0xc9014e809043 0x1214080519cc4 0x14311c2b490c0 (WTree3.node 33205109901 0x1270190209464 0x891940830827 0x14311c2b490c0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33208519958 0x2901c4819885 0x1211200620ce5 0x14611c2b49460 WTree3.empty WTree3.empty)) (WTree3.node 33208765526 0x2901c4830ca4 0x1211200620ce5 0x14611c2b49460 (WTree3.node 33208765498 0x10149c0230ca4 0x12009905188e4 0x14611c2b49460 WTree3.empty WTree3.empty) (WTree3.node 33208765593 0x1210204731464 0x291140830c87 0x14611c2b49460 WTree3.empty WTree3.empty)))) (WTree3.node 33209011395 0x120404e219885 0x254880641067 0x14219c2b49880 (WTree3.node 33208780939 0x126400e520462 0x890206538446 0x1252282b41860 (WTree3.node 33208765971 0x12040c2221ca6 0x284880729066 0x14611c2b49460 (WTree3.node 33208765731 0x1210204719885 0x291140830c87 0x14611c2b49460 (WTree3.node 33208765717 0x12102047190c5 0x291140830c87 0x14611c2b49460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33208780830 0x12201023414e6 0x294004431c65 0xa9228265a060 WTree3.empty WTree3.empty)) (WTree3.node 33209011286 0x12240061390c5 0x4900c253a086 0x1452182b49c60 (WTree3.node 33209011258 0xe90190509043 0x1274080620c25 0x14611c2b49460 (WTree3.node 33208781063 0x2901c4819885 0x1211200538c86 0x14611c2b49460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33209011353 0x120404e2190c5 0x254880641067 0x14219c2b49880 WTree3.empty WTree3.empty))) (WTree3.node 33209042059 0x10149c0219885 0x12028502218e3 0x14311c2b490c0 (WTree3.node 33209011731 0x12040c22390c5 0x284880729066 0x14611c2b49460 (WTree3.node 33209011491 0x120404e230ca4 0x254880641067 0x14219c2b49880 (WTree3.node 33209011477 0x120404e231464 0x254880641067 0x14219c2b49880 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33209041950 0x1270150609043 0xe93200221423 0x14311c2b490c0 WTree3.empty WTree3.empty)) (WTree3.node 33209257017 0x2901c4831464 0x12112005198e4 0x14611c2b49460 (WTree3.node 33209042183 0x120408e130ca4 0x6148046220e5 0xa9510265a060 WTree3.empty WTree3.empty) (WTree3.node 33209257045 0x10149c0231464 0x1200950411cc3 0x14611c2b49460 WTree3.empty WTree3.empty)))))) (WTree3.node 33263047830 0x12100c48390c5 0x291200620ce5 0x14612c2349ca0 (WTree3.node 33212943446 0x12012061390c5 0x106480e221423 0x1452182b49c60 (WTree3.node 33209502873 0x120404e2190c5 0xa149804120e3 0x4732c281a8a0 (WTree3.node 33209287723 0x10149c0230ca4 0x12028502218e3 0x14311c2b490c0 (WTree3.node 33209272391 0x2901c4830ca4 0x1211200519cc4 0x14611c2b49460 (WTree3.node 33209272363 0x10149c0230ca4 0x12009504118e3 0x14611c2b49460 (WTree3.node 33209272349 0x10149c0231464 0x12009504118e3 0x14611c2b49460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33209287709 0x10149c0231464 0x12028502218e3 0x14311c2b490c0 WTree3.empty WTree3.empty)) (WTree3.node 33209502778 0x4900c24414e6 0x1274080620c25 0x14230c2b49ca0 (WTree3.node 33209303055 0x127280c820462 0x291200538c86 0x1253282b41040 (WTree3.node 33209287751 0x120408e119885 0x6148046220e5 0xa9510265a060 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33209502806 0x1260202728883 0xe93010221423 0x1452182b49c60 WTree3.empty WTree3.empty))) (WTree3.node 33209763869 0x4900c28214e6 0x12740c0430825 0x14230c2b49ca0 (WTree3.node 33209503011 0x120404e230ca4 0xa149804120e3 0x4732c281a8a0 (WTree3.node 33209502997 0x120404e231464 0xa149804120e3 0x4732c281a8a0 (WTree3.node 33209502915 0x120404e219885 0xa149804120e3 0x4732c281a8a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33209503251 0x120414e609043 0x284880729066 0x14230c2b49ca0 WTree3.empty WTree3.empty)) (WTree3.node 33209763911 0x120408e119885 0x284880538c86 0x14230c2b49ca0 (WTree3.node 33209763883 0x4900c2821ca6 0x12740c0430825 0x14230c2b49ca0 WTree3.empty WTree3.empty) (WTree3.node 33212943418 0xe90190128883 0x1274080620c25 0x14611c2b49460 WTree3.empty WTree3.empty)))) (WTree3.node 33213465643 0x1270190128883 0x8928c0830827 0x14311c2b490c0 (WTree3.node 33212943891 0x12301041414e6 0x4908c0831487 0x4732c23520a0 (WTree3.node 33212943637 0x12140047190c5 0x49018232a0e4 0x145224265a060 (WTree3.node 33212943555 0x1214004730ca4 0x49018232a0e4 0x145224265a060 (WTree3.node 33212943513 0x1214004731464 0x49018232a0e4 0x145224265a060 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33212943651 0x1214004719885 0x49018232a0e4 0x145224265a060 WTree3.empty WTree3.empty)) (WTree3.node 33212974343 0x1220206121ca6 0x291200538c86 0x14311c2b490c0 (WTree3.node 33212974219 0x1270190111464 0x891940830827 0x14311c2b490c0 (WTree3.node 33212974110 0xa9380c820462 0x127020c4104a3 0x1484902b29c60 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33213465629 0x1270190129043 0x8928c0830827 0x14311c2b490c0 WTree3.empty WTree3.empty))) (WTree3.node 33258854550 0x12008c48390c5 0x234804729106 0x144494265a060 (WTree3.node 33213957163 0x12012023390c5 0x884806538446 0x145490265a060 (WTree3.node 33213957149 0x1201202339885 0x884806538446 0x145490265a060 (WTree3.node 33213465671 0x12202061390c5 0x291200519cc4 0x14311c2b490c0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33213957191 0x12012061390c5 0x106480e328444 0x1453102b49c60 WTree3.empty WTree3.empty)) (WTree3.node 33259100309 0x12008c48214e6 0x86480a119d02 0xc43942b52060 (WTree3.node 33259100214 0x12008c4821ca6 0x234804729106 0x144494265a060 WTree3.empty WTree3.empty) (WTree3.node 33259100323 0x12008c4821ca6 0x86480a119d02 0xc43942b52060 WTree3.empty WTree3.empty))))) (WTree3.node 33271956615 0x120418e111464 0x6148046220e5 0xa9510265a060 (WTree3.node 33267732503 0x12011c2819885 0x484802519cc4 0xc4394285a860 (WTree3.node 33263539254 0x1201844821ca6 0x106480e221423 0x1442a4265a060 (WTree3.node 33263293603 0x12009d0230ca4 0x6821d20114c1 0x14512c2941880 (WTree3.node 33263293589 0x12009d0231464 0x6821d20114c1 0x14512c2941880 (WTree3.node 33263293494 0x12100c4821ca6 0x291200620ce5 0x14612c2349ca0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33263308935 0x12100c48390c5 0x291200538c86 0x14612c2349ca0 WTree3.empty WTree3.empty)) (WTree3.node 33267225747 0x1204082321ca6 0x2849c02214c3 0x14612c2349ca0 (WTree3.node 33263539363 0x1201844821ca6 0xa34808830827 0xc429c2b52060 (WTree3.node 33263539349 0x12018448214e6 0xa34808830827 0xc429c2b52060 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33267486743 0x12011c2830ca4 0x484802519cc4 0xc4394285a860 WTree3.empty WTree3.empty))) (WTree3.node 33271695495 0x2900c48390c5 0x1211200538c86 0x14611c2b49460 (WTree3.node 33271680149 0x120418e129043 0x6549880120e1 0x14522c2941860 (WTree3.node 33271680054 0x2900c4821ca6 0x1211200620ce5 0x14611c2b49460 (WTree3.node 33271434390 0x2900c48390c5 0x1211200620ce5 0x14611c2b49460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33271680163 0x120418e128883 0x6549880120e1 0x14522c2941860 WTree3.empty WTree3.empty)) (WTree3.node 33271925909 0x120320e129043 0x67228c012121 0x483a423228c0 (WTree3.node 33271925814 0x120320e128883 0x106480e221423 0x1452182b49c60 WTree3.empty WTree3.empty) (WTree3.node 33271925923 0x120320e128883 0x67228c012121 0x483a423228c0 WTree3.empty WTree3.empty)))) (WTree3.node 33276119063 0x1203890130ca4 0x1024802538c86 0xe5218285a860 (WTree3.node 33272417429 0x12300828214e6 0xa13240221d03 0x4838c2b510c0 (WTree3.node 33272202279 0x120418e128883 0x6148046220e5 0xa9510265a060 (WTree3.node 33272186919 0x2900c4821ca6 0x1211200519cc4 0x14611c2b49460 (WTree3.node 33272171573 0x2900c48214e6 0x12112005198e4 0x14611c2b49460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33272417334 0x1230082821ca6 0xe93010221423 0x145224265a060 WTree3.empty WTree3.empty)) (WTree3.node 33275873303 0x1203890119885 0x1024802538c86 0xe5218285a860 (WTree3.node 33275612307 0x1204082321ca6 0x284880729066 0x14611c2b49460 (WTree3.node 33272417443 0x1230082821ca6 0xa13240221d03 0x4838c2b510c0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33276103731 0x12040823390c5 0x284880729066 0x14611c2b49460 WTree3.empty WTree3.empty))) (WTree3.node 33280051223 0x12011061414e6 0x106480e309482 0xe5218285a860 (WTree3.node 33279790227 0x1204082730ca4 0x284880729066 0x14611c2b49460 (WTree3.node 33276610583 0x12201c2819885 0x494002519cc4 0xa7218285a860 (WTree3.node 33276134423 0x12020861414e6 0x2348046410a7 0xe5310285a860 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 33280035891 0x1204082719885 0x284880729066 0x14611c2b49460 WTree3.empty WTree3.empty)) (WTree3.node 33280312343 0x12011d0119885 0x2748104118a3 0xe5310285a860 (WTree3.node 33280066583 0x12011d0130ca4 0x2748104118a3 0xe5310285a860 WTree3.empty WTree3.empty) (WTree3.node 33280803863 0x12201d0119885 0x2938104118a3 0xe5310285a860 WTree3.empty WTree3.empty))))))))) (WTree3.node 34279048487 0x1203a0c128883 0x106480e328444 0x1453102b49c60 (WTree3.node 34194184854 0x1210204321ca6 0x49180253a086 0x1443142b49c60 (WTree3.node 34140393565 0xe90190129043 0x1234100538826 0x14531c2b48880 (WTree3.node 34135724238 0x1014804730ca4 0x12008d06208e5 0x1045242b39460 (WTree3.node 34131516195 0x1210204719885 0xa9300830a0e2 0x1443142b49c60 (WTree3.node 34131515708 0x28480e231464 0x12030504114e3 0x1044a82b39460 (WTree3.node 34131270298 0x127400c520462 0xe91200620c25 0x465a82919ca0 (WTree3.node 34131270058 0x1210204719885 0x693208011ca1 0x12452c2839460 (WTree3.node 34131270044 0x12102047190c5 0x693208011ca1 0x12452c2839460 (WTree3.node 34127077282 0x1220046821ca6 0x8929c011a0c2 0x4638c2b520a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34131270086 0x28480e219885 0x1201850538886 0x1044a82b39460 WTree3.empty WTree3.empty)) (WTree3.node 34131515612 0xc8480e508883 0x1202144640467 0xc43942b52060 (WTree3.node 34131270531 0x1210204321ca6 0xa9300811a0e2 0x1443142b49c60 (WTree3.node 34131270422 0x120088e830ca4 0x234804729106 0x144494265a060 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34131515626 0xc8480e509043 0x1202144640467 0xc43942b52060 WTree3.empty WTree3.empty))) (WTree3.node 34131515990 0x120088e819885 0x234804729106 0x144494265a060 (WTree3.node 34131515845 0x1210204638ca4 0xa9300811a0e2 0x1443142b49c60 (WTree3.node 34131515817 0x1210204639464 0xa9300811a0e2 0x1443142b49c60 (WTree3.node 34131515750 0x28480e230ca4 0x1203050411ca3 0x1044a82b39460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34131515962 0x127400c509043 0xe91200620c25 0x465a82919ca0 WTree3.empty WTree3.empty)) (WTree3.node 34131516099 0x1210204730ca4 0xa9300830a0e2 0x1443142b49c60 (WTree3.node 34131516057 0x1210204731464 0xa9300830a0e2 0x1443142b49c60 WTree3.empty WTree3.empty) (WTree3.node 34131516181 0x12102047190c5 0xa9300830a0e2 0x1443142b49c60 WTree3.empty WTree3.empty)))) (WTree3.node 34135709030 0x127020c128883 0xa9400c221c23 0x1444a02b39460 (WTree3.node 34135463702 0x121008e830ca4 0xe93010221423 0x1045242b39460 (WTree3.node 34135463366 0x1014804730ca4 0x12008d0538886 0x1045242b39460 (WTree3.node 34135463338 0x127020c128883 0x694188011ca1 0x12452c2839460 (WTree3.node 34135463324 0x127020c129043 0x694188011ca1 0x12452c2839460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34135463578 0x127400c520462 0xa9020c4104e3 0x1045242b39460 WTree3.empty WTree3.empty)) (WTree3.node 34135708906 0x1270190128883 0x69410c011ca1 0x12452c2839460 (WTree3.node 34135708892 0x1270190129043 0x69410c011ca1 0x12452c2839460 (WTree3.node 34135463811 0x1210204321ca6 0x892a003098e2 0x4652c2919ca0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34135708988 0x10148047190c5 0x12009903288e4 0x1045242b39460 WTree3.empty WTree3.empty))) (WTree3.node 34135709337 0x1014804731464 0x1200910728866 0x1045242b39460 (WTree3.node 34135709242 0x127400c509043 0xa9020c4104e3 0x1045242b39460 (WTree3.node 34135709125 0x1210204638ca4 0x892a003098e2 0x4652c2919ca0 (WTree3.node 34135709097 0x1210204639464 0x892a003098e2 0x4652c2919ca0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34135709270 0x121008e819885 0xe93010221423 0x1045242b39460 WTree3.empty WTree3.empty)) (WTree3.node 34135709461 0x10148047190c5 0x1200910728866 0x1045242b39460 (WTree3.node 34135709379 0x1014804730ca4 0x1200910728866 0x1045242b39460 WTree3.empty WTree3.empty) (WTree3.node 34135709475 0x1014804719885 0x1200910728866 0x1045242b39460 WTree3.empty WTree3.empty))))) (WTree3.node 34139641146 0x127400c128883 0xa9020c4104e3 0x1045242b39460 (WTree3.node 34135954857 0x1214004639464 0xa9018811a0e2 0x1442982b49c60 (WTree3.node 34135724807 0x121008e830ca4 0xe93010309482 0x1045242b39460 (WTree3.node 34135724574 0x12301041414e6 0x294004431c65 0x1444a02b39460 (WTree3.node 34135724429 0x127400c428462 0x890206538446 0x1045242b39460 (WTree3.node 34135724334 0x1014804719885 0x12008d06208e5 0x1045242b39460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34135724683 0x127400c520462 0x890206538446 0x1045242b39460 WTree3.empty WTree3.empty)) (WTree3.node 34135954748 0x10148047190c5 0x12009904114e3 0x1045242b39460 (WTree3.node 34135954666 0x6148044414e6 0x1202904640467 0xc429c2b52060 (WTree3.node 34135954652 0x614804441ca6 0x1202904640467 0xc429c2b52060 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34135954790 0x1014804719885 0x1200990411ca3 0x1045242b39460 WTree3.empty WTree3.empty))) (WTree3.node 34135955139 0x1214004730ca4 0xa9018830a0e2 0x1442982b49c60 (WTree3.node 34135955030 0x120104e819885 0x106480e221423 0x1442a4265a060 (WTree3.node 34135955002 0x127020c509043 0xe94080620c25 0x4652c2919ca0 (WTree3.node 34135954885 0x1214004638ca4 0xa9018811a0e2 0x1442982b49c60 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34135955097 0x1214004731464 0xa9018830a0e2 0x1442982b49c60 WTree3.empty WTree3.empty)) (WTree3.node 34135955235 0x1214004719885 0xa9018830a0e2 0x1442982b49c60 (WTree3.node 34135955221 0x12140047190c5 0xa9018830a0e2 0x1442982b49c60 WTree3.empty WTree3.empty) (WTree3.node 34139641050 0x127400c111464 0xa9020c4104e3 0x1045242b39460 WTree3.empty WTree3.empty)))) (WTree3.node 34139902251 0x127400c128883 0x890206538446 0x1045242b39460 (WTree3.node 34139656478 0x2900d02390c5 0x1211010620ce5 0x1045242b39460 (WTree3.node 34139641283 0x1210204730ca4 0x892a003098e2 0x4652c2919ca0 (WTree3.node 34139641241 0x1210204731464 0x892a003098e2 0x4652c2919ca0 (WTree3.node 34139641174 0x12300881414e6 0x294080431c65 0x12552c2811880 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34139641619 0x1204046221ca6 0xc8480e518824 0x1045242b39460 WTree3.empty WTree3.empty)) (WTree3.node 34139902155 0x127400c111464 0x890206538446 0x1045242b39460 (WTree3.node 34139902046 0x2900d0221ca6 0x1211010620ce5 0x1045242b39460 (WTree3.node 34139656587 0xc8480e520462 0x120404a221cc3 0x1045242b39460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34139902237 0x127400c129043 0x890206538446 0x1045242b39460 WTree3.empty WTree3.empty))) (WTree3.node 34140147997 0x127400c129043 0x89020a309cc2 0x1045242b39460 (WTree3.node 34140147806 0x12601ca809043 0xe9400c4104a3 0x1045242b39460 (WTree3.node 34139902491 0x12040c2221ca6 0xc849c0518824 0x4652c2919ca0 (WTree3.node 34139902279 0x2900d0221ca6 0x1211010538c86 0x1045242b39460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34140147915 0x127400c111464 0x89020a309cc2 0x1045242b39460 WTree3.empty WTree3.empty)) (WTree3.node 34140148039 0x12601ca809043 0xe9400c328444 0x1045242b39460 (WTree3.node 34140148011 0x127400c128883 0x89020a309cc2 0x1045242b39460 WTree3.empty WTree3.empty) (WTree3.node 34140148251 0x12040c22390c5 0xc849c0518824 0x4652c2919ca0 WTree3.empty WTree3.empty)))))) (WTree3.node 34144371918 0x101480e219885 0x1203202329c44 0x1462902b49c60 (WTree3.node 34144096035 0x284804719885 0x1204142221cc3 0x1462142b49c60 (WTree3.node 34144095548 0x2848047190c5 0x12040c2621c45 0x1462142b49c60 (WTree3.node 34143850138 0x1210204321ca6 0x692004831427 0x1462142b49c60 (WTree3.node 34143849898 0x12200503390c5 0x6921900114e1 0x14522c2941860 (WTree3.node 34143849884 0x1220050339885 0x6921900114e1 0x14522c2941860 (WTree3.node 34140393579 0xe90190128883 0x1234100538826 0x14531c2b48880 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34143849926 0x284804730ca4 0x1204182411ca3 0x1462142b49c60 WTree3.empty WTree3.empty)) (WTree3.node 34144095452 0x1270050610ca4 0x69220c0114e1 0x14522c2941860 (WTree3.node 34143850371 0x1210204321ca6 0x89180a830827 0x1462142b49c60 (WTree3.node 34143850262 0x1210206221ca6 0xe93010221423 0x1462142b49c60 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34144095466 0x1270050611464 0x69220c0114e1 0x14522c2941860 WTree3.empty WTree3.empty))) (WTree3.node 34144095830 0x12102062390c5 0xe93010221423 0x1462142b49c60 (WTree3.node 34144095685 0x1210204638ca4 0x89180a830827 0x1462142b49c60 (WTree3.node 34144095657 0x1210204639464 0x89180a830827 0x1462142b49c60 (WTree3.node 34144095590 0x12200503390c5 0xa93010221c23 0x1452242b41860 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34144095802 0x12102043390c5 0x692004831427 0x1462142b49c60 WTree3.empty WTree3.empty)) (WTree3.node 34144095939 0x284804730ca4 0x1204142221cc3 0x1462142b49c60 (WTree3.node 34144095897 0x284804731464 0x1204142221cc3 0x1462142b49c60 WTree3.empty WTree3.empty) (WTree3.node 34144096021 0x2848047190c5 0x1204142221cc3 0x1462142b49c60 WTree3.empty WTree3.empty)))) (WTree3.node 34144341350 0x284804719885 0x12040c2538886 0x1462142b49c60 (WTree3.node 34144111243 0x290090730ca4 0x12428103098e2 0x1462142b49c60 (WTree3.node 34144110989 0x290090638ca4 0x12428103098e2 0x1462142b49c60 (WTree3.node 34144110894 0x284804719885 0x1204182329c44 0x1462142b49c60 (WTree3.node 34144110798 0x284804730ca4 0x1204182329c44 0x1462142b49c60 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34144111134 0xc9004e828883 0x1214004431c65 0x1452242b41860 WTree3.empty WTree3.empty)) (WTree3.node 34144341226 0x1270810611464 0x68490c011ca1 0xab228263a460 (WTree3.node 34144341212 0x1270810610ca4 0x68490c011ca1 0xab228263a460 (WTree3.node 34144111367 0x1210206221ca6 0xe93010309482 0x1462142b49c60 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34144341308 0x2848047190c5 0x12040c2539046 0x1462142b49c60 WTree3.empty WTree3.empty))) (WTree3.node 34144341657 0x490046839885 0x1234008538826 0x1452182b49c60 (WTree3.node 34144341562 0x291010719885 0x12101902214e3 0x1462142b49c60 (WTree3.node 34144341445 0x1203a02530883 0x103480e430825 0x1452182b49c60 (WTree3.node 34144341417 0x1203a02531043 0x103480e430825 0x1452182b49c60 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34144341590 0x1203a04130ca4 0x106480e221423 0x1452182b49c60 WTree3.empty WTree3.empty)) (WTree3.node 34144341781 0x4900468214e6 0x1234008538826 0x1452182b49c60 (WTree3.node 34144341699 0x4900468390c5 0x1234008538826 0x1452182b49c60 WTree3.empty WTree3.empty) (WTree3.node 34144341795 0x490046821ca6 0x1234008538826 0x1452182b49c60 WTree3.empty WTree3.empty))))) (WTree3.node 34144617677 0x290090419ca6 0x12128102218e3 0x1462902b49c60 (WTree3.node 34144587349 0x1210204339885 0x892806830827 0x1462142b49c60 (WTree3.node 34144372487 0x12041c4119885 0x6148046220e5 0xa9510265a060 (WTree3.node 34144372254 0x1260150709043 0x291010620ce5 0x1462902b49c60 (WTree3.node 34144372109 0x290090638ca4 0x12128102218e3 0x1462902b49c60 (WTree3.node 34144372014 0x101480e230ca4 0x1203202329c44 0x1462902b49c60 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34144372363 0x290090730ca4 0x12128102218e3 0x1462902b49c60 WTree3.empty WTree3.empty)) (WTree3.node 34144587109 0x121020c239464 0xe93010328824 0x1462142b49c60 (WTree3.node 34144586985 0x1210204639464 0x892806830827 0x1462142b49c60 (WTree3.node 34144586876 0x106480e508883 0x1200a0c4114e3 0x1462142b49c60 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34144587321 0x1210206239885 0xe93010328824 0x1462142b49c60 WTree3.empty WTree3.empty))) (WTree3.node 34144602653 0x1210204339885 0x892806830447 0x1462142b49c60 (WTree3.node 34144602317 0x1210204638ca4 0x892806830447 0x1462142b49c60 (WTree3.node 34144602222 0x106480e509043 0x1200a0c411ca3 0x1462142b49c60 (WTree3.node 34144587363 0x12102043390c5 0x892806830827 0x1462142b49c60 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34144602413 0x1210190239464 0x2910105198e4 0x1462142b49c60 WTree3.empty WTree3.empty)) (WTree3.node 34144602695 0x12102062390c5 0xe93010328444 0x1462142b49c60 (WTree3.node 34144602667 0x12102043390c5 0x892806830447 0x1462142b49c60 WTree3.empty WTree3.empty) (WTree3.node 34144617582 0x1270050611464 0x29400c411ca3 0x1454902b41860 WTree3.empty WTree3.empty)))) (WTree3.node 34144832937 0x490046741885 0x1244140309cc2 0x14219c2b49880 (WTree3.node 34144633359 0xc9014e809043 0x1214080519cc4 0x14531c2b49040 (WTree3.node 34144618027 0x290090719885 0x12128102218e3 0x1462902b49c60 (WTree3.node 34144618013 0x2900907190c5 0x12128102218e3 0x1462902b49c60 (WTree3.node 34144617773 0x1234004409ca6 0xe9020c3090a2 0x1462902b49c60 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34144618055 0x12041c4130ca4 0x6148046220e5 0xa9510265a060 WTree3.empty WTree3.empty)) (WTree3.node 34144832828 0x4900468214e6 0x1274080430c25 0x14230c2b49ca0 (WTree3.node 34144832746 0xe14240611464 0x1250104640467 0x4838c2b510c0 (WTree3.node 34144832732 0xe14240610ca4 0x1250104640467 0x4838c2b510c0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34144832870 0x490046821ca6 0x1274080430465 0x14230c2b49ca0 WTree3.empty WTree3.empty))) (WTree3.node 34144833219 0x4900468390c5 0x1244140119cc2 0x14219c2b49880 (WTree3.node 34144833110 0x122004e819885 0xe93010221423 0x145224265a060 (WTree3.node 34144833082 0x4900464414e6 0x1274080620c25 0x14230c2b49ca0 (WTree3.node 34144832965 0x4900467410c5 0x1244140309cc2 0x14219c2b49880 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34144833177 0x490046839885 0x1244140119cc2 0x14219c2b49880 WTree3.empty WTree3.empty)) (WTree3.node 34144833315 0x490046821ca6 0x1244140119cc2 0x14219c2b49880 (WTree3.node 34144833301 0x4900468214e6 0x1244140119cc2 0x14219c2b49880 WTree3.empty WTree3.empty) (WTree3.node 34194184614 0xe94002611464 0x1212080640ca7 0x4720c2b520c0 WTree3.empty WTree3.empty))))))) (WTree3.node 34215626839 0x12040861390c5 0xe14a00430865 0x47320235a8a0 (WTree3.node 34210957703 0x12101d0219885 0x291010538c86 0x1462142b49c60 (WTree3.node 34202816807 0x1214004719885 0x294080519cc4 0x1461882b49ca0 (WTree3.node 34202555797 0x12040447190c5 0x653248011d01 0x1245a82839460 (WTree3.node 34198362531 0x12041c2611464 0x664948011d01 0x1442ac2941860 (WTree3.node 34198362422 0x1210204719885 0x49180253a086 0x1443142b49c60 (WTree3.node 34198362326 0x1210204730ca4 0x49180253a086 0x1443142b49c60 (WTree3.node 34198362298 0x12100c44414e6 0xe91200620c25 0x471902b520c0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34198362517 0x12041c2610ca4 0x664948011d01 0x1442ac2941860 WTree3.empty WTree3.empty)) (WTree3.node 34202555606 0x1214004730ca4 0x294080431c65 0x1461882b49ca0 (WTree3.node 34202555578 0xc901d0128883 0x1232080831427 0x471902b520c0 (WTree3.node 34198362771 0x1214004321ca6 0x2940803298e4 0x1461882b49ca0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34202555702 0x1214004719885 0x294080431c65 0x1461882b49ca0 WTree3.empty WTree3.empty))) (WTree3.node 34202816574 0x1273010509043 0xe93200221423 0x1461882b49ca0 (WTree3.node 34202570910 0x1273010520462 0xe93200221423 0x1461882b49ca0 (WTree3.node 34202556051 0x1214004321ca6 0x294080729066 0x1461882b49ca0 (WTree3.node 34202555811 0x1204044719885 0x653248011d01 0x1245a82839460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34202571143 0x1273010520462 0xe93200309482 0x1461882b49ca0 WTree3.empty WTree3.empty)) (WTree3.node 34202816683 0x1204082719885 0x683a480118a1 0x1245a82839460 (WTree3.node 34202816669 0x12040827190c5 0x683a480118a1 0x1245a82839460 WTree3.empty WTree3.empty) (WTree3.node 34202816711 0x1214004730ca4 0x294080519cc4 0x1461882b49ca0 WTree3.empty WTree3.empty)))) (WTree3.node 34207240251 0x1273010128883 0xe93200518824 0x1461882b49ca0 (WTree3.node 34203062471 0x1214004730ca4 0x294080538c86 0x1461882b49ca0 (WTree3.node 34203062429 0xc901d0508883 0x12428c0640827 0x471902b520c0 (WTree3.node 34203062334 0x1221802821ca6 0x290204431c65 0x1045242b39460 (WTree3.node 34202817047 0x1201a022390c5 0x484802519cc4 0xe4314285a860 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34203062443 0xc901d0509043 0x12428c0640827 0x471902b520c0 WTree3.empty WTree3.empty)) (WTree3.node 34206748827 0x1273010111464 0xe93200518824 0x1461882b49ca0 (WTree3.node 34203062807 0x1201a02221ca6 0x484802519cc4 0xe4314285a860 (WTree3.node 34203062567 0x1214004719885 0x294080538c86 0x1461882b49ca0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34206748951 0x1203202711464 0x484802519cc4 0xe4314285a860 WTree3.empty WTree3.empty))) (WTree3.node 34210942357 0x12041cc129043 0x6549880120e1 0x14522c2941860 (WTree3.node 34210942166 0x121020e219885 0xe93010221423 0x1462142b49c60 (WTree3.node 34210942138 0x12300444414e6 0x694004431c25 0xa72182b52060 (WTree3.node 34207240279 0x1203202728883 0x484802519cc4 0xe4314285a860 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34210942262 0x121020e230ca4 0xe93010221423 0x1462142b49c60 WTree3.empty WTree3.empty)) (WTree3.node 34210942611 0x1200a0e628883 0x106480e518824 0x1462142b49c60 (WTree3.node 34210942371 0x12041cc128883 0x6549880120e1 0x14522c2941860 WTree3.empty WTree3.empty) (WTree3.node 34210957470 0x12101d0219885 0x291010620ce5 0x1462142b49c60 WTree3.empty WTree3.empty))))) (WTree3.node 34211464254 0x12240023390c5 0xe9020c4104a3 0x1462902b49c60 (WTree3.node 34211433699 0x126020e509043 0x6941c80114c1 0xaa22c263a460 (WTree3.node 34211203367 0x121020e230ca4 0xe93010309482 0x1462142b49c60 (WTree3.node 34211203243 0x12101d0230ca4 0x6929100118e1 0xaa22c263a460 (WTree3.node 34211203229 0x12101d0231464 0x6929100118e1 0xaa22c263a460 (WTree3.node 34211203134 0x12101d0230ca4 0x291010620ce5 0x1462142b49c60 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34211203271 0x121020e219885 0xe93010309482 0x1462142b49c60 WTree3.empty WTree3.empty)) (WTree3.node 34211433657 0x121020e2190c5 0xe93010328824 0x1462142b49c60 (WTree3.node 34211433590 0x126020e509043 0xe9400c221423 0x1462142b49c60 (WTree3.node 34211203607 0x12040c4121ca6 0xe14a00430865 0x47320235a8a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34211433685 0x126020e508883 0x6941c80114c1 0xaa22c263a460 WTree3.empty WTree3.empty))) (WTree3.node 34211449003 0x126020e509043 0x6941c80118a1 0xaa22c263a460 (WTree3.node 34211448894 0x126020e509043 0xe9400c4104a3 0x1462142b49c60 (WTree3.node 34211434035 0x1200a0e611464 0x106480e518824 0x1462142b49c60 (WTree3.node 34211433781 0x121020e231464 0xe93010328824 0x1462142b49c60 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34211448989 0x126020e508883 0x6941c80118a1 0xaa22c263a460 WTree3.empty WTree3.empty)) (WTree3.node 34211449127 0x121020e230ca4 0xe93010328444 0x1462142b49c60 (WTree3.node 34211449031 0x121020e219885 0xe93010328444 0x1462142b49c60 WTree3.empty WTree3.empty) (WTree3.node 34211449367 0x12040c41390c5 0xe14a00430865 0x47320235a8a0 WTree3.empty WTree3.empty)))) (WTree3.node 34211940414 0x1230044821ca6 0xe9400c4104a3 0x10a2242b39460 (WTree3.node 34211464727 0x12020c41414e6 0x2348046410a7 0xe5310285a860 (WTree3.node 34211464391 0x12041cc111464 0x6148046220e5 0xa9510265a060 (WTree3.node 34211464363 0x126020e509043 0x693a080118a1 0x1274102a59860 (WTree3.node 34211464349 0x126020e508883 0x693a080118a1 0x1274102a59860 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34211464487 0x12041cc128883 0x6148046220e5 0xa9510265a060 WTree3.empty WTree3.empty)) (WTree3.node 34211694695 0x12101d0230ca4 0x291010519cc4 0x1462142b49c60 (WTree3.node 34211694653 0x12101d0231464 0x2910105198e4 0x1462142b49c60 (WTree3.node 34211479695 0x2900c48390c5 0x12118806410a7 0x14532c2939040 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34211725359 0x2900c4821ca6 0x12118806410a7 0x14532c2939040 WTree3.empty WTree3.empty))) (WTree3.node 34211940887 0x105480e620462 0x12018826410a7 0xe5218285a860 (WTree3.node 34211940551 0x12041cc111464 0x284880538c86 0x14230c2b49ca0 (WTree3.node 34211940523 0x1024802719885 0x12520c0640827 0x4438c2b520c0 (WTree3.node 34211940509 0x10248027190c5 0x12520c0640827 0x4438c2b520c0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34211940647 0x12041cc128883 0x284880538c86 0x14230c2b49ca0 WTree3.empty WTree3.empty)) (WTree3.node 34215135511 0x1204086121ca6 0xe14a00430865 0x47320235a8a0 (WTree3.node 34215135387 0x1204082321ca6 0x284804729066 0x1462142b49c60 WTree3.empty WTree3.empty) (WTree3.node 34215626811 0x12040823390c5 0x284804729066 0x1462142b49c60 WTree3.empty WTree3.empty)))))) (WTree3.node 34278034742 0x1203a0c128883 0x106480e221423 0x1452182b49c60 (WTree3.node 34265731607 0x12040c2221ca6 0xe14810430865 0xe4298285a860 (WTree3.node 34265470371 0x120404e230ca4 0x653248011d01 0x1245a82839460 (WTree3.node 34261292694 0x1210204321ca6 0x291200620ce5 0x14610c2b49ca0 (WTree3.node 34216118359 0x102480e119885 0x12018826410a7 0xe5218285a860 (WTree3.node 34216118331 0x2900c44414e6 0x1263a00518824 0x14230c2b49ca0 (WTree3.node 34215657503 0xa901cc820462 0x1213a00430865 0x10a4ac2729040 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34261292454 0xe90202611464 0x1211100640ca7 0x471902b520c0 WTree3.empty WTree3.empty)) (WTree3.node 34265470262 0x1210204719885 0x291200620ce5 0x14610c2b49ca0 (WTree3.node 34265470166 0x1210204730ca4 0x291200620ce5 0x14610c2b49ca0 (WTree3.node 34265470138 0x12200c24414e6 0x694080431c25 0x471902b520c0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34265470357 0x120404e231464 0x653248011d01 0x1245a82839460 WTree3.empty WTree3.empty))) (WTree3.node 34265731229 0xc93810508883 0x1241940640827 0x4720c2b520c0 (WTree3.node 34265485703 0x12200c28390c5 0x294004519cc4 0x1044a82b39460 (WTree3.node 34265485470 0x12200c28390c5 0x294004431c65 0x1044a82b39460 (WTree3.node 34265470611 0x127020c520462 0xc9400e518824 0x1044a82b39460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34265731134 0x12200c2821ca6 0x294004431c65 0x1044a82b39460 WTree3.empty WTree3.empty)) (WTree3.node 34265731271 0x1210204730ca4 0x291200538c86 0x14610c2b49ca0 (WTree3.node 34265731243 0xc93810509043 0x1241940640827 0x4720c2b520c0 WTree3.empty WTree3.empty) (WTree3.node 34265731367 0x1210204719885 0x291200538c86 0x14610c2b49ca0 WTree3.empty WTree3.empty)))) (WTree3.node 34269909191 0x127020c111464 0xc9400e328444 0x1444a02b39460 (WTree3.node 34269648291 0x1203a02611464 0x662a48011d01 0x1445942941860 (WTree3.node 34269648182 0x1214004719885 0x4900c253a086 0x1442982b49c60 (WTree3.node 34269648086 0x1214004730ca4 0x4900c253a086 0x1442982b49c60 (WTree3.node 34269648058 0x12118044414e6 0xe94080620c25 0x4720c2b520c0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34269648277 0x1203a02610ca4 0x662a48011d01 0x1445942941860 WTree3.empty WTree3.empty)) (WTree3.node 34269909149 0x1201202339885 0x6849c80118a1 0x12452c2839460 (WTree3.node 34269909054 0x1270190128883 0xe94180221423 0x14610c2b49ca0 (WTree3.node 34269648531 0x1210204321ca6 0x2912003298e4 0x14610c2b49ca0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34269909163 0x12012023390c5 0x6849c80118a1 0x12452c2839460 WTree3.empty WTree3.empty))) (WTree3.node 34274086971 0x1270190128883 0xe94180518824 0x14610c2b49ca0 (WTree3.node 34273841307 0x1270190111464 0xe94180518824 0x14610c2b49ca0 (WTree3.node 34269909527 0x12301041414e6 0x4908c06220e5 0x463a0235a8a0 (WTree3.node 34269909287 0x127020c128883 0xc9400e328444 0x1444a02b39460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34273841431 0x1204182711464 0xe14810430865 0xe4298285a860 WTree3.empty WTree3.empty)) (WTree3.node 34278034618 0x12308044414e6 0xe94080620c25 0x4440c2b514e0 (WTree3.node 34274086999 0x1204182728883 0xe14810430865 0xe4298285a860 WTree3.empty WTree3.empty) (WTree3.node 34278034646 0x1203a0c111464 0x106480e221423 0x1452182b49c60 WTree3.empty WTree3.empty))))) (WTree3.node 34278311069 0x1220202339885 0x693a080118a1 0x1274102a59860 (WTree3.node 34278280501 0x1203a0c129043 0xc8480e328824 0xa9228265a060 (WTree3.node 34278065543 0x126400e520462 0xe9020c328444 0x1462902b49c60 (WTree3.node 34278035091 0x1200a04321ca6 0x106480e518824 0x1462142b49c60 (WTree3.node 34278034851 0x121400e230ca4 0x654a080118e1 0x1252202a59c60 (WTree3.node 34278034837 0x121400e231464 0x654a080118e1 0x1252202a59c60 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34278065310 0x126400e520462 0xe9020c4104a3 0x1462902b49c60 WTree3.empty WTree3.empty)) (WTree3.node 34278280405 0x1220202339885 0x6941c80114c1 0xaa22c263a460 (WTree3.node 34278280377 0x1203a0c110ca4 0xc8480e328824 0xa9228265a060 (WTree3.node 34278280310 0x12202023390c5 0xe9400c221423 0x1462142b49c60 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34278280419 0x12202023390c5 0x6941c80114c1 0xaa22c263a460 WTree3.empty WTree3.empty))) (WTree3.node 34278295751 0x1203a0c111464 0xc8480e328444 0xa9228265a060 (WTree3.node 34278295709 0x1220202339885 0x6941c80118a1 0xaa22c263a460 (WTree3.node 34278295614 0x12202023390c5 0xe9400c4104a3 0x1462142b49c60 (WTree3.node 34278280755 0x1200a043390c5 0x106480e518824 0x1462142b49c60 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34278295723 0x12202023390c5 0x6941c80118a1 0xaa22c263a460 WTree3.empty WTree3.empty)) (WTree3.node 34278296087 0x12019041414e6 0x106480e309482 0xe5218285a860 (WTree3.node 34278295847 0x1203a0c128883 0xc8480e328444 0xa9228265a060 WTree3.empty WTree3.empty) (WTree3.node 34278310974 0x126400e509043 0xe9020c4104a3 0x1462902b49c60 WTree3.empty WTree3.empty)))) (WTree3.node 34278556967 0x1270202611464 0xe93010328444 0x1462902b49c60 (WTree3.node 34278326415 0x1220202321ca6 0x291200538c86 0x14531c2b49040 (WTree3.node 34278311207 0x1270202611464 0xe93010309482 0x1462902b49c60 (WTree3.node 34278311111 0x1270202628883 0xe93010309482 0x1462902b49c60 (WTree3.node 34278311083 0x12202023390c5 0x693a080118a1 0x1274102a59860 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34278311447 0x1201a041390c5 0xe14240430865 0x47418235a8a0 WTree3.empty WTree3.empty)) (WTree3.node 34278556843 0x1213810230ca4 0x6921500118e1 0xaa590263a460 (WTree3.node 34278556829 0x1213810231464 0x6921500118e1 0xaa590263a460 (WTree3.node 34278556734 0x1213810230ca4 0x290090620ce5 0x1462902b49c60 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34278556871 0x1270202628883 0xe93010328444 0x1462902b49c60 WTree3.empty WTree3.empty))) (WTree3.node 34279048254 0x1230804821ca6 0x290204431c65 0xaa4902b32060 (WTree3.node 34278802535 0x126400e509043 0xe9020c309482 0x1462902b49c60 (WTree3.node 34278802493 0x126400e508883 0xe9020c3090a2 0x1462902b49c60 (WTree3.node 34278557207 0x1201a04121ca6 0xe14240430865 0x47418235a8a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34278817839 0x12202023390c5 0x291200519cc4 0x14531c2b49040 WTree3.empty WTree3.empty)) (WTree3.node 34279048363 0x1230804821ca6 0x10448c0538826 0x4838c2b51880 (WTree3.node 34279048349 0x12308048214e6 0x10448c0538826 0x4838c2b51880 WTree3.empty WTree3.empty) (WTree3.node 34279048391 0x1203a0c111464 0x106480e328444 0x1453102b49c60 WTree3.empty WTree3.empty)))))))) (WTree3.node 68419126503 0x1091002719885 0x1220050519cc4 0xa73102b52060 (WTree3.node 68289104093 0x12009d0610ca4 0xe34a00620825 0xc72a02b50880 (WTree3.node 68217818982 0xc74a00509043 0x1200990411ca3 0xca29c225a480 (WTree3.node 34286666811 0x12012023390c5 0x101480e2214c3 0x1462902b49c60 (WTree3.node 34282504223 0x1203890119885 0xe14a00430865 0x10a4ac2729040 (WTree3.node 34282227991 0x120408e130ca4 0xe14a00430865 0x47320235a8a0 (WTree3.node 34282212659 0x1200a04719885 0x106480e518824 0x1462142b49c60 (WTree3.node 34282212563 0x1200a04730ca4 0x106480e518824 0x1462142b49c60 (WTree3.node 34279048727 0x1230202221ca6 0xe90810430865 0xe5310285a860 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34282227867 0x1220202321ca6 0xe9400c1190a2 0x1462142b49c60 WTree3.empty WTree3.empty)) (WTree3.node 34282473531 0x12202023390c5 0xe9400c1190a2 0x1462142b49c60 (WTree3.node 34282243351 0x126020a720462 0x6908046220e5 0xe5310285a860 (WTree3.node 34282243227 0x1201202730ca4 0x101480e2214c3 0x1462902b49c60 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34282473559 0x120408e119885 0xe14a00430865 0x47320235a8a0 WTree3.empty WTree3.empty))) (WTree3.node 34283226199 0x1260202728883 0xe90810430865 0xe5310285a860 (WTree3.node 34282749983 0x1203890130ca4 0xe14a00430865 0x10a4ac2729040 (WTree3.node 34282734679 0x126020a709043 0x6908046220e5 0xe5310285a860 (WTree3.node 34282734651 0x1201202719885 0x101480e2214c3 0x1462902b49c60 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34283226171 0x1220202719885 0x490806831487 0x1453102b49c60 WTree3.empty WTree3.empty)) (WTree3.node 34286421147 0x1201202321ca6 0x101480e2214c3 0x1462902b49c60 (WTree3.node 34283241503 0x12201c2819885 0x293a004118a3 0x1484ac2729040 WTree3.empty WTree3.empty) (WTree3.node 34286421271 0x1201206121ca6 0xe14240430865 0x47418235a8a0 WTree3.empty WTree3.empty)))) (WTree3.node 34345142423 0x120418e111464 0xe14a00430865 0x47320235a8a0 (WTree3.node 34328384694 0xa9320e020462 0x1273010221423 0x1245a82839460 (WTree3.node 34287404091 0x2918044414e6 0x12641c0518824 0x1421982b49ca0 (WTree3.node 34286682143 0xa9380c820462 0x12141c0430865 0x10a5a42729040 (WTree3.node 34286666839 0x12012061390c5 0xe14240430865 0x47418235a8a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34287404119 0x274804830ca4 0x12010c26410a7 0xe5310285a860 WTree3.empty WTree3.empty)) (WTree3.node 34337001527 0x1204082719885 0xe14810430865 0xe4298285a860 (WTree3.node 34336755863 0x1204082730ca4 0xe14810430865 0xe4298285a860 (WTree3.node 34332577943 0x1204082321ca6 0xe14810430865 0xe4298285a860 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34345127091 0x12310024414e6 0xe90050620c45 0xa72182b52060 WTree3.empty WTree3.empty))) (WTree3.node 68217818604 0x1201050419ca6 0x1074880430c25 0x1462ac2911c80 (WTree3.node 34345649207 0x120320e128883 0xe14240430865 0x47418235a8a0 (WTree3.node 34345388087 0x120418e128883 0xe14a00430865 0x47320235a8a0 (WTree3.node 34345157783 0x120320e111464 0xe14240430865 0x47418235a8a0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 34346140727 0x1230082821ca6 0xe90810430865 0xa7310285a860 WTree3.empty WTree3.empty)) (WTree3.node 68217818858 0x1201050719885 0x1044804728c26 0xc521c2b52060 (WTree3.node 68217818844 0x12010507190c5 0x1044804728c26 0xc521c2b52060 WTree3.empty WTree3.empty) (WTree3.node 68217818940 0xc74a00508883 0x12009904114e3 0xca29c225a480 WTree3.empty WTree3.empty))))) (WTree3.node 68284926190 0x4940023390c5 0x1280046538886 0xa72182b52060 (WTree3.node 68218095309 0x1200890419ca6 0xe81a40620825 0xca394225a480 (WTree3.node 68218064741 0x12008888194e6 0x2248c0641487 0xca29c225a480 (WTree3.node 68218064508 0x12100907190c5 0x1093804430c25 0xca214275a460 (WTree3.node 68217819077 0x1201050419ca6 0x884940309cc2 0xc72ac2242880 (WTree3.node 68217819049 0x12010504194e6 0x884940309cc2 0xc72ac2242880 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68218064617 0x12100904194e6 0x1093806430825 0xca214275a460 WTree3.empty WTree3.empty)) (WTree3.node 68218080045 0xe84880608ca4 0x12010505198e4 0xca29c225a480 (WTree3.node 68218079949 0x1210090419ca6 0x1093806430445 0xca214275a460 (WTree3.node 68218079854 0x1210090719885 0x1093804430465 0xca214275a460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68218095214 0x109004e611464 0x121400c411ca3 0xa9510265a060 WTree3.empty WTree3.empty))) (WTree3.node 68284911289 0x1200886839885 0x2248c0641487 0xca29c225a480 (WTree3.node 68284911077 0x1204044638ca4 0xe8480c328824 0xca214275a460 (WTree3.node 68284910844 0x494002339885 0x1280046539046 0xa72182b52060 (WTree3.node 68218095405 0x12801ca430462 0x294004539066 0xca290275a460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68284911222 0x12040443390c5 0xe8480c221423 0xca214275a460 WTree3.empty WTree3.empty)) (WTree3.node 68284911331 0x1283802230ca4 0xa90048640c47 0xa72182b52060 (WTree3.node 68284911317 0x1283802231464 0xa90048640c47 0xa72182b52060 WTree3.empty WTree3.empty) (WTree3.node 68284911413 0x12008868214e6 0x2248c0641487 0xca29c225a480 WTree3.empty WTree3.empty)))) (WTree3.node 68284941981 0x12801cc508883 0xa90808640867 0xa73102b52060 (WTree3.node 68284926663 0x12008868390c5 0x2248c06410a7 0xca29c225a480 (WTree3.node 68284926621 0x1283802231464 0xa90048640867 0xa72182b52060 (WTree3.node 68284926526 0x12040443390c5 0xe8480c4104a3 0xca214275a460 (WTree3.node 68284926381 0x1210090638ca4 0x1093802430c45 0xca214275a460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68284926635 0x1283802230ca4 0xa90048640867 0xa72182b52060 WTree3.empty WTree3.empty)) (WTree3.node 68284941741 0x12801cc428462 0x294004539066 0xca290275a460 (WTree3.node 68284941550 0xc9020e509043 0x1280806538886 0xa73102b52060 (WTree3.node 68284926759 0x1200886821ca6 0x2248c06410a7 0xca29c225a480 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68284941886 0x12801cc509043 0x294004431c65 0xca290275a460 WTree3.empty WTree3.empty))) (WTree3.node 68285172285 0x12100907190c5 0x1093802430c45 0xca214275a460 (WTree3.node 68284942119 0x1200886821ca6 0x2348806220e5 0x1285142259c80 (WTree3.node 68284942023 0x12008868390c5 0x2348806220e5 0x1285142259c80 (WTree3.node 68284941995 0x12801cc509043 0xa90808640867 0xa73102b52060 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68285171949 0x1210090419ca6 0x1093802430c45 0xca214275a460 WTree3.empty WTree3.empty)) (WTree3.node 68285202991 0x109004e611464 0x1224040519cc4 0x14532c2939040 (WTree3.node 68285172327 0x1210090719885 0x1093802430865 0xca214275a460 WTree3.empty WTree3.empty) (WTree3.node 68289103998 0x109018e509043 0x12641c0221423 0x1462ac2938880 WTree3.empty WTree3.empty)))))) (WTree3.node 68355689955 0x128380c128883 0xa90048640c47 0xa72182b52060 (WTree3.node 68351773341 0x128380c508883 0xa90048640867 0xa72182b52060 (WTree3.node 68351757797 0x120404e311885 0xe8480c328824 0xca214275a460 (WTree3.node 68289104471 0x12040462390c5 0xc54a0e201061 0x14522c2931c60 (WTree3.node 68289104231 0x12100903390c5 0x1093802430865 0xca214275a460 (WTree3.node 68289104189 0x1210090339885 0x1093802430c45 0xca214275a460 (WTree3.node 68289104107 0x12009d0611464 0xe34a00620825 0xc72a02b50880 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68289104443 0x12040443390c5 0xe8480c1190a2 0xca214275a460 WTree3.empty WTree3.empty)) (WTree3.node 68289135135 0x1202990709043 0x4348406410a7 0x10a4ac2729040 (WTree3.node 68289134895 0x109004e230ca4 0x1224040519cc4 0x14532c2939040 (WTree3.node 68289134799 0x109004e219885 0x1224040519cc4 0x14532c2939040 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68351757564 0xc9400e508883 0x1280046539046 0xa72182b52060 WTree3.empty WTree3.empty))) (WTree3.node 68351758133 0x12010468214e6 0x284880539066 0xc72ac2252080 (WTree3.node 68351758037 0x128380c508883 0xa90048640c47 0xa72182b52060 (WTree3.node 68351758009 0x1201046839885 0x284880539066 0xc72ac2252080 (WTree3.node 68351757942 0x120404e611464 0xe8480c221423 0xca214275a460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68351758051 0x128380c509043 0xa90048640c47 0xa72182b52060 WTree3.empty WTree3.empty)) (WTree3.node 68351773101 0x120404e530883 0xe8480c3090a2 0xca214275a460 (WTree3.node 68351772910 0xc9400e509043 0x1280046538886 0xa72182b52060 WTree3.empty WTree3.empty) (WTree3.node 68351773246 0x120404e611464 0xe8480c4104a3 0xca214275a460 WTree3.empty WTree3.empty)))) (WTree3.node 68352034599 0x1201046821ca6 0x221a406220e5 0xca394225a480 (WTree3.node 68352034221 0x12801c2311885 0x294004539066 0xca290275a460 (WTree3.node 68351773479 0x1201046821ca6 0x284880538c86 0xc72ac2252080 (WTree3.node 68351773383 0x12010468390c5 0x284880538c86 0xc72ac2252080 (WTree3.node 68351773355 0x128380c509043 0xa90048640867 0xa72182b52060 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68352034030 0xe90a00611464 0x1280046538886 0x441a02b514e0 WTree3.empty WTree3.empty)) (WTree3.node 68352034475 0x109080e611464 0x1250102830c47 0xa73102b52060 (WTree3.node 68352034461 0x109080e610ca4 0x1250102830c47 0xa73102b52060 (WTree3.node 68352034366 0xe9020c509043 0x128380c4104a3 0xca290275a460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68352034503 0x12010468390c5 0x221a406220e5 0xca394225a480 WTree3.empty WTree3.empty))) (WTree3.node 68355689722 0x1203990509043 0xe84804620c25 0xa72182b52060 (WTree3.node 68352280167 0x12801c2230ca4 0x294004538c86 0xca290275a460 (WTree3.node 68352280125 0x12801c2231464 0x294004539066 0xca290275a460 (WTree3.node 68352279789 0x12801c2530883 0x294004539066 0xca290275a460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68352295471 0x12801c2230ca4 0x294080538c86 0x12552c2831040 WTree3.empty WTree3.empty)) (WTree3.node 68355689913 0x120404e2190c5 0xe8480c328824 0xca214275a460 (WTree3.node 68355689846 0x120404e230ca4 0xe8480c221423 0xca214275a460 WTree3.empty WTree3.empty) (WTree3.node 68355689941 0x128380c129043 0xa90048640c47 0xa72182b52060 WTree3.empty WTree3.empty))))) (WTree3.node 68356227615 0x1200990711464 0xc541d2201061 0x14659c2929040 (WTree3.node 68356211838 0x1203850230ca4 0xe64a00221423 0x1484942b38880 (WTree3.node 68355950827 0x4902023390c5 0x12341c0620825 0xe62a02b50880 (WTree3.node 68355950718 0x4902023390c5 0x1263a00221423 0xc72ac2a40880 (WTree3.node 68355690291 0x120404e230ca4 0xe8480c518824 0xca214275a460 (WTree3.node 68355690195 0x120404e219885 0xe8480c518824 0xca214275a460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68355950813 0x490202339885 0x12341c0620825 0xe62a02b50880 WTree3.empty WTree3.empty)) (WTree3.node 68355951163 0x120404e611464 0xe8480c1190a2 0xca214275a460 (WTree3.node 68355950951 0x120404e230ca4 0xe8480c309482 0xca214275a460 (WTree3.node 68355950909 0x120404e231464 0xe8480c3090a2 0xca214275a460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68355951191 0x120088e819885 0xe54990201061 0xa622c2a3a060 WTree3.empty WTree3.empty))) (WTree3.node 68356212283 0xe9020c509043 0x128380c1190a2 0xca290275a460 (WTree3.node 68356212029 0x12801c2610ca4 0x294004539066 0xca290275a460 (WTree3.node 68356211947 0x1203850230ca4 0xe34240620825 0xc74142b50880 (WTree3.node 68356211933 0x1203850231464 0xe34240620825 0xc74142b50880 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68356212071 0x12801c2611464 0x294004538c86 0xca290275a460 WTree3.empty WTree3.empty)) (WTree3.node 68356227279 0x12801c2628883 0x294080538c86 0x12552c2831040 (WTree3.node 68356212311 0x12040462390c5 0xc5424e201061 0xaa590264a060 WTree3.empty WTree3.empty) (WTree3.node 68356227375 0x12801c2611464 0x294080538c86 0x12552c2831040 WTree3.empty WTree3.empty)))) (WTree3.node 68360159535 0x12010503390c5 0x430a406220e5 0x1453242b41040 (WTree3.node 68360144189 0xe9020c129043 0x128380c3090a2 0xca290275a460 (WTree3.node 68360144093 0x1203850610ca4 0xe34240620825 0xc74142b50880 (WTree3.node 68360143998 0x1203850611464 0xe64a00221423 0x1484942b38880 (WTree3.node 68356472943 0xc9400e509043 0x12831c0328444 0x1455a42831040 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68360144107 0x1203850611464 0xe34240620825 0xc74142b50880 WTree3.empty WTree3.empty)) (WTree3.node 68360144471 0x120404c711464 0xc5424e201061 0xaa590264a060 (WTree3.node 68360144443 0x12801c2230ca4 0x294004729066 0xca290275a460 (WTree3.node 68360144231 0xe9020c128883 0x128380c309482 0xca290275a460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68360159439 0x1201050321ca6 0x430a406220e5 0x1453242b41040 WTree3.empty WTree3.empty))) (WTree3.node 68418865341 0x10900827190c5 0x12208105198e4 0xa72182b52060 (WTree3.node 68418604469 0x12008868214e6 0xe64810328824 0xa72182b52060 (WTree3.node 68418604278 0x1231002821ca6 0x109004e329844 0xa72182b52060 (WTree3.node 68360159775 0x1203150709043 0x430a406410a7 0x10a5a42729040 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68418604723 0x12800443390c5 0xc9400e518824 0xa72182b52060 WTree3.empty WTree3.empty)) (WTree3.node 68418865719 0x120404e611464 0xc54a0e201061 0x14522c2931c60 (WTree3.node 68418865383 0x1090082719885 0x1220810519cc4 0xa72182b52060 WTree3.empty WTree3.empty) (WTree3.node 68419126461 0x10910027190c5 0x12200505198e4 0xa73102b52060 WTree3.empty WTree3.empty))))))) (WTree3.node 68494344495 0x1203a02611464 0x2312406220e5 0x1492a02b39040 (WTree3.node 68489890205 0x12041c2610ca4 0x8848c0538826 0x433902b520c0 (WTree3.node 68485958061 0x12041c2311885 0xe8480c3090a2 0x1482242b39460 (WTree3.node 68427251775 0x12009d0230ca4 0xc541d2201061 0x14659c2929040 (WTree3.node 68422797623 0x120404e230ca4 0xc54a0e201061 0x14522c2931c60 (WTree3.node 68422797499 0x120418e509043 0xc74a00518824 0x4730c2b520a0 (WTree3.node 68419141807 0x1201844821ca6 0x224a00519cc4 0xe53202b51040 (WTree3.node 68419126839 0x12040443390c5 0xc5424e201061 0xaa590264a060 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68422797527 0x120404e219885 0xc54a0e201061 0x14522c2931c60 WTree3.empty WTree3.empty)) (WTree3.node 68426990807 0x1204044730ca4 0xc5424e201061 0xaa590264a060 (WTree3.node 68426990779 0x120320e509043 0xc74a00518824 0x441a02b514e0 (WTree3.node 68423319615 0x12009d0611464 0xc541d2201061 0x14659c2929040 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68426990903 0x1204044719885 0xc5424e201061 0xaa590264a060 WTree3.empty WTree3.empty))) (WTree3.node 68485697334 0x1220046821ca6 0x294080431c65 0xc72ac2242880 (WTree3.node 68485697210 0x1263a00128883 0x2901902214e3 0x433902b520c0 (WTree3.node 68485696998 0x4900503390c5 0x1274080430465 0x433902b520c0 (WTree3.node 68485696956 0x490050339885 0x1274080430c25 0x433902b520c0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68485697238 0x12200468390c5 0x294080431c65 0xc72ac2242880 WTree3.empty WTree3.empty)) (WTree3.node 68485697443 0x1220046821ca6 0x89180a640827 0xc521c2b52060 (WTree3.node 68485697429 0x12200468214e6 0x89180a640827 0xc521c2b52060 WTree3.empty WTree3.empty) (WTree3.node 68485957870 0x12110c0821ca6 0x290088640ca7 0x433902b520c0 WTree3.empty WTree3.empty)))) (WTree3.node 68486219435 0x1203a02230ca4 0x884806538446 0xc53902b52060 (WTree3.node 68485958439 0x1220046821ca6 0x2312406220e5 0x14b2a42241880 (WTree3.node 68485958315 0x12041c2230ca4 0x8848c0538826 0x433902b520c0 (WTree3.node 68485958301 0x12041c2231464 0x8848c0538826 0x433902b520c0 (WTree3.node 68485958206 0x12041c2230ca4 0xe8480c4104a3 0x1482242b39460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68485958343 0x12200468390c5 0x2312406220e5 0x14b2a42241880 WTree3.empty WTree3.empty)) (WTree3.node 68486219326 0x128080e611464 0x290204431c65 0xaa490265a060 (WTree3.node 68486219181 0x12041c2311885 0x414806641487 0xaa490265a060 (WTree3.node 68486218990 0xe90810611464 0x121020c411ca3 0xc53902b52060 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68486219421 0x1203a02231464 0x884806538446 0xc53902b52060 WTree3.empty WTree3.empty))) (WTree3.node 68486465127 0x12041c2230ca4 0x4148066410a7 0xaa490265a060 (WTree3.node 68486464749 0x12041c2530883 0x414806641487 0xaa490265a060 (WTree3.node 68486219559 0x1220046821ca6 0x294080538c86 0x12a4142259c80 (WTree3.node 68486219463 0x12200468390c5 0x294080538c86 0x12a4142259c80 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68486465085 0x12041c2231464 0x414806641487 0xaa490265a060 WTree3.empty WTree3.empty)) (WTree3.node 68489890014 0x12041c2628883 0xe8480c4104a3 0x1482242b39460 (WTree3.node 68486480431 0x12041c2230ca4 0x2248c06410a7 0x1462ac2939040 WTree3.empty WTree3.empty) (WTree3.node 68489890110 0x12041c2611464 0xe8480c4104a3 0x1482242b39460 WTree3.empty WTree3.empty))))) (WTree3.node 68490412239 0x12041c2628883 0x2248c06410a7 0x1462ac2939040 (WTree3.node 68490136123 0x12041c2230ca4 0xe8480c1190a2 0x1482242b39460 (WTree3.node 68490135678 0xe90050611464 0x1273200221423 0xc72ac2a40880 (WTree3.node 68489890459 0x12041c2219885 0xe8480c1190a2 0x1482242b39460 (WTree3.node 68489890247 0x12041c2628883 0xe8480c328444 0x1482242b39460 (WTree3.node 68489890219 0x12041c2611464 0x8848c0538826 0x433902b520c0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68489890583 0x120088e830ca4 0x2348046220e5 0xa621c285a860 WTree3.empty WTree3.empty)) (WTree3.node 68490135869 0x12041c2610ca4 0xe8480c3090a2 0x1482242b39460 (WTree3.node 68490135787 0xe90050611464 0x1241a00728826 0xc72a02b50880 (WTree3.node 68490135773 0xe90050610ca4 0x1241a00728826 0xc72a02b50880 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68490135911 0x12041c2611464 0xe8480c309482 0x1482242b39460 WTree3.empty WTree3.empty))) (WTree3.node 68490396989 0x12041c2610ca4 0x414806641487 0xaa490265a060 (WTree3.node 68490396893 0xe93010129043 0x1251900830827 0xc74142b50880 (WTree3.node 68490396798 0x1270190509043 0x10931c0221423 0x1484942b38880 (WTree3.node 68490136151 0x120088e819885 0x2348046220e5 0xa621c285a860 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68490396907 0xe93010128883 0x1251900830827 0xc74142b50880 WTree3.empty WTree3.empty)) (WTree3.node 68490397243 0x128080e611464 0x290204729066 0xaa490265a060 (WTree3.node 68490397031 0x12041c2611464 0x4148066410a7 0xaa490265a060 WTree3.empty WTree3.empty) (WTree3.node 68490397271 0x10901ca609043 0x1270810430865 0xe5310285a860 WTree3.empty WTree3.empty)))) (WTree3.node 68494083863 0x10901c4119885 0x1270810430865 0xe5310285a860 (WTree3.node 68494083390 0x128080e230ca4 0x290204431c65 0xaa490265a060 (WTree3.node 68490657903 0xe90050611464 0x1273200328444 0xc72ac2a41040 (WTree3.node 68490412575 0x128014e609043 0x2918806410a7 0x10a4ac2729040 (WTree3.node 68490412335 0x12041c2611464 0x2248c06410a7 0x1462ac2939040 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68494083294 0x128080e219885 0x290204431c65 0xaa490265a060 WTree3.empty WTree3.empty)) (WTree3.node 68494083527 0x128080e219885 0x290204519cc4 0xaa490265a060 (WTree3.node 68494083499 0x1203a02611464 0x884806538446 0xc53902b52060 (WTree3.node 68494083485 0x1203a02610ca4 0x884806538446 0xc53902b52060 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68494083739 0x12041c2219885 0x414806831487 0xaa490265a060 WTree3.empty WTree3.empty))) (WTree3.node 68494329191 0x128080e230ca4 0x290204538c86 0xaa490265a060 (WTree3.node 68494329067 0xe93010509043 0x1251900830827 0xc74142b50880 (WTree3.node 68494329053 0xe93010508883 0x1251900830827 0xc74142b50880 (WTree3.node 68494328958 0x1270190128883 0x10931c0221423 0x1484942b38880 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68494329149 0x128080e231464 0x290204539066 0xaa490265a060 WTree3.empty WTree3.empty)) (WTree3.node 68494329431 0x10901c4130ca4 0x1270810430865 0xe5310285a860 (WTree3.node 68494329403 0x12041c2230ca4 0x414806831487 0xaa490265a060 WTree3.empty WTree3.empty) (WTree3.node 68494344399 0x1203a02628883 0x2312406220e5 0x1492a02b39040 WTree3.empty WTree3.empty)))))) (WTree3.node 68556982583 0x12041c2611464 0x4348026220e5 0xe5218285a860 (WTree3.node 68502193469 0x4900468214e6 0x127400c3090a2 0xc5510275a460 (WTree3.node 68498261211 0x12041c2628883 0x414806831487 0xaa490265a060 (WTree3.node 68494574909 0x1203a02610ca4 0x414806641487 0x1484902b39460 (WTree3.node 68494574813 0xe90810610ca4 0x12440c0728826 0xc74142b50880 (WTree3.node 68494574718 0xe90810611464 0x1274180221423 0xc75942a40880 (WTree3.node 68494344735 0x1230204121ca6 0x291200538c86 0x10952c2729040 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68494574827 0xe90810611464 0x12440c0728826 0xc74142b50880 WTree3.empty WTree3.empty)) (WTree3.node 68494575191 0x120104e819885 0x106480e328444 0xa6390285a860 (WTree3.node 68494575163 0x1203a02230ca4 0x414806831487 0x1484902b39460 (WTree3.node 68494574951 0x1203a02611464 0x4148066410a7 0x1484902b39460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68494835823 0x1270190128883 0x10931c0328444 0x1484942b39040 WTree3.empty WTree3.empty))) (WTree3.node 68498767967 0x1203202728883 0x224a00519cc4 0x10a4ac2729040 (WTree3.node 68498276639 0x128008e130ca4 0x2918806410a7 0x10a4ac2729040 (WTree3.node 68498261335 0x6900881414e6 0x128080e430865 0xe5310285a860 (WTree3.node 68498261307 0x12041c2611464 0x414806831487 0xaa490265a060 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68498522207 0x128008e119885 0x2918806410a7 0x10a4ac2729040 WTree3.empty WTree3.empty)) (WTree3.node 68502193373 0x1270050610ca4 0xe81a40620825 0xc83942b50880 (WTree3.node 68502193278 0x1270050611464 0xe93200221423 0x1494142b38880 WTree3.empty WTree3.empty) (WTree3.node 68502193387 0x1270050611464 0xe81a40620825 0xc83942b50880 WTree3.empty WTree3.empty)))) (WTree3.node 68553050301 0x2901d0231464 0x1263a00328824 0x433902b520c0 (WTree3.node 68502208815 0x12200503390c5 0x411a406220e5 0x1462a42b41040 (WTree3.node 68502193751 0x128004c711464 0xc82a4e201061 0xab510264a060 (WTree3.node 68502193723 0x12041c2230ca4 0x284804729066 0xc5510275a460 (WTree3.node 68502193511 0x490046821ca6 0x127400c309482 0xc5510275a460 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68502208719 0x1220050321ca6 0x411a406220e5 0x1462a42b41040 WTree3.empty WTree3.empty)) (WTree3.node 68552804775 0x1200886821ca6 0x10149c04118a3 0x433902b520c0 (WTree3.node 68552804542 0x1230044821ca6 0xe94180221423 0x433902b520c0 (WTree3.node 68502209055 0x1260150709043 0x411a406410a7 0x10b5242729040 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68552805015 0x12041c2219885 0x4348026220e5 0xe5218285a860 WTree3.empty WTree3.empty))) (WTree3.node 68553311799 0x10901cc509043 0x1270810430865 0xe5310285a860 (WTree3.node 68553311421 0x12018828214e6 0x101480e4114c3 0xa63902b52060 (WTree3.node 68553050679 0x12041c2230ca4 0x4348026220e5 0xe5218285a860 (WTree3.node 68553050343 0x2901d0230ca4 0x1263a00328444 0x433902b520c0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68553311463 0x1201882821ca6 0x101480e4118a3 0xa63902b52060 WTree3.empty WTree3.empty)) (WTree3.node 68556982459 0x1274040230ca4 0x4900503298e4 0x433902b520c0 (WTree3.node 68553326767 0x1201882821ca6 0x284880538c86 0xc72a02b51040 WTree3.empty WTree3.empty) (WTree3.node 68556982487 0x12041c2628883 0x4348026220e5 0xe5218285a860 WTree3.empty WTree3.empty))))) (WTree3.node 68620403901 0x12118048214e6 0xe64a00328824 0x4419c2b520c0 (WTree3.node 68569040183 0x1280044719885 0xc82a4e201061 0xab510264a060 (WTree3.node 68561191071 0x128018e111464 0x2918806410a7 0x10a4ac2729040 (WTree3.node 68561175767 0x10901cc111464 0x1270810430865 0xe5310285a860 (WTree3.node 68561175739 0x126020e128883 0xc93a00518824 0x432202b514e0 (WTree3.node 68557504575 0x128018e509043 0x2918806410a7 0x10a4ac2729040 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68561175863 0x10901cc128883 0x1270810430865 0xe5310285a860 WTree3.empty WTree3.empty)) (WTree3.node 68569040059 0x126020e509043 0xc93a00518824 0x432202b514e0 (WTree3.node 68561682495 0x1201882821ca6 0x284880538c86 0x12a42c2729040 (WTree3.node 68561436735 0x128018e128883 0x2918806410a7 0x10a4ac2729040 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68569040087 0x1280044730ca4 0xc82a4e201061 0xab510264a060 WTree3.empty WTree3.empty))) (WTree3.node 68620158141 0x12010c28214e6 0x101480e4114c3 0xa63902b52060 (WTree3.node 68619912615 0x1201046821ca6 0x106480e328444 0xa63902b52060 (WTree3.node 68619912382 0x1230804821ca6 0x290204431c65 0xa63902b52060 (WTree3.node 68569301055 0x12101d0230ca4 0xe82992201061 0xeb3282829040 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68619912855 0x10901c2219885 0x1270810430865 0xe5310285a860 WTree3.empty WTree3.empty)) (WTree3.node 68620158519 0x10901c2230ca4 0x1270810430865 0xe5310285a860 (WTree3.node 68620158183 0x12010c2821ca6 0x101480e4118a3 0xa63902b52060 WTree3.empty WTree3.empty) (WTree3.node 68620173487 0x12010c2821ca6 0x284880538c86 0xc72a02b51040 WTree3.empty WTree3.empty)))) (WTree3.node 68628268219 0x1270a00230ca4 0x4908103298e4 0x4321c2b520c0 (WTree3.node 68624090423 0x10901c2611464 0x1270810430865 0xe5310285a860 (WTree3.node 68624090299 0x1220202719885 0xc93a00518824 0x432202b514e0 (WTree3.node 68620404279 0x1203a02230ca4 0xe64810328444 0xe5310285a860 (WTree3.node 68620403943 0x1211804821ca6 0xe64a00328444 0x4419c2b520c0 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68624090327 0x10901c2628883 0x1270810430865 0xe5310285a860 WTree3.empty WTree3.empty)) (WTree3.node 68624351295 0x12010c2821ca6 0x281240538c86 0x12a5a02729040 (WTree3.node 68624105631 0x12010c28390c5 0x281240538c86 0x12a5a02729040 WTree3.empty WTree3.empty) (WTree3.node 68624597055 0x1201202719885 0x224a00519cc4 0x10a4ac2729040 WTree3.empty WTree3.empty))) (WTree3.node 68636132567 0x1280804730ca4 0xe90190309482 0xe5310285a860 (WTree3.node 68628529215 0x12012023390c5 0x224a00519cc4 0x10a4ac2729040 (WTree3.node 68628268343 0x1203a02611464 0xe64810328444 0xe5310285a860 (WTree3.node 68628268247 0x1203a02628883 0xe64810328444 0xe5310285a860 WTree3.empty WTree3.empty) WTree3.empty) (WTree3.node 68636132539 0x1270a00611464 0x4908103298e4 0x4321c2b520c0 WTree3.empty WTree3.empty)) (WTree3.node 68636393535 0x12202023390c5 0x291200519cc4 0x10952c2729040 (WTree3.node 68636132663 0x1280804719885 0xe90190309482 0xe5310285a860 WTree3.empty WTree3.empty) (WTree3.node 68687004855 0x6910024414e6 0x1272990201061 0xa63902b52460 WTree3.empty WTree3.empty))))))))))

private def c1_bit (m k : ℕ) : ℕ :=
  (m >>> k) &&& 1

private lemma c1_bit_eq (m k : ℕ) : c1_bit m k = (m / 2 ^ k) % 2 := by
  simp only [c1_bit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

private lemma c1_bit_le_one (m k : ℕ) : c1_bit m k ≤ 1 := by
  rw [c1_bit_eq]
  omega

private def c1_packBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * c1_packBits bs

private lemma c1_packBits_lt (l : List Bool) : c1_packBits l < 2 ^ l.length := by
  induction l with
  | nil => simp [c1_packBits]
  | cons b bs ih =>
    simp only [c1_packBits, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

private lemma c1_bit_packBits (l : List Bool) (k : ℕ) :
    c1_bit (c1_packBits l) k = if l.getD k false then 1 else 0 := by
  induction l generalizing k with
  | nil => simp [c1_packBits, c1_bit_eq]
  | cons b bs ih =>
    cases k with
    | zero =>
      simp only [c1_packBits, c1_bit_eq, pow_zero, Nat.div_one, List.getD_cons_zero]
      cases b <;> simp
    | succ k =>
      simp only [c1_packBits, c1_bit_eq, pow_succ', List.getD_cons_succ]
      rw [← Nat.div_div_eq_div_mul]
      have hdiv : ((if b then 1 else 0) + 2 * c1_packBits bs) / 2 = c1_packBits bs := by
        cases b
        · simp
        · simp only [↓reduceIte]; omega
      rw [hdiv]
      simpa [c1_bit_eq] using ih k

private lemma c1_ite_one_beq_one (b : Bool) : ((if b then 1 else 0) == 1) = b := by
  cases b <;> rfl

private def c1_pairIdx4 (u v : ℕ) : ℕ :=
  u * (7 - u) / 2 + (v - u - 1)

private def c1_pairIdx5 (u v : ℕ) : ℕ :=
  u * (9 - u) / 2 + (v - u - 1)

private def c1_getRow5 (r0 r1 r2 r3 r4 i : ℕ) : ℕ :=
  match i with
  | 0 => r0
  | 1 => r1
  | 2 => r2
  | 3 => r3
  | _ => r4

private def c1_ws3 (w0 w1 w2 : ℕ) : ℕ → ℕ
  | 0 => w0
  | 1 => w1
  | _ => w2

private def c1_pop2 (r : ℕ) : ℕ :=
  c1_bit r 0 + c1_bit r 1

private def c1_pop3 (r : ℕ) : ℕ :=
  c1_bit r 0 + c1_bit r 1 + c1_bit r 2

private def c1_pop4 (r : ℕ) : ℕ :=
  c1_bit r 0 + c1_bit r 1 + c1_bit r 2 + c1_bit r 3

private def c1_degA (mA i : ℕ) : ℕ :=
  match i with
  | 0 => c1_bit mA 0 + c1_bit mA 1 + c1_bit mA 2 + c1_bit mA 3
  | 1 => c1_bit mA 0 + c1_bit mA 4 + c1_bit mA 5 + c1_bit mA 6
  | 2 => c1_bit mA 1 + c1_bit mA 4 + c1_bit mA 7 + c1_bit mA 8
  | 3 => c1_bit mA 2 + c1_bit mA 5 + c1_bit mA 7 + c1_bit mA 9
  | _ => c1_bit mA 3 + c1_bit mA 6 + c1_bit mA 8 + c1_bit mA 9

private def c1_degB4 (mB j : ℕ) : ℕ :=
  match j with
  | 0 => c1_bit mB 0 + c1_bit mB 1 + c1_bit mB 2
  | 1 => c1_bit mB 0 + c1_bit mB 3 + c1_bit mB 4
  | 2 => c1_bit mB 1 + c1_bit mB 3 + c1_bit mB 5
  | _ => c1_bit mB 2 + c1_bit mB 4 + c1_bit mB 5

private def c1_key85 (mB r0 r1 r2 r3 r4 mA : ℕ) : ℕ :=
  mA + 1024 * (r0 + 4 * (r1 + 4 * (r2 + 4 * (r3 + 4 * (r4 + 4 * mB)))))

private def c1_key105 (mB r0 r1 r2 r3 r4 mA : ℕ) : ℕ :=
  mA + 1024 * (r0 + 16 * (r1 + 16 * (r2 + 16 * (r3 + 16 * (r4 + 16 * mB)))))

private def c1_adj85 (mB r0 r1 r2 r3 r4 mA u v : ℕ) : Bool :=
  if u == 0 then v ≤ 5
  else if v ≤ 5 then c1_bit mA (c1_pairIdx5 (u - 1) (v - 1)) == 1
  else if u ≤ 5 then c1_bit (c1_getRow5 r0 r1 r2 r3 r4 (u - 1)) (v - 6) == 1
  else (mB &&& 1) == 1

private def c1_adj105 (mB r0 r1 r2 r3 r4 mA u v : ℕ) : Bool :=
  if u == 0 then v ≤ 5
  else if v ≤ 5 then c1_bit mA (c1_pairIdx5 (u - 1) (v - 1)) == 1
  else if u ≤ 5 then c1_bit (c1_getRow5 r0 r1 r2 r3 r4 (u - 1)) (v - 6) == 1
  else c1_bit mB (c1_pairIdx4 (u - 6) (v - 6)) == 1

private def c1_allRange (lo : ℕ) (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => f (lo + k) && c1_allRange lo f k

private lemma c1_allRange_sound {lo n : ℕ} {f : ℕ → Bool}
    (h : c1_allRange lo f n = true) {x : ℕ} (hlo : lo ≤ x) (hhi : x < lo + n) :
    f x = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [c1_allRange, Bool.and_eq_true] at h
    by_cases hx : x = lo + k
    · subst hx; exact h.1
    · exact ih h.2 (by omega)

private def c1_checkMA (d0 d1 d2 d3 d4 : ℕ) (P : ℕ → Bool) : Bool :=
  c1_allRange 0 (fun a0 =>
    if c1_pop4 a0 == d0 then
      c1_allRange 0 (fun a1 =>
        if c1_bit a0 0 + c1_pop3 a1 == d1 then
          c1_allRange 0 (fun a2 =>
            if c1_bit a0 1 + c1_bit a1 0 + c1_pop2 a2 == d2 then
              let s3 := c1_bit a0 2 + c1_bit a1 1 + c1_bit a2 0
              let s4 := c1_bit a0 3 + c1_bit a1 2 + c1_bit a2 1
              if s3 ≤ d3 && d3 ≤ s3 + 1 && s4 + (d3 - s3) == d4 then
                P (a0 + 16 * (a1 + 8 * (a2 + 4 * (d3 - s3))))
              else true
            else true) 4
        else true) 8
    else true) 16

private lemma c1_mA_decomp (mA : ℕ) (hmA : mA < 1024) :
    let a0 := mA % 16
    let a1 := (mA / 16) % 8
    let a2 := (mA / 128) % 4
    let e34 := mA / 512
    mA = a0 + 16 * (a1 + 8 * (a2 + 4 * e34)) ∧
    c1_degA mA 0 = c1_pop4 a0 ∧
    c1_degA mA 1 = c1_bit a0 0 + c1_pop3 a1 ∧
    c1_degA mA 2 = c1_bit a0 1 + c1_bit a1 0 + c1_pop2 a2 ∧
    c1_degA mA 3 = c1_bit a0 2 + c1_bit a1 1 + c1_bit a2 0 + e34 ∧
    c1_degA mA 4 = c1_bit a0 3 + c1_bit a1 2 + c1_bit a2 1 + e34 := by
  simp only [c1_degA, c1_pop4, c1_pop3, c1_pop2, c1_bit_eq]
  omega

private lemma c1_checkMA_sound {d0 d1 d2 d3 d4 : ℕ} {P : ℕ → Bool}
    (h : c1_checkMA d0 d1 d2 d3 d4 P = true)
    {mA : ℕ} (hmA : mA < 1024)
    (hd0 : c1_degA mA 0 = d0) (hd1 : c1_degA mA 1 = d1) (hd2 : c1_degA mA 2 = d2)
    (hd3 : c1_degA mA 3 = d3) (hd4 : c1_degA mA 4 = d4) :
    P mA = true := by
  have ⟨hmEq, hg0, hg1, hg2, hg3, hg4⟩ := c1_mA_decomp mA hmA
  set a0 := mA % 16
  set a1 := (mA / 16) % 8
  set a2 := (mA / 128) % 4
  set e34 := mA / 512
  have ha0 : a0 < 16 := Nat.mod_lt _ (by omega)
  have ha1 : a1 < 8 := Nat.mod_lt _ (by omega)
  have ha2 : a2 < 4 := Nat.mod_lt _ (by omega)
  have he34 : e34 ≤ 1 := by omega
  have h0 := c1_allRange_sound h (Nat.zero_le a0) (by omega)
  have hc0 : (c1_pop4 a0 == d0) = true := beq_iff_eq.mpr (hg0.symm.trans hd0)
  simp only [hc0, ↓reduceIte] at h0
  have h1 := c1_allRange_sound h0 (Nat.zero_le a1) (by omega)
  have hc1 : (c1_bit a0 0 + c1_pop3 a1 == d1) = true := beq_iff_eq.mpr (hg1.symm.trans hd1)
  simp only [hc1, ↓reduceIte] at h1
  have h2 := c1_allRange_sound h1 (Nat.zero_le a2) (by omega)
  have hc2 : (c1_bit a0 1 + c1_bit a1 0 + c1_pop2 a2 == d2) = true :=
    beq_iff_eq.mpr (hg2.symm.trans hd2)
  simp only [hc2, ↓reduceIte] at h2
  have hs3 : c1_bit a0 2 + c1_bit a1 1 + c1_bit a2 0 + e34 = d3 := hg3.symm.trans hd3
  have hs4 : c1_bit a0 3 + c1_bit a1 2 + c1_bit a2 1 + e34 = d4 := hg4.symm.trans hd4
  have hc3 : (decide (c1_bit a0 2 + c1_bit a1 1 + c1_bit a2 0 ≤ d3) &&
      decide (d3 ≤ c1_bit a0 2 + c1_bit a1 1 + c1_bit a2 0 + 1) &&
      (c1_bit a0 3 + c1_bit a1 2 + c1_bit a2 1 +
        (d3 - (c1_bit a0 2 + c1_bit a1 1 + c1_bit a2 0)) == d4)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    omega
  simp only [hc3, ↓reduceIte] at h2
  have hdiff : d3 - (c1_bit a0 2 + c1_bit a1 1 + c1_bit a2 0) = e34 := by omega
  rw [hdiff, ← hmEq] at h2
  exact h2

private def c1_verify85 (mB r0 r1 r2 r3 r4 mA : ℕ) : Bool :=
  let (w0, w1, w2) := lookupW3 tree85 (c1_key85 mB r0 r1 r2 r3 r4 mA)
  verifyWitness 8 3 (c1_adj85 mB r0 r1 r2 r3 r4 mA) (c1_ws3 w0 w1 w2)

private def c1_check85 : Bool :=
  c1_allRange 0 (fun mB =>
    let need := 5 - mB
    c1_allRange 0 (fun r0 =>
      c1_allRange r0 (fun r1 =>
        c1_allRange r1 (fun r2 =>
          c1_allRange r2 (fun r3 =>
            let s0 := c1_bit r0 0 + c1_bit r1 0 + c1_bit r2 0 + c1_bit r3 0
            let s1 := c1_bit r0 1 + c1_bit r1 1 + c1_bit r2 1 + c1_bit r3 1
            if s0 ≤ need && need ≤ s0 + 1 && s1 ≤ need && need ≤ s1 + 1 then
              let r4 := (need - s0) + 2 * (need - s1)
              if r3 ≤ r4 then
                c1_checkMA (4 - c1_pop2 r0) (4 - c1_pop2 r1) (4 - c1_pop2 r2)
                  (4 - c1_pop2 r3) (4 - c1_pop2 r4)
                  (fun mA => c1_verify85 mB r0 r1 r2 r3 r4 mA)
              else true
            else true) (4 - r2)) (4 - r1)) (4 - r0)) 4) 2

set_option maxRecDepth 200000 in
private lemma c1_check85_ok : c1_check85 = true := by decide +kernel

private lemma c1_check85_sound {mB r0 r1 r2 r3 r4 mA : ℕ}
    (hmB : mB < 2) (hr4 : r4 < 4) (hmA : mA < 1024)
    (h01 : r0 ≤ r1) (h12 : r1 ≤ r2) (h23 : r2 ≤ r3) (h34 : r3 ≤ r4)
    (hc0 : c1_bit r0 0 + c1_bit r1 0 + c1_bit r2 0 + c1_bit r3 0 + c1_bit r4 0 + mB = 5)
    (hc1 : c1_bit r0 1 + c1_bit r1 1 + c1_bit r2 1 + c1_bit r3 1 + c1_bit r4 1 + mB = 5)
    (hd0 : 1 + c1_degA mA 0 + c1_pop2 r0 = 5)
    (hd1 : 1 + c1_degA mA 1 + c1_pop2 r1 = 5)
    (hd2 : 1 + c1_degA mA 2 + c1_pop2 r2 = 5)
    (hd3 : 1 + c1_degA mA 3 + c1_pop2 r3 = 5)
    (hd4 : 1 + c1_degA mA 4 + c1_pop2 r4 = 5) :
    c1_verify85 mB r0 r1 r2 r3 r4 mA = true := by
  have hb0 := c1_bit_le_one r4 0
  have hb1 := c1_bit_le_one r4 1
  have hr4eq : r4 = c1_bit r4 0 + 2 * c1_bit r4 1 := by simp only [c1_bit_eq]; omega
  have h1 := c1_allRange_sound c1_check85_ok (Nat.zero_le mB) (by omega)
  have h2 := c1_allRange_sound h1 (Nat.zero_le r0) (by omega)
  have h3 := c1_allRange_sound h2 h01 (by omega)
  have h4 := c1_allRange_sound h3 h12 (by omega)
  have h5 := c1_allRange_sound h4 h23 (by omega)
  dsimp only at h5
  have hcond : (decide (c1_bit r0 0 + c1_bit r1 0 + c1_bit r2 0 + c1_bit r3 0 ≤ 5 - mB) &&
      decide (5 - mB ≤ c1_bit r0 0 + c1_bit r1 0 + c1_bit r2 0 + c1_bit r3 0 + 1) &&
      decide (c1_bit r0 1 + c1_bit r1 1 + c1_bit r2 1 + c1_bit r3 1 ≤ 5 - mB) &&
      decide (5 - mB ≤ c1_bit r0 1 + c1_bit r1 1 + c1_bit r2 1 + c1_bit r3 1 + 1)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  simp only [hcond, ↓reduceIte] at h5
  have hr4' : (5 - mB - (c1_bit r0 0 + c1_bit r1 0 + c1_bit r2 0 + c1_bit r3 0)) +
      2 * (5 - mB - (c1_bit r0 1 + c1_bit r1 1 + c1_bit r2 1 + c1_bit r3 1)) = r4 := by omega
  rw [hr4'] at h5
  simp only [h34, ↓reduceIte] at h5
  exact c1_checkMA_sound h5 hmA (by omega) (by omega) (by omega) (by omega) (by omega)

private def c1_verify105 (mB r0 r1 r2 r3 r4 mA : ℕ) : Bool :=
  let (w0, w1, w2) := lookupW3 tree105 (c1_key105 mB r0 r1 r2 r3 r4 mA)
  verifyWitness 10 3 (c1_adj105 mB r0 r1 r2 r3 r4 mA) (c1_ws3 w0 w1 w2)

private def c1_check105_one (mB : ℕ) : Bool :=
  let n0 := 5 - c1_degB4 mB 0
  let n1 := 5 - c1_degB4 mB 1
  let n2 := 5 - c1_degB4 mB 2
  let n3 := 5 - c1_degB4 mB 3
  c1_allRange 0 (fun r0 =>
    let a0 := c1_bit r0 0; let a1 := c1_bit r0 1; let a2 := c1_bit r0 2; let a3 := c1_bit r0 3
    if a0 ≤ n0 && n0 ≤ a0 + 4 && a1 ≤ n1 && n1 ≤ a1 + 4 &&
       a2 ≤ n2 && n2 ≤ a2 + 4 && a3 ≤ n3 && n3 ≤ a3 + 4 then
      c1_allRange r0 (fun r1 =>
        let b0 := a0 + c1_bit r1 0; let b1 := a1 + c1_bit r1 1
        let b2 := a2 + c1_bit r1 2; let b3 := a3 + c1_bit r1 3
        if b0 ≤ n0 && n0 ≤ b0 + 3 && b1 ≤ n1 && n1 ≤ b1 + 3 &&
           b2 ≤ n2 && n2 ≤ b2 + 3 && b3 ≤ n3 && n3 ≤ b3 + 3 then
          c1_allRange r1 (fun r2 =>
            let c0 := b0 + c1_bit r2 0; let c1 := b1 + c1_bit r2 1
            let c2 := b2 + c1_bit r2 2; let c3 := b3 + c1_bit r2 3
            if c0 ≤ n0 && n0 ≤ c0 + 2 && c1 ≤ n1 && n1 ≤ c1 + 2 &&
               c2 ≤ n2 && n2 ≤ c2 + 2 && c3 ≤ n3 && n3 ≤ c3 + 2 then
              c1_allRange r2 (fun r3 =>
                let s0 := c0 + c1_bit r3 0; let s1 := c1 + c1_bit r3 1
                let s2 := c2 + c1_bit r3 2; let s3 := c3 + c1_bit r3 3
                if s0 ≤ n0 && n0 ≤ s0 + 1 && s1 ≤ n1 && n1 ≤ s1 + 1 &&
                   s2 ≤ n2 && n2 ≤ s2 + 1 && s3 ≤ n3 && n3 ≤ s3 + 1 then
                  let r4 := (n0 - s0) + 2 * (n1 - s1) + 4 * (n2 - s2) + 8 * (n3 - s3)
                  if r3 ≤ r4 then
                    c1_checkMA (4 - c1_pop4 r0) (4 - c1_pop4 r1) (4 - c1_pop4 r2)
                      (4 - c1_pop4 r3) (4 - c1_pop4 r4)
                      (fun mA => c1_verify105 mB r0 r1 r2 r3 r4 mA)
                  else true
                else true) (16 - r2)
            else true) (16 - r1)
        else true) (16 - r0)
    else true) 16

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma c1_check105_chunk1 :
    (c1_check105_one 0 && c1_check105_one 1 && c1_check105_one 3 && c1_check105_one 7 &&
     c1_check105_one 11 && c1_check105_one 12 && c1_check105_one 13 && c1_check105_one 15) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma c1_check105_chunk2 : c1_check105_one 30 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma c1_check105_chunk3 : c1_check105_one 31 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma c1_check105_chunk4 : c1_check105_one 63 = true := by decide +kernel

private lemma c1_check105_canon {mB : ℕ} (hmB : mB ∈ canon4List) :
    c1_check105_one mB = true := by
  have hc1 := c1_check105_chunk1
  simp only [Bool.and_eq_true] at hc1
  simp only [canon4List, List.mem_cons, List.not_mem_nil, or_false] at hmB
  rcases hmB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hc1.1.1.1.1.1.1.1
  · exact hc1.1.1.1.1.1.1.2
  · exact hc1.1.1.1.1.1.2
  · exact hc1.1.1.1.1.2
  · exact hc1.1.1.1.2
  · exact hc1.1.1.2
  · exact hc1.1.2
  · exact hc1.2
  · exact c1_check105_chunk2
  · exact c1_check105_chunk3
  · exact c1_check105_chunk4

private lemma c1_check105_sound {mB r0 r1 r2 r3 r4 mA : ℕ}
    (hmB : mB ∈ canon4List) (hr4 : r4 < 16) (hmA : mA < 1024)
    (h01 : r0 ≤ r1) (h12 : r1 ≤ r2) (h23 : r2 ≤ r3) (h34 : r3 ≤ r4)
    (hc0 : c1_bit r0 0 + c1_bit r1 0 + c1_bit r2 0 + c1_bit r3 0 + c1_bit r4 0 + c1_degB4 mB 0 = 5)
    (hc1 : c1_bit r0 1 + c1_bit r1 1 + c1_bit r2 1 + c1_bit r3 1 + c1_bit r4 1 + c1_degB4 mB 1 = 5)
    (hc2 : c1_bit r0 2 + c1_bit r1 2 + c1_bit r2 2 + c1_bit r3 2 + c1_bit r4 2 + c1_degB4 mB 2 = 5)
    (hc3 : c1_bit r0 3 + c1_bit r1 3 + c1_bit r2 3 + c1_bit r3 3 + c1_bit r4 3 + c1_degB4 mB 3 = 5)
    (hd0 : 1 + c1_degA mA 0 + c1_pop4 r0 = 5)
    (hd1 : 1 + c1_degA mA 1 + c1_pop4 r1 = 5)
    (hd2 : 1 + c1_degA mA 2 + c1_pop4 r2 = 5)
    (hd3 : 1 + c1_degA mA 3 + c1_pop4 r3 = 5)
    (hd4 : 1 + c1_degA mA 4 + c1_pop4 r4 = 5) :
    c1_verify105 mB r0 r1 r2 r3 r4 mA = true := by
  have hble : ∀ r j, c1_bit r j ≤ 1 := c1_bit_le_one
  have := hble r1 0; have := hble r1 1; have := hble r1 2; have := hble r1 3
  have := hble r2 0; have := hble r2 1; have := hble r2 2; have := hble r2 3
  have := hble r3 0; have := hble r3 1; have := hble r3 2; have := hble r3 3
  have := hble r4 0; have := hble r4 1; have := hble r4 2; have := hble r4 3
  have hr4eq : r4 = c1_bit r4 0 + 2 * c1_bit r4 1 + 4 * c1_bit r4 2 + 8 * c1_bit r4 3 := by
    simp only [c1_bit_eq]; omega
  have hbase := c1_check105_canon hmB
  have h0 := c1_allRange_sound hbase (Nat.zero_le r0) (by omega)
  have hcond0 : (decide (c1_bit r0 0 ≤ 5 - c1_degB4 mB 0) &&
      decide (5 - c1_degB4 mB 0 ≤ c1_bit r0 0 + 4) &&
      decide (c1_bit r0 1 ≤ 5 - c1_degB4 mB 1) &&
      decide (5 - c1_degB4 mB 1 ≤ c1_bit r0 1 + 4) &&
      decide (c1_bit r0 2 ≤ 5 - c1_degB4 mB 2) &&
      decide (5 - c1_degB4 mB 2 ≤ c1_bit r0 2 + 4) &&
      decide (c1_bit r0 3 ≤ 5 - c1_degB4 mB 3) &&
      decide (5 - c1_degB4 mB 3 ≤ c1_bit r0 3 + 4)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hcond0, ↓reduceIte] at h0
  have h1 := c1_allRange_sound h0 h01 (by omega)
  have hcond1 : (decide (c1_bit r0 0 + c1_bit r1 0 ≤ 5 - c1_degB4 mB 0) &&
      decide (5 - c1_degB4 mB 0 ≤ c1_bit r0 0 + c1_bit r1 0 + 3) &&
      decide (c1_bit r0 1 + c1_bit r1 1 ≤ 5 - c1_degB4 mB 1) &&
      decide (5 - c1_degB4 mB 1 ≤ c1_bit r0 1 + c1_bit r1 1 + 3) &&
      decide (c1_bit r0 2 + c1_bit r1 2 ≤ 5 - c1_degB4 mB 2) &&
      decide (5 - c1_degB4 mB 2 ≤ c1_bit r0 2 + c1_bit r1 2 + 3) &&
      decide (c1_bit r0 3 + c1_bit r1 3 ≤ 5 - c1_degB4 mB 3) &&
      decide (5 - c1_degB4 mB 3 ≤ c1_bit r0 3 + c1_bit r1 3 + 3)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hcond1, ↓reduceIte] at h1
  have h2 := c1_allRange_sound h1 h12 (by omega)
  have hcond2 : (decide (c1_bit r0 0 + c1_bit r1 0 + c1_bit r2 0 ≤ 5 - c1_degB4 mB 0) &&
      decide (5 - c1_degB4 mB 0 ≤ c1_bit r0 0 + c1_bit r1 0 + c1_bit r2 0 + 2) &&
      decide (c1_bit r0 1 + c1_bit r1 1 + c1_bit r2 1 ≤ 5 - c1_degB4 mB 1) &&
      decide (5 - c1_degB4 mB 1 ≤ c1_bit r0 1 + c1_bit r1 1 + c1_bit r2 1 + 2) &&
      decide (c1_bit r0 2 + c1_bit r1 2 + c1_bit r2 2 ≤ 5 - c1_degB4 mB 2) &&
      decide (5 - c1_degB4 mB 2 ≤ c1_bit r0 2 + c1_bit r1 2 + c1_bit r2 2 + 2) &&
      decide (c1_bit r0 3 + c1_bit r1 3 + c1_bit r2 3 ≤ 5 - c1_degB4 mB 3) &&
      decide (5 - c1_degB4 mB 3 ≤ c1_bit r0 3 + c1_bit r1 3 + c1_bit r2 3 + 2)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hcond2, ↓reduceIte] at h2
  have h3 := c1_allRange_sound h2 h23 (by omega)
  have hcond3 : (decide (c1_bit r0 0 + c1_bit r1 0 + c1_bit r2 0 + c1_bit r3 0 ≤ 5 - c1_degB4 mB 0) &&
      decide (5 - c1_degB4 mB 0 ≤ c1_bit r0 0 + c1_bit r1 0 + c1_bit r2 0 + c1_bit r3 0 + 1) &&
      decide (c1_bit r0 1 + c1_bit r1 1 + c1_bit r2 1 + c1_bit r3 1 ≤ 5 - c1_degB4 mB 1) &&
      decide (5 - c1_degB4 mB 1 ≤ c1_bit r0 1 + c1_bit r1 1 + c1_bit r2 1 + c1_bit r3 1 + 1) &&
      decide (c1_bit r0 2 + c1_bit r1 2 + c1_bit r2 2 + c1_bit r3 2 ≤ 5 - c1_degB4 mB 2) &&
      decide (5 - c1_degB4 mB 2 ≤ c1_bit r0 2 + c1_bit r1 2 + c1_bit r2 2 + c1_bit r3 2 + 1) &&
      decide (c1_bit r0 3 + c1_bit r1 3 + c1_bit r2 3 + c1_bit r3 3 ≤ 5 - c1_degB4 mB 3) &&
      decide (5 - c1_degB4 mB 3 ≤ c1_bit r0 3 + c1_bit r1 3 + c1_bit r2 3 + c1_bit r3 3 + 1)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hcond3, ↓reduceIte] at h3
  have hr4' :
      (5 - c1_degB4 mB 0 - (c1_bit r0 0 + c1_bit r1 0 + c1_bit r2 0 + c1_bit r3 0)) +
      2 * (5 - c1_degB4 mB 1 - (c1_bit r0 1 + c1_bit r1 1 + c1_bit r2 1 + c1_bit r3 1)) +
      4 * (5 - c1_degB4 mB 2 - (c1_bit r0 2 + c1_bit r1 2 + c1_bit r2 2 + c1_bit r3 2)) +
      8 * (5 - c1_degB4 mB 3 - (c1_bit r0 3 + c1_bit r1 3 + c1_bit r2 3 + c1_bit r3 3)) = r4 := by
    omega
  rw [hr4'] at h3
  simp only [h34, ↓reduceIte] at h3
  exact c1_checkMA_sound h3 hmA (by omega) (by omega) (by omega) (by omega) (by omega)

private def c1_pullback {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) : SimpleGraph W :=
  G.comap e.symm

private lemma c1_packBits_lt_of_len (l : List Bool) (k : ℕ) (h : l.length = k) :
    c1_packBits l < 2 ^ k :=
  h ▸ c1_packBits_lt l

private lemma c1_ite_adj_comm {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj] (u v : α) :
    (if G.Adj u v then (1 : ℕ) else 0) = if G.Adj v u then 1 else 0 :=
  if_congr (G.adj_comm u v) rfl rfl

private lemma c1_ite_adj_self {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj] (u : α) :
    (if G.Adj u u then (1 : ℕ) else 0) = 0 :=
  if_neg (G.loopless.irrefl u)

private lemma c1_pullback_adj_iff {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) (u v : V) :
    G.Adj u v ↔ (c1_pullback e G).Adj (e u) (e v) := by
  change G.Adj u v ↔ G.Adj (e.symm (e u)) (e.symm (e v))
  rw [e.symm_apply_apply, e.symm_apply_apply]

private lemma c1_pullback_degree {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel (c1_pullback e G).Adj] (w : W) :
    (c1_pullback e G).degree w = G.degree (e.symm w) := by
  simp only [SimpleGraph.degree]
  refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
  · intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx ⊢
    exact hx
  · intro x _ y _ hxy
    exact e.symm.injective hxy
  · intro y hy
    refine ⟨e y, ?_, e.symm_apply_apply y⟩
    rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    change G.Adj (e.symm w) (e.symm (e y))
    rwa [e.symm_apply_apply]

private lemma c1_norm_5reg {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : ℕ) (hcard : Fintype.card V = 6 + b) (hreg : ∀ v, G.degree v = 5) :
    ∃ (G' : SimpleGraph (Fin (6 + b))) (_ : DecidableRel G'.Adj),
      (∀ v, G'.degree v = 5) ∧
      (∀ v : Fin (6 + b), G'.Adj ⟨0, by omega⟩ v ↔ (1 ≤ v.val ∧ v.val ≤ 5)) ∧
      (HasLinearForestDecomposition G' 3 → HasLinearForestDecomposition G 3) := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hne
  let A : Finset V := G.neighborFinset v₀
  let B : Finset V := (insert v₀ A)ᶜ
  have hv₀A : v₀ ∉ A := G.notMem_neighborFinset_self v₀
  have hA : A.card = 5 := hreg v₀
  have hB : B.card = b := by
    have h1 : (insert v₀ A).card = 6 := by rw [Finset.card_insert_of_notMem hv₀A, hA]
    have h2 : B.card = Fintype.card V - (insert v₀ A).card := Finset.card_compl (insert v₀ A)
    omega
  let eA : A ≃ Fin 5 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA])
  let eB : B ≃ Fin b := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB])
  let toFun : V → Fin (6 + b) := fun v =>
    if hv0 : v = v₀ then ⟨0, by omega⟩
    else if hvA : v ∈ A then ⟨1 + (eA ⟨v, hvA⟩).val, by omega⟩
    else ⟨6 + (eB ⟨v, by simp [B, hv0, hvA]⟩).val, by omega⟩
  let invFun : Fin (6 + b) → V := fun k =>
    if hk0 : k.val = 0 then v₀
    else if hkA : k.val ≤ 5 then (eA.symm ⟨k.val - 1, by omega⟩).val
    else (eB.symm ⟨k.val - 6, by omega⟩).val
  have hleft : Function.LeftInverse invFun toFun := by
    intro v
    by_cases hv0 : v = v₀
    · simp only [toFun, invFun, dif_pos hv0, dif_pos rfl]
      exact hv0.symm
    · by_cases hvA : v ∈ A
      · simp only [toFun, dif_neg hv0, dif_pos hvA, invFun]
        have h1 : ¬ (1 + (eA ⟨v, hvA⟩).val = 0) := by omega
        have h2 : 1 + (eA ⟨v, hvA⟩).val ≤ 5 := by omega
        simp only [dif_neg h1, dif_pos h2, Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
      · simp only [toFun, dif_neg hv0, dif_neg hvA, invFun]
        have h1 : ¬ (6 + (eB ⟨v, by simp [B, hv0, hvA]⟩).val = 0) := by omega
        have h2 : ¬ (6 + (eB ⟨v, by simp [B, hv0, hvA]⟩).val ≤ 5) := by omega
        simp only [dif_neg h1, dif_neg h2, Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
  have hright : Function.RightInverse invFun toFun := by
    intro k
    by_cases hk0 : k.val = 0
    · apply Fin.ext
      simp only [invFun, dif_pos hk0, toFun, dif_pos rfl]
      exact hk0.symm
    · by_cases hkA : k.val ≤ 5
      · have hinv : invFun k = (eA.symm ⟨k.val - 1, by omega⟩).val := by
          simp only [invFun, dif_neg hk0, dif_pos hkA]
        rw [hinv]
        set x := eA.symm ⟨k.val - 1, by omega⟩
        have hxA : x.val ∈ A := x.2
        have hx0 : x.val ≠ v₀ := fun h => hv₀A (h ▸ hxA)
        have hxe : eA x = ⟨k.val - 1, by omega⟩ := eA.apply_symm_apply _
        apply Fin.ext
        simp only [toFun, dif_neg hx0, dif_pos hxA, Subtype.coe_eta, hxe]
        omega
      · have hinv : invFun k = (eB.symm ⟨k.val - 6, by omega⟩).val := by
          simp only [invFun, dif_neg hk0, dif_neg hkA]
        rw [hinv]
        set x := eB.symm ⟨k.val - 6, by omega⟩
        have hxB : x.val ∈ B := x.2
        have hx0 : x.val ≠ v₀ := by simp [B] at hxB; exact hxB.1
        have hxA : x.val ∉ A := by simp [B] at hxB; exact hxB.2
        have hxe : eB x = ⟨k.val - 6, by omega⟩ := eB.apply_symm_apply _
        apply Fin.ext
        simp only [toFun, dif_neg hx0, dif_neg hxA, Subtype.coe_eta, hxe]
        omega
  let e : V ≃ Fin (6 + b) := ⟨toFun, invFun, hleft, hright⟩
  let G' : SimpleGraph (Fin (6 + b)) := c1_pullback e G
  refine ⟨G', inferInstance, ?_, ?_, ?_⟩
  · intro v
    rw [c1_pullback_degree e G v]
    exact hreg (e.symm v)
  · intro v
    change G.Adj (invFun ⟨0, by omega⟩) (invFun v) ↔ 1 ≤ v.val ∧ v.val ≤ 5
    have h0 : invFun ⟨0, by omega⟩ = v₀ := by simp [invFun]
    rw [h0]
    by_cases hv0 : v.val = 0
    · simp only [invFun, dif_pos hv0, G.loopless.irrefl v₀, false_iff]
      omega
    · by_cases hvA : v.val ≤ 5
      · simp only [invFun, dif_neg hv0, dif_pos hvA]
        have hm : (eA.symm ⟨v.val - 1, by omega⟩).val ∈ A := (eA.symm ⟨v.val - 1, by omega⟩).2
        simp only [A, SimpleGraph.mem_neighborFinset] at hm
        exact ⟨fun _ => ⟨by omega, hvA⟩, fun _ => hm⟩
      · simp only [invFun, dif_neg hv0, dif_neg hvA]
        have hm : (eB.symm ⟨v.val - 6, by omega⟩).val ∈ B := (eB.symm ⟨v.val - 6, by omega⟩).2
        simp only [B, Finset.mem_compl, Finset.mem_insert, not_or, A,
          SimpleGraph.mem_neighborFinset] at hm
        exact ⟨fun h => absurd h hm.2, fun h => absurd h.2 hvA⟩
  · intro hdec
    exact decomp_of_equiv e (c1_pullback_adj_iff e G) hdec

private def c1_liftA (b : ℕ) (π : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin (6 + b)) where
  toFun k :=
    if hk : 1 ≤ k.val ∧ k.val ≤ 5 then ⟨1 + (π.symm ⟨k.val - 1, by omega⟩).val, by omega⟩
    else k
  invFun k :=
    if hk : 1 ≤ k.val ∧ k.val ≤ 5 then ⟨1 + (π ⟨k.val - 1, by omega⟩).val, by omega⟩
    else k
  left_inv k := by
    by_cases hk : 1 ≤ k.val ∧ k.val ≤ 5
    · apply Fin.ext
      have h1 : 1 ≤ 1 + (π.symm ⟨k.val - 1, by omega⟩).val ∧
          1 + (π.symm ⟨k.val - 1, by omega⟩).val ≤ 5 := by omega
      simp only [dif_pos hk, dif_pos h1, Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
      omega
    · simp only [dif_neg hk]
  right_inv k := by
    by_cases hk : 1 ≤ k.val ∧ k.val ≤ 5
    · apply Fin.ext
      have h1 : 1 ≤ 1 + (π ⟨k.val - 1, by omega⟩).val ∧
          1 + (π ⟨k.val - 1, by omega⟩).val ≤ 5 := by omega
      simp only [dif_pos hk, dif_pos h1, Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
      omega
    · simp only [dif_neg hk]

private lemma c1_degree_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    G.degree v = ∑ w : Fin n, if G.Adj v w then 1 else 0 := by
  rw [Finset.sum_boole, Nat.cast_id, SimpleGraph.degree]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

private def c1_maskA {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 6 ≤ n) : ℕ :=
  c1_packBits [
    decide (G.Adj ⟨1, by omega⟩ ⟨2, by omega⟩),
    decide (G.Adj ⟨1, by omega⟩ ⟨3, by omega⟩),
    decide (G.Adj ⟨1, by omega⟩ ⟨4, by omega⟩),
    decide (G.Adj ⟨1, by omega⟩ ⟨5, by omega⟩),
    decide (G.Adj ⟨2, by omega⟩ ⟨3, by omega⟩),
    decide (G.Adj ⟨2, by omega⟩ ⟨4, by omega⟩),
    decide (G.Adj ⟨2, by omega⟩ ⟨5, by omega⟩),
    decide (G.Adj ⟨3, by omega⟩ ⟨4, by omega⟩),
    decide (G.Adj ⟨3, by omega⟩ ⟨5, by omega⟩),
    decide (G.Adj ⟨4, by omega⟩ ⟨5, by omega⟩)
  ]

private lemma c1_maskA_lt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 6 ≤ n) :
    c1_maskA G hn < 1024 := by
  unfold c1_maskA
  exact c1_packBits_lt_of_len _ 10 rfl

private def c1_row85 (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj] (i : Fin 5) : ℕ :=
  c1_packBits [
    decide (G.Adj ⟨1 + i.val, by omega⟩ ⟨6, by omega⟩),
    decide (G.Adj ⟨1 + i.val, by omega⟩ ⟨7, by omega⟩)
  ]

private lemma c1_row85_lt (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj] (i : Fin 5) :
    c1_row85 G i < 4 := by
  unfold c1_row85
  exact c1_packBits_lt_of_len _ 2 rfl

private def c1_maskB85 (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj] : ℕ :=
  if G.Adj ⟨6, by omega⟩ ⟨7, by omega⟩ then 1 else 0

private lemma c1_sum_fin8 (f : Fin 8 → ℕ) :
    ∑ w : Fin 8, f w =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
      f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ + f ⟨7, by omega⟩ := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [← add_assoc]
  rfl

private lemma c1_sum_fin10 (f : Fin 10 → ℕ) :
    ∑ w : Fin 10, f w =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
      f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ + f ⟨7, by omega⟩ +
      f ⟨8, by omega⟩ + f ⟨9, by omega⟩ := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [← add_assoc]
  rfl

private def c1_applyP4 (p : ℕ × ℕ × ℕ × ℕ) (i : ℕ) : ℕ :=
  match i with
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2.1
  | _ => p.2.2.2

private def c1_find4 (p : ℕ × ℕ × ℕ × ℕ) (y : ℕ) : ℕ :=
  if p.1 == y then 0 else if p.2.1 == y then 1 else if p.2.2.1 == y then 2 else 3

private def c1_inv4 (p : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (c1_find4 p 0, c1_find4 p 1, c1_find4 p 2, c1_find4 p 3)

private def c1_validP4 (p : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let q := c1_inv4 p
  c1_allRange 0 (fun i =>
    c1_applyP4 p i < 4 && c1_applyP4 q i < 4 &&
    c1_applyP4 q (c1_applyP4 p i) == i && c1_applyP4 p (c1_applyP4 q i) == i) 4

private def c1_bit4Sym (m a b : ℕ) : Bool :=
  if a < b then c1_bit m (c1_pairIdx4 a b) == 1
  else c1_bit m (c1_pairIdx4 b a) == 1

private def c1_permMask4 (m : ℕ) (p : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  let p0 := p.1; let p1 := p.2.1; let p2 := p.2.2.1; let p3 := p.2.2.2
  c1_packBits [
    c1_bit4Sym m p0 p1, c1_bit4Sym m p0 p2, c1_bit4Sym m p0 p3,
    c1_bit4Sym m p1 p2, c1_bit4Sym m p1 p3, c1_bit4Sym m p2 p3
  ]

private def c1_perms4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),
   (1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),
   (2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),
   (3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)]

private def c1_inList (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => (x == y) || c1_inList x ys

private lemma c1_inList_sound {x : ℕ} {l : List ℕ} (h : c1_inList x l = true) : x ∈ l := by
  induction l with
  | nil => simp [c1_inList] at h
  | cons y ys ih =>
    simp only [c1_inList, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (ih h)

private def c1_findCanonP4 (m : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => false
  | p :: ps => (c1_validP4 p && c1_inList (c1_permMask4 m p) canon4List) || c1_findCanonP4 m ps

set_option maxRecDepth 200000 in
private lemma c1_findCanonP4_sound {m : ℕ} {ps : List (ℕ × ℕ × ℕ × ℕ)}
    (h : c1_findCanonP4 m ps = true) :
    ∃ p, c1_validP4 p = true ∧ c1_permMask4 m p ∈ canon4List := by
  induction ps with
  | nil => simp [c1_findCanonP4] at h
  | cons p ps ih =>
    simp only [c1_findCanonP4, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hv, hm⟩ | h
    · exact ⟨p, hv, c1_inList_sound hm⟩
    · exact ih h

set_option maxRecDepth 200000 in
private lemma c1_canon4_all :
    c1_allRange 0 (fun m => c1_findCanonP4 m c1_perms4) 64 = true := by
  decide +kernel

private lemma c1_exists_canonP4 {m : ℕ} (hm : m < 64) :
    ∃ p, c1_validP4 p = true ∧ c1_permMask4 m p ∈ canon4List :=
  c1_findCanonP4_sound (c1_allRange_sound c1_canon4_all (Nat.zero_le m) (by omega))

private lemma c1_validP4_spec {p : ℕ × ℕ × ℕ × ℕ} (hp : c1_validP4 p = true) {i : ℕ} (hi : i < 4) :
    c1_applyP4 p i < 4 ∧ c1_applyP4 (c1_inv4 p) i < 4 ∧
    c1_applyP4 (c1_inv4 p) (c1_applyP4 p i) = i ∧
    c1_applyP4 p (c1_applyP4 (c1_inv4 p) i) = i := by
  have h := c1_allRange_sound hp (Nat.zero_le i) (by omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private def c1_liftB4 (p : ℕ × ℕ × ℕ × ℕ) (hp : c1_validP4 p = true) : Equiv.Perm (Fin 10) where
  toFun k :=
    if hk : 6 ≤ k.val then
      ⟨6 + c1_applyP4 (c1_inv4 p) (k.val - 6), by
        have := (c1_validP4_spec hp (i := k.val - 6) (by omega)).2.1
        omega⟩
    else k
  invFun k :=
    if hk : 6 ≤ k.val then
      ⟨6 + c1_applyP4 p (k.val - 6), by
        have := (c1_validP4_spec hp (i := k.val - 6) (by omega)).1
        omega⟩
    else k
  left_inv k := by
    by_cases hk : 6 ≤ k.val
    · apply Fin.ext
      have hspec := c1_validP4_spec hp (i := k.val - 6) (by omega)
      have h1 : 6 ≤ 6 + c1_applyP4 (c1_inv4 p) (k.val - 6) := by omega
      simp only [dif_pos hk, dif_pos h1, Nat.add_sub_cancel_left, hspec.2.2.2]
      omega
    · simp only [dif_neg hk]
  right_inv k := by
    by_cases hk : 6 ≤ k.val
    · apply Fin.ext
      have hspec := c1_validP4_spec hp (i := k.val - 6) (by omega)
      have h1 : 6 ≤ 6 + c1_applyP4 p (k.val - 6) := by omega
      simp only [dif_pos hk, dif_pos h1, Nat.add_sub_cancel_left, hspec.2.2.1]
      omega
    · simp only [dif_neg hk]

private def c1_maskB105 (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj] : ℕ :=
  c1_packBits [
    decide (G.Adj ⟨6, by omega⟩ ⟨7, by omega⟩),
    decide (G.Adj ⟨6, by omega⟩ ⟨8, by omega⟩),
    decide (G.Adj ⟨6, by omega⟩ ⟨9, by omega⟩),
    decide (G.Adj ⟨7, by omega⟩ ⟨8, by omega⟩),
    decide (G.Adj ⟨7, by omega⟩ ⟨9, by omega⟩),
    decide (G.Adj ⟨8, by omega⟩ ⟨9, by omega⟩)
  ]

private lemma c1_maskB105_lt (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj] :
    c1_maskB105 G < 64 := by
  unfold c1_maskB105
  exact c1_packBits_lt_of_len _ 6 rfl

private def c1_row105 (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj] (i : Fin 5) : ℕ :=
  c1_packBits [
    decide (G.Adj ⟨1 + i.val, by omega⟩ ⟨6, by omega⟩),
    decide (G.Adj ⟨1 + i.val, by omega⟩ ⟨7, by omega⟩),
    decide (G.Adj ⟨1 + i.val, by omega⟩ ⟨8, by omega⟩),
    decide (G.Adj ⟨1 + i.val, by omega⟩ ⟨9, by omega⟩)
  ]

private lemma c1_row105_lt (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj] (i : Fin 5) :
    c1_row105 G i < 16 := by
  unfold c1_row105
  exact c1_packBits_lt_of_len _ 4 rfl

private lemma c1_bit_maskB105 (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    {a b : ℕ} (hab : a < b) (hb : b < 4) :
    (c1_bit (c1_maskB105 G) (c1_pairIdx4 a b) == 1) =
      decide (G.Adj ⟨6 + a, by omega⟩ ⟨6 + b, by omega⟩) := by
  have ha : a < 3 := by omega
  interval_cases a <;> interval_cases b
  all_goals first
    | omega
    | (rw [c1_maskB105, c1_bit_packBits, c1_ite_one_beq_one]; rfl)

private lemma c1_bit4Sym_maskB105 (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    {a b : ℕ} (ha : a < 4) (hb : b < 4) (hne : a ≠ b) :
    c1_bit4Sym (c1_maskB105 G) a b = decide (G.Adj ⟨6 + a, by omega⟩ ⟨6 + b, by omega⟩) := by
  unfold c1_bit4Sym
  split_ifs with hlt
  · exact c1_bit_maskB105 G hlt hb
  · exact (c1_bit_maskB105 G (by omega) ha).trans (decide_eq_decide.mpr (G.adj_comm _ _))

private lemma c1_maskB105_liftB4 (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    (p : ℕ × ℕ × ℕ × ℕ) (hp : c1_validP4 p = true)
    [DecidableRel (c1_pullback (c1_liftB4 p hp) G).Adj] :
    c1_maskB105 (c1_pullback (c1_liftB4 p hp) G) = c1_permMask4 (c1_maskB105 G) p := by
  have hlt : ∀ i < 4, c1_applyP4 p i < 4 := fun i hi => (c1_validP4_spec hp hi).1
  have hinj : ∀ i j, i < 4 → j < 4 → i ≠ j → c1_applyP4 p i ≠ c1_applyP4 p j := by
    intro i j hi hj hij heq
    have hi' := (c1_validP4_spec hp hi).2.2.1
    have hj' := (c1_validP4_spec hp hj).2.2.1
    exact hij (by rw [← hi', heq, hj'])
  have hstep : ∀ (i j : ℕ) (hi : i < 4) (hj : j < 4) (hij : i ≠ j),
      decide ((c1_pullback (c1_liftB4 p hp) G).Adj ⟨6 + i, by omega⟩ ⟨6 + j, by omega⟩) =
        c1_bit4Sym (c1_maskB105 G) (c1_applyP4 p i) (c1_applyP4 p j) := by
    intro i j hi hj hij
    rw [c1_bit4Sym_maskB105 G (hlt i hi) (hlt j hj) (hinj i j hi hj hij)]
    apply decide_eq_decide.mpr
    change G.Adj ((c1_liftB4 p hp).symm ⟨6 + i, by omega⟩)
      ((c1_liftB4 p hp).symm ⟨6 + j, by omega⟩) ↔ _
    have h6i : 6 ≤ 6 + i := by omega
    have h6j : 6 ≤ 6 + j := by omega
    simp only [c1_liftB4, Equiv.coe_fn_symm_mk, dif_pos h6i, dif_pos h6j, Nat.add_sub_cancel_left]
  unfold c1_maskB105 c1_permMask4
  congr 1
  refine List.ext_getElem (by rfl) fun k hk1 _ => ?_
  have h01 := hstep 0 1 (by omega) (by omega) (by omega)
  have h02 := hstep 0 2 (by omega) (by omega) (by omega)
  have h03 := hstep 0 3 (by omega) (by omega) (by omega)
  have h12 := hstep 1 2 (by omega) (by omega) (by omega)
  have h13 := hstep 1 3 (by omega) (by omega) (by omega)
  have h23 := hstep 2 3 (by omega) (by omega) (by omega)
  simp only [c1_applyP4] at h01 h02 h03 h12 h13 h23
  simp only [List.length_cons, List.length_nil] at hk1
  rcases k with _ | _ | _ | _ | _ | _ | k
  · exact h01
  · exact h02
  · exact h03
  · exact h12
  · exact h13
  · exact h23
  · omega

private lemma c1_getRow5_apply (f : Fin 5 → ℕ) {i : ℕ} (hi : i < 5) :
    c1_getRow5 (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩)
      (f ⟨3, by omega⟩) (f ⟨4, by omega⟩) i = f ⟨i, hi⟩ := by
  interval_cases i <;> rfl

private lemma c1_bit_maskA {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 6 ≤ n)
    {u v : ℕ} (hu1 : 1 ≤ u) (huv : u < v) (hv5 : v ≤ 5) :
    (c1_bit (c1_maskA G hn) (c1_pairIdx5 (u - 1) (v - 1)) == 1) =
      decide (G.Adj ⟨u, by omega⟩ ⟨v, by omega⟩) := by
  have hu4 : u ≤ 4 := by omega
  interval_cases u <;> interval_cases v
  all_goals first
    | omega
    | (rw [c1_maskA, c1_bit_packBits, c1_ite_one_beq_one]; rfl)

private lemma c1_bit_packBits_zero (b : Bool) (bs : List Bool) :
    c1_bit (c1_packBits (b :: bs)) 0 = if b then 1 else 0 :=
  c1_bit_packBits (b :: bs) 0

private lemma c1_bit_packBits_succ (b : Bool) (bs : List Bool) (k : ℕ) :
    c1_bit (c1_packBits (b :: bs)) (k + 1) = c1_bit (c1_packBits bs) k := by
  rw [c1_bit_packBits, c1_bit_packBits]; rfl

private lemma c1_bit_row85_val (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj]
    (i : Fin 5) {j : ℕ} (hj : j < 2) :
    c1_bit (c1_row85 G i) j = if G.Adj ⟨1 + i.val, by omega⟩ ⟨6 + j, by omega⟩ then 1 else 0 := by
  interval_cases j
  · simp only [c1_row85, c1_bit_packBits_zero, decide_eq_true_eq]
  · simp only [c1_row85, c1_bit_packBits_succ, c1_bit_packBits_zero, decide_eq_true_eq]

private lemma c1_bit_row105_val (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    (i : Fin 5) {j : ℕ} (hj : j < 4) :
    c1_bit (c1_row105 G i) j = if G.Adj ⟨1 + i.val, by omega⟩ ⟨6 + j, by omega⟩ then 1 else 0 := by
  interval_cases j
  · simp only [c1_row105, c1_bit_packBits_zero, decide_eq_true_eq]
  · simp only [c1_row105, c1_bit_packBits_succ, c1_bit_packBits_zero, decide_eq_true_eq]
  · simp only [c1_row105, c1_bit_packBits_succ, c1_bit_packBits_zero, decide_eq_true_eq]
  · simp only [c1_row105, c1_bit_packBits_succ, c1_bit_packBits_zero, decide_eq_true_eq]

private lemma c1_pop2_row85 (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj] (i : Fin 5) :
    c1_pop2 (c1_row85 G i) =
      (if G.Adj ⟨1 + i.val, by omega⟩ ⟨6, by omega⟩ then 1 else 0) +
      (if G.Adj ⟨1 + i.val, by omega⟩ ⟨7, by omega⟩ then 1 else 0) := by
  unfold c1_pop2
  rw [c1_bit_row85_val G i (by omega), c1_bit_row85_val G i (by omega)]

private lemma c1_pop4_row105 (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj] (i : Fin 5) :
    c1_pop4 (c1_row105 G i) =
      (if G.Adj ⟨1 + i.val, by omega⟩ ⟨6, by omega⟩ then 1 else 0) +
      (if G.Adj ⟨1 + i.val, by omega⟩ ⟨7, by omega⟩ then 1 else 0) +
      (if G.Adj ⟨1 + i.val, by omega⟩ ⟨8, by omega⟩ then 1 else 0) +
      (if G.Adj ⟨1 + i.val, by omega⟩ ⟨9, by omega⟩ then 1 else 0) := by
  unfold c1_pop4
  rw [c1_bit_row105_val G i (by omega), c1_bit_row105_val G i (by omega),
    c1_bit_row105_val G i (by omega), c1_bit_row105_val G i (by omega)]

private lemma c1_col_row85 (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj] {j : ℕ} (hj : j < 2) :
    c1_bit (c1_row85 G ⟨0, by omega⟩) j + c1_bit (c1_row85 G ⟨1, by omega⟩) j +
    c1_bit (c1_row85 G ⟨2, by omega⟩) j + c1_bit (c1_row85 G ⟨3, by omega⟩) j +
    c1_bit (c1_row85 G ⟨4, by omega⟩) j =
      (if G.Adj ⟨6 + j, by omega⟩ ⟨1, by omega⟩ then 1 else 0) +
      (if G.Adj ⟨6 + j, by omega⟩ ⟨2, by omega⟩ then 1 else 0) +
      (if G.Adj ⟨6 + j, by omega⟩ ⟨3, by omega⟩ then 1 else 0) +
      (if G.Adj ⟨6 + j, by omega⟩ ⟨4, by omega⟩ then 1 else 0) +
      (if G.Adj ⟨6 + j, by omega⟩ ⟨5, by omega⟩ then 1 else 0) := by
  rw [c1_bit_row85_val G ⟨0, by omega⟩ hj, c1_bit_row85_val G ⟨1, by omega⟩ hj,
    c1_bit_row85_val G ⟨2, by omega⟩ hj, c1_bit_row85_val G ⟨3, by omega⟩ hj,
    c1_bit_row85_val G ⟨4, by omega⟩ hj,
    c1_ite_adj_comm G ⟨6 + j, by omega⟩ ⟨1, by omega⟩,
    c1_ite_adj_comm G ⟨6 + j, by omega⟩ ⟨2, by omega⟩,
    c1_ite_adj_comm G ⟨6 + j, by omega⟩ ⟨3, by omega⟩,
    c1_ite_adj_comm G ⟨6 + j, by omega⟩ ⟨4, by omega⟩,
    c1_ite_adj_comm G ⟨6 + j, by omega⟩ ⟨5, by omega⟩]
  rfl

private lemma c1_col_row105 (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj] (j : Fin 4) :
    c1_bit (c1_row105 G ⟨0, by omega⟩) j.val + c1_bit (c1_row105 G ⟨1, by omega⟩) j.val +
    c1_bit (c1_row105 G ⟨2, by omega⟩) j.val + c1_bit (c1_row105 G ⟨3, by omega⟩) j.val +
    c1_bit (c1_row105 G ⟨4, by omega⟩) j.val =
      (if G.Adj ⟨6 + j.val, by omega⟩ ⟨1, by omega⟩ then 1 else 0) +
      (if G.Adj ⟨6 + j.val, by omega⟩ ⟨2, by omega⟩ then 1 else 0) +
      (if G.Adj ⟨6 + j.val, by omega⟩ ⟨3, by omega⟩ then 1 else 0) +
      (if G.Adj ⟨6 + j.val, by omega⟩ ⟨4, by omega⟩ then 1 else 0) +
      (if G.Adj ⟨6 + j.val, by omega⟩ ⟨5, by omega⟩ then 1 else 0) := by
  rw [c1_bit_row105_val G ⟨0, by omega⟩ j.isLt, c1_bit_row105_val G ⟨1, by omega⟩ j.isLt,
    c1_bit_row105_val G ⟨2, by omega⟩ j.isLt, c1_bit_row105_val G ⟨3, by omega⟩ j.isLt,
    c1_bit_row105_val G ⟨4, by omega⟩ j.isLt,
    c1_ite_adj_comm G ⟨6 + j.val, by omega⟩ ⟨1, by omega⟩,
    c1_ite_adj_comm G ⟨6 + j.val, by omega⟩ ⟨2, by omega⟩,
    c1_ite_adj_comm G ⟨6 + j.val, by omega⟩ ⟨3, by omega⟩,
    c1_ite_adj_comm G ⟨6 + j.val, by omega⟩ ⟨4, by omega⟩,
    c1_ite_adj_comm G ⟨6 + j.val, by omega⟩ ⟨5, by omega⟩]
  rfl

private lemma c1_degA_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 6 ≤ n)
    (i : Fin 5) :
    c1_degA (c1_maskA G hn) i.val =
      (if G.Adj ⟨1 + i.val, by omega⟩ ⟨1, by omega⟩ then 1 else 0) +
      (if G.Adj ⟨1 + i.val, by omega⟩ ⟨2, by omega⟩ then 1 else 0) +
      (if G.Adj ⟨1 + i.val, by omega⟩ ⟨3, by omega⟩ then 1 else 0) +
      (if G.Adj ⟨1 + i.val, by omega⟩ ⟨4, by omega⟩ then 1 else 0) +
      (if G.Adj ⟨1 + i.val, by omega⟩ ⟨5, by omega⟩ then 1 else 0) := by
  rcases i with ⟨i, hi⟩
  interval_cases i
  · simp only [c1_degA, c1_maskA, c1_bit_packBits_succ, c1_bit_packBits_zero, decide_eq_true_eq]
    rw [c1_ite_adj_self G ⟨1, by omega⟩, zero_add]
  · simp only [c1_degA, c1_maskA, c1_bit_packBits_succ, c1_bit_packBits_zero, decide_eq_true_eq]
    rw [c1_ite_adj_self G ⟨2, by omega⟩, c1_ite_adj_comm G ⟨2, by omega⟩ ⟨1, by omega⟩, add_zero]
  · simp only [c1_degA, c1_maskA, c1_bit_packBits_succ, c1_bit_packBits_zero, decide_eq_true_eq]
    rw [c1_ite_adj_self G ⟨3, by omega⟩, c1_ite_adj_comm G ⟨3, by omega⟩ ⟨1, by omega⟩,
      c1_ite_adj_comm G ⟨3, by omega⟩ ⟨2, by omega⟩, add_zero]
  · simp only [c1_degA, c1_maskA, c1_bit_packBits_succ, c1_bit_packBits_zero, decide_eq_true_eq]
    rw [c1_ite_adj_self G ⟨4, by omega⟩, c1_ite_adj_comm G ⟨4, by omega⟩ ⟨1, by omega⟩,
      c1_ite_adj_comm G ⟨4, by omega⟩ ⟨2, by omega⟩,
      c1_ite_adj_comm G ⟨4, by omega⟩ ⟨3, by omega⟩, add_zero]
  · simp only [c1_degA, c1_maskA, c1_bit_packBits_succ, c1_bit_packBits_zero, decide_eq_true_eq]
    rw [c1_ite_adj_self G ⟨5, by omega⟩, c1_ite_adj_comm G ⟨5, by omega⟩ ⟨1, by omega⟩,
      c1_ite_adj_comm G ⟨5, by omega⟩ ⟨2, by omega⟩,
      c1_ite_adj_comm G ⟨5, by omega⟩ ⟨3, by omega⟩,
      c1_ite_adj_comm G ⟨5, by omega⟩ ⟨4, by omega⟩, add_zero]

private lemma c1_degB4_eq_sum (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj] (j : Fin 4) :
    c1_degB4 (c1_maskB105 G) j.val =
      (if G.Adj ⟨6 + j.val, by omega⟩ ⟨6, by omega⟩ then 1 else 0) +
      (if G.Adj ⟨6 + j.val, by omega⟩ ⟨7, by omega⟩ then 1 else 0) +
      (if G.Adj ⟨6 + j.val, by omega⟩ ⟨8, by omega⟩ then 1 else 0) +
      (if G.Adj ⟨6 + j.val, by omega⟩ ⟨9, by omega⟩ then 1 else 0) := by
  rcases j with ⟨j, hj⟩
  interval_cases j
  · simp only [c1_degB4, c1_maskB105, c1_bit_packBits_succ, c1_bit_packBits_zero, decide_eq_true_eq]
    rw [c1_ite_adj_self G ⟨6, by omega⟩, zero_add]
  · simp only [c1_degB4, c1_maskB105, c1_bit_packBits_succ, c1_bit_packBits_zero, decide_eq_true_eq]
    rw [c1_ite_adj_self G ⟨7, by omega⟩, c1_ite_adj_comm G ⟨7, by omega⟩ ⟨6, by omega⟩, add_zero]
  · simp only [c1_degB4, c1_maskB105, c1_bit_packBits_succ, c1_bit_packBits_zero, decide_eq_true_eq]
    rw [c1_ite_adj_self G ⟨8, by omega⟩, c1_ite_adj_comm G ⟨8, by omega⟩ ⟨6, by omega⟩,
      c1_ite_adj_comm G ⟨8, by omega⟩ ⟨7, by omega⟩, add_zero]
  · simp only [c1_degB4, c1_maskB105, c1_bit_packBits_succ, c1_bit_packBits_zero, decide_eq_true_eq]
    rw [c1_ite_adj_self G ⟨9, by omega⟩, c1_ite_adj_comm G ⟨9, by omega⟩ ⟨6, by omega⟩,
      c1_ite_adj_comm G ⟨9, by omega⟩ ⟨7, by omega⟩,
      c1_ite_adj_comm G ⟨9, by omega⟩ ⟨8, by omega⟩, add_zero]

private lemma decomp_8_5 {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 8) (hreg : ∀ v, G.degree v = 5) :
    HasLinearForestDecomposition G 3 := by
  classical
  obtain ⟨G1, _, hreg1, h01, hback1⟩ := c1_norm_5reg G 2 hcard hreg
  let π : Equiv.Perm (Fin 5) := Tuple.sort (c1_row85 G1)
  let eA : Equiv.Perm (Fin 8) := c1_liftA 2 π
  let G2 : SimpleGraph (Fin 8) := c1_pullback eA G1
  apply hback1
  apply decomp_of_equiv eA (c1_pullback_adj_iff eA G1)
  have hreg2 : ∀ v : Fin 8, G2.degree v = 5 := fun v => by
    rw [c1_pullback_degree eA G1 v]; exact hreg1 _
  have h02 : ∀ v : Fin 8, G2.Adj ⟨0, by omega⟩ v ↔ 1 ≤ v.val ∧ v.val ≤ 5 := by
    intro v
    change G1.Adj (eA.symm ⟨0, by omega⟩) (eA.symm v) ↔ _
    have h0fix : eA.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      simp [eA, c1_liftA]
    rw [h0fix, h01]
    by_cases hv : 1 ≤ v.val ∧ v.val ≤ 5
    · simp only [eA, c1_liftA, Equiv.coe_fn_symm_mk, dif_pos hv]
      omega
    · simp only [eA, c1_liftA, Equiv.coe_fn_symm_mk, dif_neg hv]
  have hrow2 : ∀ i : Fin 5, c1_row85 G2 i = c1_row85 G1 (π i) := by
    intro i
    simp only [c1_row85]
    congr 1
    have hi : 1 ≤ 1 + i.val ∧ 1 + i.val ≤ 5 := by omega
    have h6 : ¬ (1 ≤ (6 : ℕ) ∧ (6 : ℕ) ≤ 5) := by omega
    have h7 : ¬ (1 ≤ (7 : ℕ) ∧ (7 : ℕ) ≤ 5) := by omega
    have hadj6 : G2.Adj ⟨1 + i.val, by omega⟩ ⟨6, by omega⟩ ↔
        G1.Adj ⟨1 + (π i).val, by omega⟩ ⟨6, by omega⟩ := by
      change G1.Adj (eA.symm ⟨1 + i.val, by omega⟩) (eA.symm ⟨6, by omega⟩) ↔ _
      simp only [eA, c1_liftA, Equiv.coe_fn_symm_mk, dif_pos hi, dif_neg h6,
        Nat.add_sub_cancel_left, Fin.eta]
    have hadj7 : G2.Adj ⟨1 + i.val, by omega⟩ ⟨7, by omega⟩ ↔
        G1.Adj ⟨1 + (π i).val, by omega⟩ ⟨7, by omega⟩ := by
      change G1.Adj (eA.symm ⟨1 + i.val, by omega⟩) (eA.symm ⟨7, by omega⟩) ↔ _
      simp only [eA, c1_liftA, Equiv.coe_fn_symm_mk, dif_pos hi, dif_neg h7,
        Nat.add_sub_cancel_left, Fin.eta]
    simp only [hadj6, hadj7]
  have hmono : Monotone (c1_row85 G2) := by
    intro i j hij
    rw [hrow2 i, hrow2 j]
    exact Tuple.monotone_sort (c1_row85 G1) hij
  set mB := c1_maskB85 G2
  set r0 := c1_row85 G2 ⟨0, by omega⟩
  set r1 := c1_row85 G2 ⟨1, by omega⟩
  set r2 := c1_row85 G2 ⟨2, by omega⟩
  set r3 := c1_row85 G2 ⟨3, by omega⟩
  set r4 := c1_row85 G2 ⟨4, by omega⟩
  set mA := c1_maskA G2 (by omega)
  have hmB : mB < 2 := by simp only [mB, c1_maskB85]; split_ifs <;> omega
  have hr4 : r4 < 4 := c1_row85_lt G2 ⟨4, by omega⟩
  have hmA : mA < 1024 := c1_maskA_lt G2 (by omega)
  have h01' : r0 ≤ r1 := hmono (Fin.mk_le_mk.mpr (by omega))
  have h12' : r1 ≤ r2 := hmono (Fin.mk_le_mk.mpr (by omega))
  have h23' : r2 ≤ r3 := hmono (Fin.mk_le_mk.mpr (by omega))
  have h34' : r3 ≤ r4 := hmono (Fin.mk_le_mk.mpr (by omega))
  have hdegEq : ∀ v : Fin 8, ∑ w : Fin 8, (if G2.Adj v w then 1 else 0) = 5 := fun v => by
    rw [← c1_degree_eq_sum]; exact hreg2 v
  have hc0 : c1_bit r0 0 + c1_bit r1 0 + c1_bit r2 0 + c1_bit r3 0 + c1_bit r4 0 + mB = 5 := by
    have h6 := hdegEq ⟨6, by omega⟩
    rw [c1_sum_fin8] at h6
    have h60 : ¬ G2.Adj ⟨6, by omega⟩ ⟨0, by omega⟩ := fun h => by
      have hm := (h02 ⟨6, by omega⟩).mp h.symm
      dsimp only at hm; omega
    simp only [h60, ↓reduceIte, zero_add] at h6
    rw [c1_ite_adj_self G2 ⟨6, by omega⟩, add_zero] at h6
    rw [c1_col_row85 G2 (j := 0) (by omega)]
    exact h6
  have hc1 : c1_bit r0 1 + c1_bit r1 1 + c1_bit r2 1 + c1_bit r3 1 + c1_bit r4 1 + mB = 5 := by
    have h7 := hdegEq ⟨7, by omega⟩
    rw [c1_sum_fin8] at h7
    have h70 : ¬ G2.Adj ⟨7, by omega⟩ ⟨0, by omega⟩ := fun h => by
      have hm := (h02 ⟨7, by omega⟩).mp h.symm
      dsimp only at hm; omega
    simp only [h70, ↓reduceIte, zero_add] at h7
    rw [c1_ite_adj_self G2 ⟨7, by omega⟩, add_zero,
      c1_ite_adj_comm G2 ⟨7, by omega⟩ ⟨6, by omega⟩] at h7
    rw [c1_col_row85 G2 (j := 1) (by omega)]
    exact h7
  have hdA : ∀ i : Fin 5, 1 + c1_degA mA i.val + c1_pop2 (c1_row85 G2 i) = 5 := by
    intro i
    have hi := hdegEq ⟨1 + i.val, by omega⟩
    rw [c1_sum_fin8] at hi
    have h0i : G2.Adj ⟨1 + i.val, by omega⟩ ⟨0, by omega⟩ :=
      ((h02 ⟨1 + i.val, by omega⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩).symm
    simp only [h0i, ↓reduceIte] at hi
    rw [c1_degA_eq_sum G2 (by omega) i, c1_pop2_row85 G2 i]
    omega
  have hadj : ∀ (u v : Fin 8), u.val < v.val →
      (c1_adj85 mB r0 r1 r2 r3 r4 mA u.val v.val = true ↔ G2.Adj u v) := by
    intro u v huv
    by_cases hu0 : u.val = 0
    · have hu : u = ⟨0, by omega⟩ := Fin.ext hu0
      rw [hu] at huv ⊢
      simp only [c1_adj85, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq, h02]
      exact ⟨fun hv => ⟨by dsimp at huv; omega, hv⟩, fun hv => hv.2⟩
    · have hu0b : (u.val == 0) = false := beq_false_of_ne hu0
      by_cases hv5 : v.val ≤ 5
      · simp only [c1_adj85, hu0b, Bool.false_eq_true, ↓reduceIte, hv5]
        rw [c1_bit_maskA G2 (by omega) (by omega) huv hv5, decide_eq_true_eq]
      · by_cases hu5 : u.val ≤ 5
        · simp only [c1_adj85, hu0b, Bool.false_eq_true, ↓reduceIte, hv5, hu5]
          rw [c1_getRow5_apply (c1_row85 G2) (i := u.val - 1) (by omega)]
          rw [c1_bit_row85_val G2 ⟨u.val - 1, by omega⟩ (j := v.val - 6) (by omega)]
          have hu' : (⟨1 + (u.val - 1), by omega⟩ : Fin 8) = u :=
            Fin.ext (by dsimp; omega)
          have hv' : (⟨6 + (v.val - 6), by omega⟩ : Fin 8) = v :=
            Fin.ext (by dsimp; omega)
          rw [hu', hv']
          by_cases h : G2.Adj u v
          · simp only [if_pos h]
            exact ⟨fun _ => h, fun _ => rfl⟩
          · simp only [if_neg h]
            exact ⟨fun h0 => absurd h0 (by decide), fun h1 => absurd h1 h⟩
        · simp only [c1_adj85, hu0b, Bool.false_eq_true, ↓reduceIte, hv5, hu5]
          have hu' : u = ⟨6, by omega⟩ :=
            Fin.ext (by dsimp only; have := u.isLt; have := v.isLt; omega)
          have hv' : v = ⟨7, by omega⟩ :=
            Fin.ext (by dsimp only; have := u.isLt; have := v.isLt; omega)
          rw [hu', hv']
          simp only [mB, c1_maskB85]
          by_cases h : G2.Adj ⟨6, by omega⟩ ⟨7, by omega⟩
          · simp only [if_pos h]
            exact ⟨fun _ => h, fun _ => rfl⟩
          · simp only [if_neg h]
            exact ⟨fun h0 => absurd h0 (by decide), fun h1 => absurd h1 h⟩
  have hok := c1_check85_sound hmB hr4 hmA h01' h12' h23' h34' hc0 hc1
    (hdA ⟨0, by omega⟩) (hdA ⟨1, by omega⟩) (hdA ⟨2, by omega⟩)
    (hdA ⟨3, by omega⟩) (hdA ⟨4, by omega⟩)
  unfold c1_verify85 at hok
  rcases h : lookupW3 tree85 (c1_key85 mB r0 r1 r2 r3 r4 mA) with ⟨w0, w1, w2⟩
  rw [h] at hok
  exact decomp_of_verifyWitness G2 (c1_adj85 mB r0 r1 r2 r3 r4 mA)
    (c1_ws3 w0 w1 w2) hadj hok

private lemma decomp_10_5 {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10) (hreg : ∀ v, G.degree v = 5) :
    HasLinearForestDecomposition G 3 := by
  classical
  obtain ⟨G1, _, hreg1, h01, hback1⟩ := c1_norm_5reg G 4 hcard hreg
  obtain ⟨p, hp, hcanon⟩ := c1_exists_canonP4 (c1_maskB105_lt G1)
  let eB : Equiv.Perm (Fin 10) := c1_liftB4 p hp
  let G2 : SimpleGraph (Fin 10) := c1_pullback eB G1
  have hreg2 : ∀ v : Fin 10, G2.degree v = 5 := fun v => by
    rw [c1_pullback_degree eB G1 v]; exact hreg1 _
  have h02 : ∀ v : Fin 10, G2.Adj ⟨0, by omega⟩ v ↔ 1 ≤ v.val ∧ v.val ≤ 5 := by
    intro v
    change G1.Adj (eB.symm ⟨0, by omega⟩) (eB.symm v) ↔ _
    have h0fix : eB.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := by simp [eB, c1_liftB4]
    rw [h0fix, h01]
    by_cases hv : 6 ≤ v.val
    · have hspec := (c1_validP4_spec hp (i := v.val - 6) (by omega)).1
      simp only [eB, c1_liftB4, Equiv.coe_fn_symm_mk, dif_pos hv]
      omega
    · simp only [eB, c1_liftB4, Equiv.coe_fn_symm_mk, dif_neg hv]
  have hmB2 : c1_maskB105 G2 ∈ canon4List := by
    rw [c1_maskB105_liftB4 G1 p hp]
    exact hcanon
  let π : Equiv.Perm (Fin 5) := Tuple.sort (c1_row105 G2)
  let eA : Equiv.Perm (Fin 10) := c1_liftA 4 π
  let G3 : SimpleGraph (Fin 10) := c1_pullback eA G2
  apply hback1
  apply decomp_of_equiv eB (c1_pullback_adj_iff eB G1)
  apply decomp_of_equiv eA (c1_pullback_adj_iff eA G2)
  have hreg3 : ∀ v : Fin 10, G3.degree v = 5 := fun v => by
    rw [c1_pullback_degree eA G2 v]; exact hreg2 _
  have h03 : ∀ v : Fin 10, G3.Adj ⟨0, by omega⟩ v ↔ 1 ≤ v.val ∧ v.val ≤ 5 := by
    intro v
    change G2.Adj (eA.symm ⟨0, by omega⟩) (eA.symm v) ↔ _
    have h0fix : eA.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := by simp [eA, c1_liftA]
    rw [h0fix, h02]
    by_cases hv : 1 ≤ v.val ∧ v.val ≤ 5
    · simp only [eA, c1_liftA, Equiv.coe_fn_symm_mk, dif_pos hv]
      omega
    · simp only [eA, c1_liftA, Equiv.coe_fn_symm_mk, dif_neg hv]
  have hmB3_eq : c1_maskB105 G3 = c1_maskB105 G2 := by
    unfold c1_maskB105
    congr 1
  have hmB3 : c1_maskB105 G3 ∈ canon4List := hmB3_eq ▸ hmB2
  have hrow3 : ∀ i : Fin 5, c1_row105 G3 i = c1_row105 G2 (π i) := by
    intro i
    simp only [c1_row105]
    congr 1
    have hi : 1 ≤ 1 + i.val ∧ 1 + i.val ≤ 5 := by omega
    have hfix : ∀ (k : ℕ) (hk : k < 10), 6 ≤ k → eA.symm ⟨k, hk⟩ = ⟨k, hk⟩ := by
      intro k hk h6
      have hn : ¬ (1 ≤ k ∧ k ≤ 5) := by omega
      simp [eA, c1_liftA, dif_neg hn]
    have hadj : ∀ (k : ℕ) (hk : k < 10), 6 ≤ k →
        (G3.Adj ⟨1 + i.val, by omega⟩ ⟨k, hk⟩ ↔ G2.Adj ⟨1 + (π i).val, by omega⟩ ⟨k, hk⟩) := by
      intro k hk h6
      change G2.Adj (eA.symm ⟨1 + i.val, by omega⟩) (eA.symm ⟨k, hk⟩) ↔ _
      rw [hfix k hk h6]
      simp only [eA, c1_liftA, Equiv.coe_fn_symm_mk, dif_pos hi, Nat.add_sub_cancel_left, Fin.eta]
    simp only [hadj 6 (by omega) (by omega), hadj 7 (by omega) (by omega),
      hadj 8 (by omega) (by omega), hadj 9 (by omega) (by omega)]
  have hmono : Monotone (c1_row105 G3) := by
    intro i j hij
    rw [hrow3 i, hrow3 j]
    exact Tuple.monotone_sort (c1_row105 G2) hij
  set mB := c1_maskB105 G3
  set r0 := c1_row105 G3 ⟨0, by omega⟩
  set r1 := c1_row105 G3 ⟨1, by omega⟩
  set r2 := c1_row105 G3 ⟨2, by omega⟩
  set r3 := c1_row105 G3 ⟨3, by omega⟩
  set r4 := c1_row105 G3 ⟨4, by omega⟩
  set mA := c1_maskA G3 (by omega)
  have hr4 : r4 < 16 := c1_row105_lt G3 ⟨4, by omega⟩
  have hmA : mA < 1024 := c1_maskA_lt G3 (by omega)
  have h01' : r0 ≤ r1 := hmono (Fin.mk_le_mk.mpr (by omega))
  have h12' : r1 ≤ r2 := hmono (Fin.mk_le_mk.mpr (by omega))
  have h23' : r2 ≤ r3 := hmono (Fin.mk_le_mk.mpr (by omega))
  have h34' : r3 ≤ r4 := hmono (Fin.mk_le_mk.mpr (by omega))
  have hdegEq : ∀ v : Fin 10, ∑ w : Fin 10, (if G3.Adj v w then 1 else 0) = 5 := fun v => by
    rw [← c1_degree_eq_sum]; exact hreg3 v
  have hcB : ∀ j : Fin 4,
      c1_bit r0 j.val + c1_bit r1 j.val + c1_bit r2 j.val + c1_bit r3 j.val + c1_bit r4 j.val +
        c1_degB4 mB j.val = 5 := by
    intro j
    have hj := hdegEq ⟨6 + j.val, by omega⟩
    rw [c1_sum_fin10] at hj
    have h0j : ¬ G3.Adj ⟨6 + j.val, by omega⟩ ⟨0, by omega⟩ := fun h => by
      have hm := (h03 ⟨6 + j.val, by omega⟩).mp h.symm
      dsimp only at hm; omega
    simp only [h0j, ↓reduceIte, zero_add] at hj
    rw [c1_col_row105 G3 j, c1_degB4_eq_sum G3 j]
    omega
  have hdA : ∀ i : Fin 5, 1 + c1_degA mA i.val + c1_pop4 (c1_row105 G3 i) = 5 := by
    intro i
    have hi := hdegEq ⟨1 + i.val, by omega⟩
    rw [c1_sum_fin10] at hi
    have h0i : G3.Adj ⟨1 + i.val, by omega⟩ ⟨0, by omega⟩ :=
      ((h03 ⟨1 + i.val, by omega⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩).symm
    simp only [h0i, ↓reduceIte] at hi
    rw [c1_degA_eq_sum G3 (by omega) i, c1_pop4_row105 G3 i]
    omega
  have hadj : ∀ (u v : Fin 10), u.val < v.val →
      (c1_adj105 mB r0 r1 r2 r3 r4 mA u.val v.val = true ↔ G3.Adj u v) := by
    intro u v huv
    by_cases hu0 : u.val = 0
    · have hu : u = ⟨0, by omega⟩ := Fin.ext hu0
      rw [hu] at huv ⊢
      simp only [c1_adj105, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq, h03]
      exact ⟨fun hv => ⟨by dsimp at huv; omega, hv⟩, fun hv => hv.2⟩
    · have hu0b : (u.val == 0) = false := beq_false_of_ne hu0
      by_cases hv5 : v.val ≤ 5
      · simp only [c1_adj105, hu0b, Bool.false_eq_true, ↓reduceIte, hv5]
        rw [c1_bit_maskA G3 (by omega) (by omega) huv hv5, decide_eq_true_eq]
      · by_cases hu5 : u.val ≤ 5
        · simp only [c1_adj105, hu0b, Bool.false_eq_true, ↓reduceIte, hv5, hu5]
          rw [c1_getRow5_apply (c1_row105 G3) (i := u.val - 1) (by omega)]
          rw [c1_bit_row105_val G3 ⟨u.val - 1, by omega⟩ (j := v.val - 6) (by omega)]
          have hu' : (⟨1 + (u.val - 1), by omega⟩ : Fin 10) = u :=
            Fin.ext (by dsimp; omega)
          have hv' : (⟨6 + (v.val - 6), by omega⟩ : Fin 10) = v :=
            Fin.ext (by dsimp; omega)
          rw [hu', hv']
          by_cases h : G3.Adj u v
          · simp only [if_pos h]
            exact ⟨fun _ => h, fun _ => rfl⟩
          · simp only [if_neg h]
            exact ⟨fun h0 => absurd h0 (by decide), fun h1 => absurd h1 h⟩
        · simp only [c1_adj105, hu0b, Bool.false_eq_true, ↓reduceIte, hv5, hu5]
          have hlt : u.val - 6 < v.val - 6 := by omega
          have hsym : c1_bit4Sym mB (u.val - 6) (v.val - 6) =
              (c1_bit mB (c1_pairIdx4 (u.val - 6) (v.val - 6)) == 1) := by
            simp only [c1_bit4Sym, if_pos hlt]
          rw [← hsym, c1_bit4Sym_maskB105 G3 (by omega) (by omega) (by omega), decide_eq_true_eq]
          have hu' : (⟨6 + (u.val - 6), by omega⟩ : Fin 10) = u :=
            Fin.ext (by dsimp; omega)
          have hv' : (⟨6 + (v.val - 6), by omega⟩ : Fin 10) = v :=
            Fin.ext (by dsimp; omega)
          rw [hu', hv']
  have hok := c1_check105_sound hmB3 hr4 hmA h01' h12' h23' h34'
    (hcB ⟨0, by omega⟩) (hcB ⟨1, by omega⟩) (hcB ⟨2, by omega⟩) (hcB ⟨3, by omega⟩)
    (hdA ⟨0, by omega⟩) (hdA ⟨1, by omega⟩) (hdA ⟨2, by omega⟩)
    (hdA ⟨3, by omega⟩) (hdA ⟨4, by omega⟩)
  unfold c1_verify105 at hok
  rcases h : lookupW3 tree105 (c1_key105 mB r0 r1 r2 r3 r4 mA) with ⟨w0, w1, w2⟩
  rw [h] at hok
  exact decomp_of_verifyWitness G3 (c1_adj105 mB r0 r1 r2 r3 r4 mA)
    (c1_ws3 w0 w1 w2) hadj hok

private inductive WTree4 where
  | empty : WTree4
  | node : ℕ → ℕ → ℕ → ℕ → ℕ → WTree4 → WTree4 → WTree4

private def lookupW4 : WTree4 → ℕ → ℕ × ℕ × ℕ × ℕ
  | WTree4.empty, _ => (0, 0, 0, 0)
  | WTree4.node k a b c d l r, x =>
      if x == k then (a, b, c, d) else if x < k then lookupW4 l x else lookupW4 r x

set_option maxRecDepth 200000 in
private def tree107 : WTree4 := (WTree4.node 34358739346 0x127020c129043 0xe940c0620825 0xc2224e009468 0x12508c4451900 (WTree4.node 34358068306 0x1201050419ca6 0x1063a40328824 0x274946011904 0x1230944432900 (WTree4.node 34357858577 0x12200c2821ca6 0xe9400c4104a3 0xc221d2009468 0x1250886451900 (WTree4.node 34357764385 0x274810230ca4 0x1200890620ce5 0x4519d20090c8 0x123090a232900 (WTree4.node 34357726488 0x127020c128883 0xc9400e328444 0x2411d2031468 0x1250886432900 (WTree4.node 34357699240 0x12200468390c5 0x294004519cc4 0x4509d20190c8 0x12508c4432900 (WTree4.node 34357693232 0x1214004719885 0x294080519cc4 0x244a0c010ca7 0x12508c4432900 (WTree4.node 34357685800 0x1220046821ca6 0x294004538c86 0x4509d20190c8 0x12508c4432900 (WTree4.node 34357685552 0x1214004719885 0x294080538c86 0x244a0c010ca7 0x12508c4432900 (WTree4.node 34357681712 0x1273010509043 0xe93200328444 0x244a0c010ca7 0x12508c4432900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34357687844 0xe90810611464 0x1273200518824 0x102490c009c65 0x12508c4451900 (WTree4.node 34357687472 0x1214004730ca4 0x294080538c86 0x244a0c010ca7 0x12508c4432900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34357696020 0x1270190128883 0xc941c0518824 0x451a4e009888 0x12508c4432900 (WTree4.node 34357695152 0x1214004730ca4 0x294080519cc4 0x244a0c010ca7 0x12508c4432900 (WTree4.node 34357693976 0x127020c128883 0xe9400c309482 0x2431d2010ca8 0x12508c4432900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34357698992 0x1273010520462 0xe93200309482 0x244a0c010ca7 0x12508c4432900 WTree4.empty WTree4.empty))) (WTree4.node 34357714472 0x1273010509043 0xe93200328444 0x244990010ca7 0x1250886432900 (WTree4.node 34357699860 0x1203a02611464 0xc83a40518824 0x474946009904 0x12508c4432900 (WTree4.node 34357699736 0x127020c111464 0xe9400c328444 0x2431d2010ca8 0x12508c4432900 (WTree4.node 34357699364 0x1203a02611464 0xc83a40518824 0x47494600a0c4 0x12508c4432900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34357714224 0x12200c2821ca6 0x294080538c86 0x450a4e0190c8 0x1250886432900 (WTree4.node 34357700108 0x1203a02611464 0x2849c02214c3 0x451a4e009888 0x12508c4432900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34357720356 0x1203a02230ca4 0xc83a4a010c81 0xc44880839461 0xe908c48510c0 (WTree4.node 34357720232 0x1214004730ca4 0x294080538c86 0x244990010ca7 0x1250886432900 (WTree4.node 34357718312 0x1214004719885 0x294080538c86 0x244990010ca7 0x1250886432900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34357725992 0x1214004719885 0x294080519cc4 0x244990010ca7 0x1250886432900 WTree4.empty WTree4.empty)))) (WTree4.node 34357748840 0x12641ca020462 0x294004538c86 0xc44880839461 0xe908c48510c0 (WTree4.node 34357728780 0x12012023390c5 0x2849c02214c3 0x451a4e009888 0x1250886432900 (WTree4.node 34357728036 0x12012023390c5 0xc83a40518824 0x47494600a0c4 0x1250886432900 (WTree4.node 34357727912 0x1214004730ca4 0x294080519cc4 0x244990010ca7 0x1250886432900 (WTree4.node 34357727664 0x12200c28390c5 0x294080519cc4 0x450a4e0190c8 0x1250886432900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34357728532 0x12012023390c5 0xc83a40518824 0x474946009904 0x1250886432900 (WTree4.node 34357728408 0x127020c111464 0xc9400e328444 0x2411d2031468 0x1250886432900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34357744752 0x1272990020462 0x1063a40328444 0x69014e111106 0xe908c48228c0 (WTree4.node 34357732620 0x127020c128883 0xc9400e518824 0x4519d2009888 0x1250886432900 (WTree4.node 34357731752 0x1273010520462 0xe93200309482 0x244990010ca7 0x1250886432900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34357745186 0x1272990020c22 0x1063a40328824 0x6901ca111106 0xe908c48228c0 WTree4.empty WTree4.empty))) (WTree4.node 34357757016 0x1201046821ca6 0x284804538c86 0x4519d2009888 0x1230948232900 (WTree4.node 34357756272 0x1201046821ca6 0x284880538c86 0x451a4e0090c8 0x1230948232900 (WTree4.node 34357752865 0x1213810230ca4 0xe94180221423 0xe148ca801844 0x1040886a494e0 (WTree4.node 34357749026 0x12641ca020c22 0x294004539066 0xc44880839461 0xe908c48510c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34357756706 0x12010468214e6 0x284804539066 0x4519d20090c8 0x1230948232900 (WTree4.node 34357756520 0x1201046821ca6 0x284804538c86 0x4519d20090c8 0x1230948232900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34357760545 0x1270810230ca4 0xe93200221423 0x484988008ce5 0xe908c48228c0 (WTree4.node 34357757450 0x12010468214e6 0x284880539066 0x451a4e009888 0x1230948232900 (WTree4.node 34357757202 0x12010468214e6 0x284804539066 0x4519d2009888 0x1230948232900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34357761041 0x6908044414e6 0x1274180221423 0x4748ca009904 0x1230948232900 WTree4.empty WTree4.empty))))) (WTree4.node 34357814360 0x1220046821ca6 0x294004538c86 0x4519d2009888 0x12508c4432900 (WTree4.node 34357786124 0x1203a02230ca4 0x2849c02214c3 0x451a4e009888 0x12508c4432900 (WTree4.node 34357785008 0x12041c2219885 0x283a404118a3 0x264888041ca3 0x12508c4432900 (WTree4.node 34357779992 0x290090719885 0x1211010519cc4 0x2431d2010ca8 0x12508c4432900 (WTree4.node 34357779248 0x12041c2230ca4 0x283a404118a3 0x264888041ca3 0x12508c4432900 (WTree4.node 34357765129 0x274810230ca4 0x1200890431c65 0x4519d2009888 0x123090a232900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34357783832 0x1220806821ca6 0x291200519cc4 0x8748c2029902 0x12508c4432900 (WTree4.node 34357783336 0x4900503390c5 0x283a404118a3 0x12540c2039882 0x12508c4432900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34357785752 0x12208068390c5 0x291200519cc4 0x8748c2029902 0x12508c4432900 (WTree4.node 34357785380 0x1203a02230ca4 0xc83a40518824 0x47494600a0c4 0x12508c4432900 (WTree4.node 34357785256 0x490050321ca6 0x283a404118a3 0x12540c2039882 0x12508c4432900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34357785876 0x1203a02230ca4 0xc83a40518824 0x474946009904 0x12508c4432900 WTree4.empty WTree4.empty))) (WTree4.node 34357809776 0xe90050611464 0x1273200328444 0x451a4e0090c8 0x12508c4432900 (WTree4.node 34357793556 0x12041c2230ca4 0xc849c0518824 0xc2224e009468 0x12508c4451900 (WTree4.node 34357793432 0x12208068390c5 0x291200538c86 0x8748c2029902 0x12508c4432900 (WTree4.node 34357791512 0x1220806821ca6 0x291200538c86 0x8748c2029902 0x12508c4432900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34357797644 0x1220046821ca6 0xe9400c518824 0xc221d2009468 0x12508c4451900 (WTree4.node 34357797272 0x290090730ca4 0x1211010538c86 0x2431d2010ca8 0x12508c4432900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34357813864 0x1220046821ca6 0x294004538c86 0x4519d20090c8 0x12508c4432900 (WTree4.node 34357813616 0x1220046821ca6 0x294080538c86 0x451a4e0090c8 0x12508c4432900 (WTree4.node 34357810706 0xe90050610ca4 0x1273200328824 0x451a4e009888 0x12508c4432900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34357814050 0x12200468214e6 0x294004539066 0x4519d20090c8 0x12508c4432900 WTree4.empty WTree4.empty)))) (WTree4.node 34357842536 0x12200c2821ca6 0x294004538c86 0x4519d20090c8 0x1250886432900 (WTree4.node 34357822226 0x12200468214e6 0xe9400c3090a2 0xc221d2009468 0x12508c4451900 (WTree4.node 34357817889 0xe90810611464 0x1273200221423 0x102490c009c65 0x12508c4451900 (WTree4.node 34357814794 0x12200468214e6 0x294080539066 0x451a4e009888 0x12508c4432900 (WTree4.node 34357814546 0x12200468214e6 0x294004539066 0x4519d2009888 0x12508c4432900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34357822040 0x1220046821ca6 0xe9400c309482 0xc221d2009468 0x12508c4451900 (WTree4.node 34357818385 0xe90810611464 0x1274180221423 0x4748ca009904 0x12508c4432900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34357830153 0x1220046821ca6 0xe9400c221423 0xc221d2009468 0x12508c4451900 (WTree4.node 34357829905 0x1220046821ca6 0xe9400c4104a3 0xc221d2009468 0x12508c4451900 (WTree4.node 34357826065 0xe90050611464 0x1273200221423 0x451a4e009888 0x12508c4432900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34357842288 0x12200c2821ca6 0x294080538c86 0x451a4e0090c8 0x1250886432900 WTree4.empty WTree4.empty))) (WTree4.node 34357847306 0xe90202610ca4 0x1273010328824 0x4519d2009888 0x1250886432900 (WTree4.node 34357843218 0x12200c28214e6 0x294004539066 0x4519d2009888 0x1250886432900 (WTree4.node 34357843032 0x12200c2821ca6 0x294004538c86 0x4519d2009888 0x1250886432900 (WTree4.node 34357842722 0x12200c28214e6 0x294004539066 0x4519d20090c8 0x1250886432900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34357846376 0xe90202611464 0x1273010328444 0x4519d20090c8 0x1250886432900 (WTree4.node 34357843466 0x12200c28214e6 0x294080539066 0x451a4e009888 0x1250886432900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34357854552 0x1211006821ca6 0x10149c04118a3 0xa93888009903 0x1250886451900 (WTree4.node 34357851145 0x293810230ca4 0x1210090431c65 0x4519d2009888 0x1250886432900 (WTree4.node 34357850401 0x293810230ca4 0x1210090620ce5 0x4519d20090c8 0x1250886432900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34357854986 0x12110068214e6 0x10149c04114c3 0xa93888009903 0x1250886451900 WTree4.empty WTree4.empty)))))) (WTree4.node 34357987617 0x1270202611464 0xe9400c4104a3 0x2519d22010c8 0x124088a61a900 (WTree4.node 34357947425 0x1213810230ca4 0xe94180221423 0xe148ca801844 0xc9089033a8a0 (WTree4.node 34357922968 0x12200d0121ca6 0xe94180309482 0x24324e010ca8 0x1250888332900 (WTree4.node 34357914916 0x12010503390c5 0x1063a40518824 0xe548c2041882 0xe30a448228c0 (WTree4.node 34357910704 0x126400a709043 0x294080538c86 0x244a0c010ca7 0x1250904332900 (WTree4.node 34357862665 0xe90202611464 0x1273010221423 0x4519d2009888 0x1250886432900 (WTree4.node 34357858825 0x12200c2821ca6 0xe9400c221423 0xc221d2009468 0x1250886451900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34357914792 0x1211810221ca6 0xe94180309482 0x244990010ca7 0x1250888332900 (WTree4.node 34357911076 0x1203850611464 0x1063a40518824 0x2749460408c4 0x1250888351900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34357922472 0xc9380a809043 0x1273200309482 0x244990010ca7 0x1250888332900 (WTree4.node 34357922224 0x126400a720462 0x294080519cc4 0x244a0c010ca7 0x1250904332900 (WTree4.node 34357916836 0x1201050321ca6 0x1063a40518824 0xe548c2041882 0xe30a448228c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34357922596 0x12010503390c5 0x1063a40518824 0x2749462020c4 0x1230944622900 WTree4.empty WTree4.empty))) (WTree4.node 34357929100 0x1211010321ca6 0x4908c0831487 0x274946011904 0x1250888332900 (WTree4.node 34357924516 0x1201050321ca6 0x1063a40518824 0x2749462020c4 0x1230944622900 (WTree4.node 34357923340 0x12110103390c5 0x4908c0831487 0x2748ca011904 0x1250888332900 (WTree4.node 34357923092 0x12010503390c5 0x1063a40518824 0x274946201904 0x1230944622900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34357928356 0x1203850628883 0x1063a40518824 0x2749460120c4 0x1250888332900 (WTree4.node 34357925012 0x1201050321ca6 0x1063a40518824 0x274946201904 0x1230944622900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34357945444 0x1213810230ca4 0x8928c0640827 0x484988008ce5 0x880892351ca0 (WTree4.node 34357939746 0x1220810339885 0xe93200328824 0xe148ca801844 0xe30a44a410c0 (WTree4.node 34357939312 0x12208103390c5 0xe93200328444 0xe14946801844 0xe30a44a410c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34357945506 0x1213810231464 0x8928c0640827 0x484988008ce5 0x880892351ca0 WTree4.empty WTree4.empty)))) (WTree4.node 34357972072 0x1270202611464 0xe9400c309482 0x6509d20110c8 0xc90890750ca0 (WTree4.node 34357954054 0x12200503214e6 0xe941803090a2 0x251a4e201888 0x1230944622900 (WTree4.node 34357953186 0x1203a02610ca4 0x881a40538826 0x484988008ce5 0x670a44851880 (WTree4.node 34357953124 0x1203a02611464 0x881a40538826 0x484988008ce5 0x670a44851880 (WTree4.node 34357952752 0x1220050321ca6 0xe94180309482 0x251a4e2010c8 0x1230944622900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34357953682 0x1201050339885 0x8848c0538826 0x451a4e009888 0x1230944432900 (WTree4.node 34357953620 0x12010503390c5 0x8848c0538826 0x451a4e009888 0x1230944432900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34357960865 0x4900468390c5 0x127400c4104a3 0x2519d22010c8 0x124094461a900 (WTree4.node 34357955601 0x12200503390c5 0xe94180221423 0x251a4e201888 0x1230944622900 (WTree4.node 34357955105 0x12208103390c5 0xe93200221423 0xe148ca801844 0xe30a44a410c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34357961733 0x2918044414e6 0x1210088831467 0x4519d2009888 0x124088a332900 WTree4.empty WTree4.empty))) (WTree4.node 34357985636 0x1203a02611464 0x884806538446 0x4519d20090c8 0x1240944332900 (WTree4.node 34357974178 0x1213810231464 0x8928c0640827 0x484988008ce5 0xc9089071a8a0 (WTree4.node 34357974116 0x1213810230ca4 0x8928c0640827 0x484988008ce5 0xc9089071a8a0 (WTree4.node 34357972258 0x1270202610ca4 0xe9400c3090a2 0x6509d20110c8 0xc90890750ca0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34357985512 0x1270202628883 0xe9400c328444 0x2519d22010c8 0x124088a61a900 (WTree4.node 34357976097 0x1213810230ca4 0xe94180221423 0xe148ca801844 0x880892a19ca0 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34357986442 0x1203a02610ca4 0x884806538826 0x4519d2009888 0x1240944332900 (WTree4.node 34357986380 0x1203a02611464 0x884806538826 0x4519d2009888 0x1240944332900 (WTree4.node 34357985698 0x1203a02610ca4 0x884806538446 0x4519d20090c8 0x1240944332900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34357986566 0x1270202629043 0xe9400c328824 0x2519d2201888 0x124088a61a900 WTree4.empty WTree4.empty))))) (WTree4.node 34358042980 0x1270202611464 0x894006538446 0x4519d20090c8 0x1250888332900 (WTree4.node 34358037778 0x1270202610ca4 0xe9400c3090a2 0x2519d2011888 0x1250888332900 (WTree4.node 34358019075 0x291804441ca6 0x1210088641467 0x4519d2101888 0x125088861a900 (WTree4.node 34357990405 0x234804821ca6 0x1200888831467 0x4519d2009888 0x1240944332900 (WTree4.node 34357989537 0x1270202628883 0xe9400c4104a3 0x2519d22010c8 0x124088a61a900 (WTree4.node 34357988361 0x1270202611464 0xe9400c221423 0x2519d2201888 0x124088a61a900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358018145 0x2918044414e6 0x1210088640ca7 0x4519d21010c8 0x125088861a900 (WTree4.node 34358002786 0x1201050419ca6 0x1063a40328824 0xe548c2801882 0xe30a444428c0 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34358037282 0x1270202610ca4 0xe9400c3090a2 0x2519d20110c8 0x1250888332900 (WTree4.node 34358037096 0x1270202611464 0xe9400c309482 0x2519d20110c8 0x1250888332900 (WTree4.node 34358036848 0x121400e230ca4 0x294080538c86 0x2748ca0120c4 0x1250888332900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358037592 0x1270202611464 0xe9400c309482 0x2519d2011888 0x1250888332900 WTree4.empty WTree4.empty))) (WTree4.node 34358039698 0x4900c28214e6 0x12428c0830827 0x451a4e009888 0x1250888332900 (WTree4.node 34358039140 0x1263810509043 0xe91a00620825 0x102490c009c65 0x1250888351900 (WTree4.node 34358038768 0x121400e219885 0x294080538c86 0x2748ca0120c4 0x1250888332900 (WTree4.node 34358038026 0x121400e231464 0x294080539066 0x2748ca011904 0x1250888332900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358039636 0x4900c2821ca6 0x12428c0830827 0x451a4e009888 0x1250888332900 (WTree4.node 34358039202 0x1263810508883 0xe91a00620825 0x102490c009c65 0x1250888351900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34358041617 0x4900c2821ca6 0x1274180221423 0x251a4e011888 0x1250888332900 (WTree4.node 34358041121 0x1263810509043 0xe93200221423 0x2749460408c4 0x1250888351900 (WTree4.node 34358040070 0x121400e2190c5 0x294080539066 0x2748ca011904 0x1250888332900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358042856 0x1270202628883 0xe9400c328444 0x2519d20110c8 0x1250888332900 WTree4.empty WTree4.empty)))) (WTree4.node 34358051218 0x1270202610ca4 0xe940c0620825 0xc2224e009468 0x1250888351900 (WTree4.node 34358045705 0x1270202611464 0xe9400c221423 0x2519d2011888 0x1250888332900 (WTree4.node 34358043786 0x1270202610ca4 0x894006538826 0x4519d2009888 0x1250888332900 (WTree4.node 34358043724 0x1270202611464 0x894006538826 0x4519d2009888 0x1250888332900 (WTree4.node 34358043042 0x1270202610ca4 0x894006538446 0x4519d20090c8 0x1250888332900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358044961 0x1270202611464 0xe9400c4104a3 0x2519d20110c8 0x1250888332900 (WTree4.node 34358043910 0x1270202629043 0xe9400c328824 0x2519d2011888 0x1250888332900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34358051032 0x1270202628883 0xe9400c328444 0x2519d2030888 0x1250888351900 (WTree4.node 34358047749 0x291804821ca6 0x1210088831467 0x4519d2009888 0x1250888332900 (WTree4.node 34358046881 0x1270202628883 0xe9400c4104a3 0x2519d20110c8 0x1250888332900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358051156 0x1270202611464 0xe940c0620825 0xc2224e009468 0x1250888351900 WTree4.empty WTree4.empty))) (WTree4.node 34358055057 0x1270202628883 0xe9400c4104a3 0x2519d2030888 0x1250888351900 (WTree4.node 34358051590 0x1270202629043 0xe9400c328824 0x2519d2030888 0x1250888351900 (WTree4.node 34358051466 0x1270202610ca4 0xe940c0620445 0xc2224e009468 0x1250888351900 (WTree4.node 34358051404 0x1270202611464 0xe940c0620445 0xc2224e009468 0x1250888351900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358053385 0x1270202611464 0xe9400c221423 0x2519d2030888 0x1250888351900 (WTree4.node 34358053137 0x1270202611464 0xe9400c4104a3 0x2519d2030888 0x1250888351900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34358059269 0x1270202611464 0xe94080620c25 0xc2224e009468 0x1250888351900 (WTree4.node 34358059145 0x121400e219885 0x294080431c65 0x274946011904 0x1250888332900 (WTree4.node 34358055429 0x1263810509043 0x29020c2214e3 0xc221d2009468 0x1250888351900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358067810 0x1201050419ca6 0x1063a40328824 0x2749460120c4 0x1230944432900 WTree4.empty WTree4.empty))))))) (WTree4.node 34358304984 0x1220050321ca6 0xe94180309482 0xa11a4e601048 0x670a50a11880 (WTree4.node 34358234200 0x127020c128883 0xe9400c309482 0x2519d2011888 0x1250886432900 (WTree4.node 34358184724 0x490046821ca6 0xc83a40518824 0x12538c20220c2 0x12508c8251900 (WTree4.node 34358172336 0x12041c4130ca4 0x283a404118a3 0x264888041ca3 0x12508c8232900 (WTree4.node 34358101066 0x4900467410c5 0x127400c328824 0x2519d2011888 0x1240944332900 (WTree4.node 34358083665 0x490046821ca6 0x1274004430465 0x4621d2008ca8 0xe30a448510c0 (WTree4.node 34358076419 0xe90a00610ca4 0x1274004430c25 0x474946009904 0x124088a332900 (WTree4.node 34358075489 0xe90a00611464 0x1274004430465 0x47494600a0c4 0x124088a332900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358100322 0x12041c2311885 0x284804539066 0x2519d20110c8 0x1240944332900 (WTree4.node 34358084099 0x4900468214e6 0x1274004430c25 0x4621d2008ca8 0xe30a448510c0 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34358116425 0x291006821ca6 0x1210190411ca3 0x4621d2008ca8 0xc9089071a8a0 (WTree4.node 34358105091 0xe90810610ca4 0x121020c4114e3 0x4519d2009888 0x1240944332900 (WTree4.node 34358104161 0xe90810611464 0x121020c411ca3 0x4519d20090c8 0x1240944332900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358116611 0x2910068214e6 0x12101904114e3 0x4621d2008ca8 0xc9089071a8a0 WTree4.empty WTree4.empty))) (WTree4.node 34358177044 0x490046821ca6 0xc83a40518824 0x12538c20410c2 0x12508c8232900 (WTree4.node 34358176424 0xe9080c811464 0x1273200309482 0x10548c2039882 0x12508c8232900 (WTree4.node 34358176176 0x12041c4119885 0x283a404118a3 0x264888041ca3 0x12508c8232900 (WTree4.node 34358173204 0x1200890719885 0x10649c0518824 0x251a4e011888 0x12508c8232900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358176920 0x127020a609043 0xe9400c328444 0x2431d2010ca8 0x12508c8232900 (WTree4.node 34358176548 0x490046821ca6 0xc83a40518824 0x12538c2041882 0x12508c8232900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34358178964 0x4900468390c5 0xc83a40518824 0x12538c20410c2 0x12508c8232900 (WTree4.node 34358178468 0x4900468390c5 0xc83a40518824 0x12538c2041882 0x12508c8232900 (WTree4.node 34358177292 0x12200503390c5 0xe941801190a2 0x251a4e011888 0x12508c8232900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358184600 0x29008e819885 0x1211010538c86 0x2431d2010ca8 0x12508c8232900 WTree4.empty WTree4.empty)))) (WTree4.node 34358208006 0x12200503214e6 0xe941803090a2 0x251a4e011888 0x12508c8232900 (WTree4.node 34358206704 0x1220050321ca6 0xe94180309482 0x251a4e0110c8 0x12508c8232900 (WTree4.node 34358190732 0x1220050321ca6 0xe941801190a2 0x251a4e030888 0x12508c8251900 (WTree4.node 34358190484 0x1200890730ca4 0x10649c0518824 0x251a4e030888 0x12508c8251900 (WTree4.node 34358186644 0x4900468390c5 0xc83a40518824 0x12538c20220c2 0x12508c8251900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358201874 0x1220050339885 0xe94180328824 0x251a4e011888 0x12508c8232900 (WTree4.node 34358200944 0x12200503390c5 0xe94180328444 0x251a4e0110c8 0x12508c8232900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34358207572 0x12200503390c5 0x8940c0538826 0x451a4e009888 0x12508c8232900 (WTree4.node 34358207138 0x1220810339885 0xe91a00620825 0x102490c009c65 0x12508c8251900 (WTree4.node 34358207076 0x12208103390c5 0xe91a00620825 0x102490c009c65 0x12508c8251900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358207634 0x1220050339885 0x8940c0538826 0x451a4e009888 0x12508c8232900 WTree4.empty WTree4.empty))) (WTree4.node 34358222993 0x1220050321ca6 0xe94180221423 0x251a4e030888 0x12508c8251900 (WTree4.node 34358215252 0x490046821ca6 0x1241940830827 0x451a4e009888 0x12508c8232900 (WTree4.node 34358209553 0x12200503390c5 0xe94180221423 0x251a4e011888 0x12508c8232900 (WTree4.node 34358209057 0x12208103390c5 0xe93200221423 0x2749460408c4 0x12508c8251900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358217233 0x12208103390c5 0xe93200221423 0x2748ca011904 0x12508c8232900 (WTree4.node 34358215314 0x4900468214e6 0x1241940830827 0x451a4e009888 0x12508c8232900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34358233704 0x127020c128883 0xe9400c309482 0x2519d20110c8 0x1250886432900 (WTree4.node 34358233456 0x1214004719885 0x294080538c86 0x2748ca0120c4 0x1250886432900 (WTree4.node 34358223365 0x12200503390c5 0xe94004620c25 0xc221d2009468 0x12508c8251900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358233890 0x127020c129043 0xe9400c3090a2 0x2519d20110c8 0x1250886432900 WTree4.empty WTree4.empty))))) (WTree4.node 34358247764 0x127020c128883 0xe940c0620825 0xc2224e009468 0x1250886451900 (WTree4.node 34358239464 0x127020c111464 0xe9400c328444 0x2519d20110c8 0x1250886432900 (WTree4.node 34358236244 0x1270190128883 0x8940c0538826 0x451a4e009888 0x1250886432900 (WTree4.node 34358235376 0x1214004730ca4 0x294080538c86 0x2748ca0120c4 0x1250886432900 (WTree4.node 34358234634 0x12140047190c5 0x294080539066 0x2748ca011904 0x1250886432900 (WTree4.node 34358234386 0x127020c129043 0xe9400c3090a2 0x2519d2011888 0x1250886432900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358235810 0x1273010508883 0xe91a00620825 0x102490c009c65 0x1250886451900 (WTree4.node 34358235748 0x1273010509043 0xe91a00620825 0x102490c009c65 0x1250886451900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34358237729 0x1273010509043 0xe93200221423 0x2749460408c4 0x1250886451900 (WTree4.node 34358236678 0x1214004731464 0x294080539066 0x2748ca011904 0x1250886432900 (WTree4.node 34358236306 0x1270190129043 0x8940c0538826 0x451a4e009888 0x1250886432900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358238225 0x1270190128883 0xe94180221423 0x251a4e011888 0x1250886432900 WTree4.empty WTree4.empty))) (WTree4.node 34358241569 0x127020c128883 0xe9400c4104a3 0x2519d20110c8 0x1250886432900 (WTree4.node 34358240332 0x127020c128883 0x894006538826 0x4519d2009888 0x1250886432900 (WTree4.node 34358239650 0x127020c129043 0x894006538446 0x4519d20090c8 0x1250886432900 (WTree4.node 34358239588 0x127020c128883 0x894006538446 0x4519d20090c8 0x1250886432900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358240518 0x127020c110ca4 0xe9400c328824 0x2519d2011888 0x1250886432900 (WTree4.node 34358240394 0x127020c129043 0x894006538826 0x4519d2009888 0x1250886432900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34358244357 0x6148044414e6 0x1200a0c2214e3 0x4519d2009888 0x1250886432900 (WTree4.node 34358243489 0x127020c111464 0xe9400c4104a3 0x2519d20110c8 0x1250886432900 (WTree4.node 34358242313 0x127020c128883 0xe9400c221423 0x2519d2011888 0x1250886432900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358247640 0x127020c111464 0xe9400c328444 0x2519d2030888 0x1250886451900 WTree4.empty WTree4.empty)))) (WTree4.node 34358264418 0x1201050419ca6 0x1063a40328824 0x2749460120c4 0x1230948232900 (WTree4.node 34358249993 0x127020c128883 0xe9400c221423 0x2519d2030888 0x1250886451900 (WTree4.node 34358248074 0x127020c129043 0xe940c0620445 0xc2224e009468 0x1250886451900 (WTree4.node 34358248012 0x127020c128883 0xe940c0620445 0xc2224e009468 0x1250886451900 (WTree4.node 34358247826 0x127020c129043 0xe940c0620825 0xc2224e009468 0x1250886451900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358249745 0x127020c128883 0xe9400c4104a3 0x2519d2030888 0x1250886451900 (WTree4.node 34358248198 0x127020c110ca4 0xe9400c328824 0x2519d2030888 0x1250886451900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34358255753 0x1214004730ca4 0x294080431c65 0x274946011904 0x1250886432900 (WTree4.node 34358252037 0x1270190128883 0xe94004620c25 0xc221d2009468 0x1250886451900 (WTree4.node 34358251665 0x127020c111464 0xe9400c4104a3 0x2519d2030888 0x1250886451900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358255877 0x127020c128883 0xe94080620c25 0xc2224e009468 0x1250886451900 WTree4.empty WTree4.empty))) (WTree4.node 34358299224 0x12200503390c5 0xe94180328444 0xa11a4e601048 0x670a50a11880 (WTree4.node 34358273027 0xe90810610ca4 0x121020c4114e3 0x4519d2009888 0x123090a232900 (WTree4.node 34358272097 0xe90810611464 0x121020c411ca3 0x4519d20090c8 0x123090a232900 (WTree4.node 34358264914 0x1201050419ca6 0x1063a40328824 0x274946011904 0x1230948232900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358280707 0x4900468214e6 0x1274004430c25 0x4621d2008ca8 0x670a50251880 (WTree4.node 34358280273 0x490046821ca6 0x1274004430465 0x4621d2008ca8 0x670a50251880 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34358301330 0x611240441ca6 0x12028502218e3 0x4748ca009904 0x1250886432900 (WTree4.node 34358301268 0x6112404414e6 0x12028502218e3 0x4748ca009904 0x1250886432900 (WTree4.node 34358299410 0x1220050339885 0xe94180328824 0xa11a4e601048 0x670a50a11880 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358303249 0xc8480e509043 0xe93200221423 0x12538460410c2 0x1250886432900 WTree4.empty WTree4.empty)))))) (WTree4.node 34358566981 0x284804719885 0x1202846831047 0x4519d2009888 0x1250888332900 (WTree4.node 34358430804 0xe9020c128883 0x12740c0620825 0x251a4e011888 0x1250888332900 (WTree4.node 34358337617 0x490046821ca6 0x1274004430465 0x4621d2008ca8 0xa909d0612880 (WTree4.node 34358307089 0x12200503390c5 0xe94180221423 0xa11a4e601048 0x670a50a11880 (WTree4.node 34358305356 0x127400c128883 0x89020a3098e2 0xc221d2009468 0x1250886451900 (WTree4.node 34358305170 0x127400c129043 0x89020a309cc2 0xc221d2009468 0x1250886451900 (WTree4.node 34358305108 0x127400c128883 0x89020a309cc2 0xc221d2009468 0x1250886451900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358305542 0x12200503214e6 0xe941803090a2 0xa11a4e601048 0x670a50a11880 (WTree4.node 34358305418 0x127400c129043 0x89020a3098e2 0xc221d2009468 0x1250886451900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34358309381 0x1270190509043 0xe94004620c25 0xc221d2009468 0x1250886451900 (WTree4.node 34358309009 0x1220050321ca6 0xe94180221423 0xa11a4e601048 0x670a50a11880 (WTree4.node 34358307337 0x12200503390c5 0xe941804104a3 0xa11a4e601048 0x670a50a11880 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358329938 0x1200890419ca6 0x10649c0328824 0xa11a4e031048 0xa909d0612880 WTree4.empty WTree4.empty))) (WTree4.node 34358370377 0x1014804719885 0x1200990411ca3 0xc221d2009468 0x1250886451900 (WTree4.node 34358362698 0x127020c209464 0xe9400c328824 0x2519d2030888 0x1250886451900 (WTree4.node 34358362450 0x290090638ca4 0x12110105198e4 0x2519d2030888 0x1250886451900 (WTree4.node 34358338051 0x4900468214e6 0x1274004430c25 0x4621d2008ca8 0xa909d0612880 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358366723 0xc8480e508883 0x1204046539046 0xc221d2009468 0x1250886451900 (WTree4.node 34358366289 0xc8480e509043 0x1204046538886 0xc221d2009468 0x1250886451900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34358430308 0x12110103390c5 0x891940830827 0x2749460408c4 0x1250888351900 (WTree4.node 34358429936 0x12200d0121ca6 0xe94180309482 0x251a4e0110c8 0x1250888332900 (WTree4.node 34358370563 0x10148047190c5 0x12009904114e3 0xc221d2009468 0x1250886451900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358430370 0x1211010339885 0x891940830827 0x2749460408c4 0x1250888351900 WTree4.empty WTree4.empty)))) (WTree4.node 34358452357 0xe9020c111464 0x1274080620c25 0x251a4e030888 0x1250888351900 (WTree4.node 34358438917 0xe9020c128883 0x1274004620c25 0x2519d2011888 0x1250888332900 (WTree4.node 34358436068 0xe9020c111464 0x1274006620445 0x2519d20110c8 0x1250888332900 (WTree4.node 34358431238 0x12200d01214e6 0xe941803090a2 0x251a4e011888 0x1250888332900 (WTree4.node 34358430866 0xe9020c129043 0x12740c0620825 0x251a4e011888 0x1250888332900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358438049 0x1211810221ca6 0xe94180221423 0x2749460120c4 0x1250888332900 (WTree4.node 34358436998 0xe9020c110ca4 0x1274006620825 0x2519d2011888 0x1250888332900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34358446225 0x12200d0121ca6 0xe94180221423 0x251a4e030888 0x1250888351900 (WTree4.node 34358444678 0xe9020c110ca4 0x1274006620825 0x2519d2030888 0x1250888351900 (WTree4.node 34358444244 0xe9020c111464 0x1274006620445 0x2519d2030888 0x1250888351900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358446597 0xe9020c128883 0x1274004620c25 0x2519d2030888 0x1250888351900 WTree4.empty WTree4.empty))) (WTree4.node 34358509699 0x4900468214e6 0x1252004830c27 0x4519d2009888 0x1240946232900 (WTree4.node 34358495329 0x101480e230ca4 0x1200a0c411ca3 0x2519d22010c8 0x124088a61a900 (WTree4.node 34358494278 0xe9020c208ca4 0x1274006620825 0x2519d2201888 0x124088a61a900 (WTree4.node 34358493410 0xe9020c209464 0x1274006620445 0x2519d22010c8 0x124088a61a900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358509637 0x490046821ca6 0x1252004830c27 0x4519d2009888 0x1240946232900 (WTree4.node 34358496259 0x101480e231464 0x1200a0c4114e3 0x2519d2201888 0x124088a61a900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34358560849 0x101480e230ca4 0x1200a0c411ca3 0x2519d2030888 0x1250888351900 (WTree4.node 34358559302 0xe9020c208ca4 0x1274006620825 0x2519d2030888 0x1250888351900 (WTree4.node 34358558930 0xe9020c209464 0x1274006620445 0x2519d2030888 0x1250888351900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358561283 0x101480e231464 0x1200a0c4114e3 0x2519d2030888 0x1250888351900 WTree4.empty WTree4.empty))))) (WTree4.node 34358725906 0x127020c129043 0xe9400c3090a2 0x2519d2011888 0x12508c4432900 (WTree4.node 34358702500 0x290090730ca4 0x12110103298e4 0x2519d20110c8 0x12508c4432900 (WTree4.node 34358697112 0x121008e819885 0xe93010328444 0xc309d2029048 0x12508c4432900 (WTree4.node 34358696368 0x126014e809043 0x294080519cc4 0x450a4e0190c8 0x12508c4432900 (WTree4.node 34358624323 0xe9020c209464 0x1274080430c25 0xa11a4e031048 0xc9089071a8a0 (WTree4.node 34358567043 0x2848047190c5 0x1202846831047 0x4519d2009888 0x1250888332900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358696740 0x290090719885 0x12110103298e4 0x2519d20110c8 0x12508c4432900 (WTree4.node 34358696616 0x1200a062390c5 0x6148046220e5 0x2511d20190c8 0x12508c4432900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34358700456 0x1200a06221ca6 0x6148046220e5 0x2511d20190c8 0x12508c4432900 (WTree4.node 34358697484 0x12102043390c5 0x2912003298e4 0x251a4e011888 0x12508c4432900 (WTree4.node 34358697236 0x290090719885 0x12110103298e4 0x2519d2011888 0x12508c4432900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358701324 0x127020c128883 0xe9400c518824 0x2519d2011888 0x12508c4432900 WTree4.empty WTree4.empty))) (WTree4.node 34358714764 0x1210204321ca6 0x2912003298e4 0x251a4e030888 0x12508c4451900 (WTree4.node 34358709004 0x127020c128883 0xe9400c518824 0x2519d2030888 0x12508c4451900 (WTree4.node 34358708632 0x121008e830ca4 0xe93010309482 0xc309d2029048 0x12508c4432900 (WTree4.node 34358703244 0x127020c111464 0xe9400c518824 0x2519d2011888 0x12508c4432900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358710924 0x127020c111464 0xe9400c518824 0x2519d2030888 0x12508c4451900 (WTree4.node 34358710676 0x290090730ca4 0x12110103298e4 0x2519d2030888 0x12508c4451900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34358725410 0x127020c129043 0xe9400c3090a2 0x2519d20110c8 0x12508c4432900 (WTree4.node 34358725224 0x127020c128883 0xe9400c309482 0x2519d20110c8 0x12508c4432900 (WTree4.node 34358724976 0x1214004719885 0x294080538c86 0x2748ca0120c4 0x12508c4432900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358725720 0x127020c128883 0xe9400c309482 0x2519d2011888 0x12508c4432900 WTree4.empty WTree4.empty)))) (WTree4.node 34358731108 0x127020c128883 0x894006538446 0x4519d20090c8 0x12508c4432900 (WTree4.node 34358727826 0x1270190129043 0x8940c0538826 0x451a4e009888 0x12508c4432900 (WTree4.node 34358727268 0x1273010509043 0xe91a00620825 0x102490c009c65 0x12508c4451900 (WTree4.node 34358726896 0x1214004730ca4 0x294080538c86 0x2748ca0120c4 0x12508c4432900 (WTree4.node 34358726154 0x12140047190c5 0x294080539066 0x2748ca011904 0x12508c4432900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358727764 0x1270190128883 0x8940c0538826 0x451a4e009888 0x12508c4432900 (WTree4.node 34358727330 0x1273010508883 0xe91a00620825 0x102490c009c65 0x12508c4451900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34358729745 0x1270190128883 0xe94180221423 0x251a4e011888 0x12508c4432900 (WTree4.node 34358729249 0x1273010509043 0xe93200221423 0x2749460408c4 0x12508c4451900 (WTree4.node 34358728198 0x1214004731464 0x294080539066 0x2748ca011904 0x12508c4432900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358730984 0x127020c111464 0xe9400c328444 0x2519d20110c8 0x12508c4432900 WTree4.empty WTree4.empty))) (WTree4.node 34358733833 0x127020c128883 0xe9400c221423 0x2519d2011888 0x12508c4432900 (WTree4.node 34358731914 0x127020c129043 0x894006538826 0x4519d2009888 0x12508c4432900 (WTree4.node 34358731852 0x127020c128883 0x894006538826 0x4519d2009888 0x12508c4432900 (WTree4.node 34358731170 0x127020c129043 0x894006538446 0x4519d20090c8 0x12508c4432900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358733089 0x127020c128883 0xe9400c4104a3 0x2519d20110c8 0x12508c4432900 (WTree4.node 34358732038 0x127020c110ca4 0xe9400c328824 0x2519d2011888 0x12508c4432900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34358739160 0x127020c111464 0xe9400c328444 0x2519d2030888 0x12508c4451900 (WTree4.node 34358735877 0x6148044414e6 0x1200a0c2214e3 0x4519d2009888 0x12508c4432900 (WTree4.node 34358735009 0x127020c111464 0xe9400c4104a3 0x2519d20110c8 0x12508c4432900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358739284 0x127020c128883 0xe940c0620825 0xc2224e009468 0x12508c4451900 WTree4.empty WTree4.empty)))))))) (WTree4.node 68705407120 0x1204044730ca4 0x284880538c86 0x412a4e0190c8 0x126088e81a8a0 (WTree4.node 34359216902 0x12200d01214e6 0xe941803090a2 0xa11a4e601048 0x670a50a11880 (WTree4.node 34358833289 0x1014804730ca4 0x294080431c65 0x12538c20410c2 0x12508c4432900 (WTree4.node 34358774025 0x1214004719885 0x294080431c65 0x274946201904 0x12508c4622900 (WTree4.node 34358758666 0x12140047190c5 0x294080539066 0x274946201904 0x12508c4622900 (WTree4.node 34358743185 0x127020c111464 0xe9400c4104a3 0x2519d2030888 0x12508c4451900 (WTree4.node 34358739718 0x127020c110ca4 0xe9400c328824 0x2519d2030888 0x12508c4451900 (WTree4.node 34358739594 0x127020c129043 0xe940c0620445 0xc2224e009468 0x12508c4451900 (WTree4.node 34358739532 0x127020c128883 0xe940c0620445 0xc2224e009468 0x12508c4451900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358741513 0x127020c128883 0xe9400c221423 0x2519d2030888 0x12508c4451900 (WTree4.node 34358741265 0x127020c128883 0xe9400c4104a3 0x2519d2030888 0x12508c4451900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34358747397 0x127020c128883 0xe94080620c25 0xc2224e009468 0x12508c4451900 (WTree4.node 34358747273 0x1214004730ca4 0x294080431c65 0x274946011904 0x12508c4432900 (WTree4.node 34358743557 0x1270190128883 0xe94004620c25 0xc221d2009468 0x12508c4451900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358757736 0x1214004719885 0x294080538c86 0x2749462020c4 0x12508c4622900 WTree4.empty WTree4.empty))) (WTree4.node 34358760710 0x1214004731464 0x294080539066 0x274946201904 0x12508c4622900 (WTree4.node 34358759842 0x1220202339885 0x894006538446 0x4519d20090c8 0x1250906232900 (WTree4.node 34358759780 0x12202023390c5 0x894006538446 0x4519d20090c8 0x1250906232900 (WTree4.node 34358759656 0x1214004730ca4 0x294080538c86 0x2749462020c4 0x12508c4622900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358760586 0x1220202339885 0x894006538826 0x4519d2009888 0x1250906232900 (WTree4.node 34358760524 0x12202023390c5 0x894006538826 0x4519d2009888 0x1250906232900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34358772044 0x291006821ca6 0x1211140830c87 0x474946009904 0x1250906232900 (WTree4.node 34358762505 0x12202023390c5 0xe9400c221423 0x2519d2011888 0x1250906232900 (WTree4.node 34358761761 0x12202023390c5 0xe9400c4104a3 0x2519d20110c8 0x1250906232900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358772106 0x2910068214e6 0x1211140830c87 0x474946009904 0x1250906232900 WTree4.empty WTree4.empty)))) (WTree4.node 34358825176 0x1014804730ca4 0x294080538c86 0x12538c20220c2 0x12508c4451900 (WTree4.node 34358793219 0xe90a00610ca4 0x1274004430c25 0x474946009904 0x1230948232900 (WTree4.node 34358788450 0x290090638ca4 0x12110105198e4 0x2519d22010c8 0x12508c4622900 (WTree4.node 34358776069 0x12202023390c5 0xe94080620c25 0xc2224e009468 0x1250906251900 (WTree4.node 34358775945 0x1214004730ca4 0x294080431c65 0x274946201904 0x12508c4622900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358792289 0xe90a00611464 0x1274004430465 0x47494600a0c4 0x1230948232900 (WTree4.node 34358789194 0x127020c209464 0xe9400c328824 0x2519d2201888 0x12508c4622900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34358823256 0x1014804719885 0x294080538c86 0x12538c20220c2 0x12508c4451900 (WTree4.node 34358804739 0x291010339885 0x12101904114e3 0x4621d2008ca8 0xe908c48228c0 (WTree4.node 34358804553 0x2910103390c5 0x1210190411ca3 0x4621d2008ca8 0xe908c48228c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358823690 0x10148047190c5 0x294080539066 0x12538c20220c2 0x12508c4451900 WTree4.empty WTree4.empty))) (WTree4.node 34358827281 0x4900c2821ca6 0x1274180221423 0xa11a4e601048 0x670a50a11880 (WTree4.node 34358825548 0x127400c509043 0x89020a3098e2 0xc221d2009468 0x12508c4451900 (WTree4.node 34358825362 0x127400c508883 0x89020a309cc2 0xc221d2009468 0x12508c4451900 (WTree4.node 34358825300 0x127400c509043 0x89020a309cc2 0xc221d2009468 0x12508c4451900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358825734 0x1014804731464 0x294080539066 0x12538c20220c2 0x12508c4451900 (WTree4.node 34358825610 0x127400c508883 0x89020a3098e2 0xc221d2009468 0x12508c4451900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34358829450 0x28480e231464 0x1202050728c46 0x4519d2009888 0x12508c4432900 (WTree4.node 34358829388 0x28480e230ca4 0x1202050728c46 0x4519d2009888 0x12508c4432900 (WTree4.node 34358827529 0x4900c2821ca6 0x12741804104a3 0xa11a4e601048 0x670a50a11880 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358831369 0x1014804719885 0x294080431c65 0x12538c20410c2 0x12508c4432900 WTree4.empty WTree4.empty))))) (WTree4.node 34358968710 0x294004731464 0x1244140309cc2 0x274946201904 0x1230944622900 (WTree4.node 34358954216 0x12202061390c5 0xe9400c328444 0x2519d20110c8 0x1250904332900 (WTree4.node 34358861897 0x1014804719885 0x1200990411ca3 0xc221d2009468 0x12508c4451900 (WTree4.node 34358854218 0x127020c209464 0xe9400c328824 0x2519d2030888 0x12508c4451900 (WTree4.node 34358853970 0x290090638ca4 0x12110105198e4 0x2519d2030888 0x12508c4451900 (WTree4.node 34358833413 0x127020c509043 0xe94080620c25 0xc2224e009468 0x12508c4451900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358858243 0xc8480e508883 0x1204046539046 0xc221d2009468 0x12508c4451900 (WTree4.node 34358857809 0xc8480e509043 0x1204046538886 0xc221d2009468 0x12508c4451900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34358890569 0x4900c2821ca6 0x1274080430465 0x46224e008ca8 0xa90a0e612880 (WTree4.node 34358886730 0x1200a04419ca6 0x106480e328824 0xa119d2031048 0xa90a0e612880 (WTree4.node 34358862083 0x10148047190c5 0x12009904114e3 0xc221d2009468 0x12508c4451900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358890755 0x4900c28214e6 0x1274080430c25 0x46224e008ca8 0xa90a0e612880 WTree4.empty WTree4.empty))) (WTree4.node 34358956260 0x291010321ca6 0x12101502218e3 0x2519d20110c8 0x1250904332900 (WTree4.node 34358955084 0x2910103390c5 0x1210150221cc3 0x2519d2011888 0x1250904332900 (WTree4.node 34358954402 0x291010339885 0x12101502218e3 0x2519d20110c8 0x1250904332900 (WTree4.node 34358954340 0x2910103390c5 0x12101502218e3 0x2519d20110c8 0x1250904332900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358955270 0x1220206139885 0xe9400c328824 0x2519d2011888 0x1250904332900 (WTree4.node 34358955146 0x291010339885 0x1210150221cc3 0x2519d2011888 0x1250904332900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34358959109 0xe90190128883 0x1274004620c25 0x2519d2011888 0x1250904332900 (WTree4.node 34358958241 0x12202061390c5 0xe9400c4104a3 0x2519d20110c8 0x1250904332900 (WTree4.node 34358957190 0x2910103214e6 0x1210150221cc3 0x2519d2011888 0x1250904332900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358968524 0x294004730ca4 0x1244140309cc2 0x274946201904 0x1230944622900 WTree4.empty WTree4.empty)))) (WTree4.node 34359083334 0x1210204639464 0x89180a830827 0x2519d2011888 0x1250904332900 (WTree4.node 34358986849 0x101480e230ca4 0x1200a0c411ca3 0x2519d22010c8 0x1230944622900 (WTree4.node 34358972549 0x291010321ca6 0x12101902214e3 0x2519d2030888 0x1250904351900 (WTree4.node 34358970629 0x2910103390c5 0x12101902214e3 0x2519d2030888 0x1250904351900 (WTree4.node 34358970505 0x126400a709043 0x294080431c65 0x274946011904 0x1250904332900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34358985798 0xe9020c208ca4 0x1274006620825 0x2519d2201888 0x1230944622900 (WTree4.node 34358984930 0xe9020c209464 0x1274006620445 0x2519d22010c8 0x1230944622900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34359001219 0xe9020c129043 0x1252004830c27 0x4519d2009888 0x1230944432900 (WTree4.node 34359001157 0xe9020c128883 0x1252004830c27 0x4519d2009888 0x1230944432900 (WTree4.node 34358987779 0x101480e231464 0x1200a0c4114e3 0x2519d2201888 0x1230944622900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34359083210 0x1210204638ca4 0x89180a830827 0x2519d2011888 0x1250904332900 WTree4.empty WTree4.empty))) (WTree4.node 34359216344 0x12200d0121ca6 0xe94180309482 0xa11a4e601048 0x670a50a11880 (WTree4.node 34359087173 0xc8480e509043 0x120220c1194e2 0x4519d2009888 0x1250904332900 (WTree4.node 34359085315 0x2848047190c5 0x12040c2539046 0x2519d2030888 0x1250904351900 (WTree4.node 34359085129 0x284804719885 0x12040c2538886 0x2519d2030888 0x1250904351900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34359115843 0xe9020c209464 0x1274080430c25 0xa11a4e031048 0xe30a448510c0 (WTree4.node 34359087235 0xc8480e508883 0x120220c1194e2 0x4519d2009888 0x1250904332900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34359216716 0xe9020c128883 0x12740c0620445 0xa11a4e601048 0x670a50a11880 (WTree4.node 34359216530 0xe9020c129043 0x12740c0620825 0xa11a4e601048 0x670a50a11880 (WTree4.node 34359216468 0xe9020c128883 0x12740c0620825 0xa11a4e601048 0x670a50a11880 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34359216778 0xe9020c129043 0x12740c0620445 0xa11a4e601048 0x670a50a11880 WTree4.empty WTree4.empty)))))) (WTree4.node 68705116320 0x1201050321ca6 0xe84980309482 0x25124e020cc8 0x12309444520c0 (WTree4.node 34359312451 0xe9020c209464 0x1274080430c25 0xa11a4e031048 0x670a50251880 (WTree4.node 34359247430 0xe9020c208ca4 0x1274006620825 0x2519d2030888 0x12508c8251900 (WTree4.node 34359222662 0x101480e2190c5 0x894140309cc2 0x12538c20410c2 0x12508c8232900 (WTree4.node 34359220369 0x12200d0121ca6 0xe94180221423 0xa11a4e601048 0x670a50a11880 (WTree4.node 34359218822 0xe9020c110ca4 0x12740c0620445 0xa11a4e601048 0x670a50a11880 (WTree4.node 34359218388 0xe9020c111464 0x12740c0620825 0xa11a4e601048 0x670a50a11880 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34359222476 0x101480e219885 0x894140309cc2 0x12538c20410c2 0x12508c8232900 (WTree4.node 34359220741 0x2912003390c5 0x121020c2214e3 0xa11a4e601048 0x670a50a11880 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34359226501 0xe9020c111464 0x1274080620c25 0xa11a4e601048 0x670a50a11880 (WTree4.node 34359224581 0xe9020c128883 0x1274080620c25 0xa11a4e601048 0x670a50a11880 (WTree4.node 34359224457 0x12140062390c5 0x294080431c65 0x274946011904 0x12508c8232900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34359247058 0xe9020c209464 0x1274006620445 0x2519d2030888 0x12508c8251900 WTree4.empty WTree4.empty))) (WTree4.node 34359279942 0x1210204639464 0x89180a830827 0x2519d2011888 0x1250906232900 (WTree4.node 34359255109 0x284804719885 0x1202846831047 0x4519d2009888 0x12508c8232900 (WTree4.node 34359249411 0x101480e231464 0x1200a0c4114e3 0x2519d2030888 0x12508c8251900 (WTree4.node 34359248977 0x101480e230ca4 0x1200a0c411ca3 0x2519d2030888 0x12508c8251900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34359279818 0x1210204638ca4 0x89180a830827 0x2519d2011888 0x1250906232900 (WTree4.node 34359255171 0x2848047190c5 0x1202846831047 0x4519d2009888 0x12508c8232900 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 34359283781 0xc8480e509043 0x120220c1194e2 0x4519d2009888 0x1250906232900 (WTree4.node 34359281923 0x2848047190c5 0x12040c2539046 0x2519d2030888 0x1250906251900 (WTree4.node 34359281737 0x284804719885 0x12040c2538886 0x2519d2030888 0x1250906251900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 34359283843 0xc8480e508883 0x120220c1194e2 0x4519d2009888 0x1250906232900 WTree4.empty WTree4.empty)))) (WTree4.node 68704981520 0xe90050611464 0x1063a40328444 0x12819ca008886 0x12508c44520c0 (WTree4.node 68704916496 0x1270810230ca4 0xc849c0328444 0x10938ca0088c4 0x12708c48228c0 (WTree4.node 34359478403 0x10649c0508883 0x1200946830887 0x2641049014e3 0x1230988512900 (WTree4.node 34359478341 0x10649c0509043 0x1200946830887 0x2641049014e3 0x1230988512900 (WTree4.node 34359476422 0x1200a08219ca6 0x1044806728826 0xa119d2031048 0xa90a0c712880 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68704916000 0x4902023390c5 0x1263a00328444 0x851a4e0088c8 0x12309482520c0 (WTree4.node 68704908320 0xe90a00611464 0x1220810519cc4 0x10748ca0088c4 0x12309482520c0 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 68704973344 0xc9020e509043 0x1263a00328444 0x851a4e0088c8 0x12309444520c0 (WTree4.node 68704920584 0x1203a02611464 0x101480e4118a3 0x6429d20088c8 0x12708c48510c0 (WTree4.node 68704919840 0x1201046821ca6 0x284880538c86 0x851a4e0088c8 0x12309482520c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68704973840 0xe90810611464 0x10649c0328444 0x12838ca0088c4 0x12508c44520c0 WTree4.empty WTree4.empty))) (WTree4.node 68705014280 0x12200c2821ca6 0x1063a40328444 0x109194e008886 0x12508864520c0 (WTree4.node 68705005856 0x1201882821ca6 0x284880538c86 0x851a4e0088c8 0x12409443520c0 (WTree4.node 68704985608 0x1220046821ca6 0x1063a40328444 0x109194e008886 0x12508c44520c0 (WTree4.node 68704985360 0x1220046821ca6 0x2312406220e5 0x10919ca008886 0x12508c44520c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68705014032 0x12200c2821ca6 0x2312406220e5 0x10919ca008886 0x12508864520c0 (WTree4.node 68705006600 0x1203a02230ca4 0x101480e4118a3 0x6429d20088c8 0x12708c48510c0 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 68705110560 0x12010503390c5 0xe84980328444 0x25124e020cc8 0x12309444520c0 (WTree4.node 68705102880 0x12010503390c5 0x1073240328444 0x1014946039844 0x12309c48228c0 (WTree4.node 68705018120 0x1211006821ca6 0x10149c04118a3 0x109194e008886 0x12508864520c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68705111056 0x12010503390c5 0x1063a40328444 0x41494e019106 0xe30a44851880 WTree4.empty WTree4.empty))))) (WTree4.node 68705231874 0x4900468214e6 0xe83240328824 0x122194e00a086 0x12309c4851880 (WTree4.node 68705200416 0x128004e230ca4 0x294080538c86 0x25124e020cc8 0x12409443520c0 (WTree4.node 68705145860 0x1203850611464 0x1063a40518824 0x6249ca009106 0x126088e850ca0 (WTree4.node 68705143072 0x1203a02611464 0x2312406220e5 0x22498803a065 0x12409443520c0 (WTree4.node 68705131552 0x1203850611464 0x1073240328444 0x1014946039844 0xc90890751460 (WTree4.node 68705117188 0x12010503390c5 0x1063a40518824 0x6249ca009106 0x12309c4851880 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68705144992 0x1203a02628883 0x2312406220e5 0x22498803a065 0x12409443520c0 (WTree4.node 68705143816 0xe9020c128883 0x128380c309482 0x8129d2010cc8 0x126088e850ca0 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 68705196576 0x109004e611464 0x1273200328444 0x25124e020cc8 0x12309444520c0 (WTree4.node 68705174530 0x128080e231464 0x10649c0328824 0x494188008ce5 0x650a444520c0 (WTree4.node 68705173600 0x12010503390c5 0x1063a40328444 0x4349ca00a086 0xa30a44451900 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68705197072 0x1263810509043 0xe93200328444 0x22494e019106 0x12508883520c0 WTree4.empty WTree4.empty))) (WTree4.node 68705210512 0x120404e219885 0x284880538c86 0x412a4e0190c8 0x126088e81a8a0 (WTree4.node 68705203204 0x1201050719885 0x1063a40518824 0x6249ca009106 0x12309c4851880 (WTree4.node 68705202336 0x128004e219885 0x294080538c86 0x25124e020cc8 0x12409443520c0 (WTree4.node 68705201160 0x12200503390c5 0x1073240328444 0xc928c2041c82 0x12309c4851880 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68705208840 0x1270202611464 0xe9400c309482 0x2229d20190c8 0x12508883520c0 (WTree4.node 68705208592 0x120404e230ca4 0x284880538c86 0x412a4e0190c8 0x126088e81a8a0 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 68705214724 0xe64a00509043 0xc83a4a010c81 0x120394620a0c4 0x12309c4851880 (WTree4.node 68705214600 0x1270202628883 0xe9400c328444 0x2229d20190c8 0x12508883520c0 (WTree4.node 68705210884 0x126400e509043 0xc941c0518824 0x6249ca009106 0x1250990750880 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68705230944 0xc74a00509043 0x294004538c86 0x1224188009c65 0x12309444520c0 WTree4.empty WTree4.empty)))) (WTree4.node 68705372688 0x12200503390c5 0xe94180328444 0x222a4e0190c8 0x12508c82520c0 (WTree4.node 68705271880 0x1270202611464 0xe9400c309482 0x6229d20090c8 0x126088e850ca0 (WTree4.node 68705247233 0x1053a4c020462 0x1283980221423 0xc90088839423 0x1050992750880 (WTree4.node 68705239554 0x12808047190c5 0x10649c0328824 0x494188008ce5 0xe50a4c850880 (WTree4.node 68705239120 0x1280804719885 0x10649c0328444 0x49410c008ce5 0xe50a4c850880 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68705260546 0x4900c28214e6 0xe83240328824 0x122194e00a086 0x126088e850ca0 (WTree4.node 68705259616 0xe90050611464 0x1073240328444 0x1224188009c65 0x12409443520c0 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 68705364512 0x109004e230ca4 0x1273200328444 0x25124e020cc8 0x12309482520c0 (WTree4.node 68705275905 0xc5424e020462 0x1274180221423 0xc90088839423 0x1050a4c750880 (WTree4.node 68705272066 0x1270202610ca4 0xe9400c3090a2 0x6229d20090c8 0x126088e850ca0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68705365008 0x12200503390c5 0x1073240328444 0x291188041c65 0x12508c82520c0 WTree4.empty WTree4.empty))) (WTree4.node 68705397768 0x12200503390c5 0x1073240328444 0xc928c2041c82 0x670a502228c0 (WTree4.node 68705393184 0x109004e611464 0x1273200328444 0x25124e020cc8 0x12309482520c0 (WTree4.node 68705378820 0x12010503390c5 0x1063a40518824 0x6249ca009106 0x12509cc850880 (WTree4.node 68705378448 0x1220050321ca6 0xe94180309482 0x222a4e0190c8 0x12508c82520c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68705397024 0x1203a02611464 0x2248c06410a7 0x25124e020cc8 0x12209483520c0 (WTree4.node 68705393680 0x1270190128883 0x1073240328444 0x291188041c65 0x12508864520c0 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 68705405200 0x1204044719885 0x284880538c86 0x412a4e0190c8 0x126088e81a8a0 (WTree4.node 68705399812 0x1201050719885 0x1063a40518824 0x6249ca009106 0x670a502228c0 (WTree4.node 68705398944 0x1203a02628883 0x2248c06410a7 0x25124e020cc8 0x12209483520c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68705405448 0x127020c128883 0xe9400c309482 0x2229d20190c8 0x12508864520c0 WTree4.empty WTree4.empty))))))) (WTree4.node 68706376196 0x2902043390c5 0x1073240518824 0x121194e012086 0x12509cc850880 (WTree4.node 68705896968 0x127020c128883 0xe9400c309482 0x2229d20190c8 0x12508c44520c0 (WTree4.node 68705594372 0x290204719885 0x1073240518824 0x121194e012086 0x126088e850ca0 (WTree4.node 68705462792 0x2900903390c5 0x1211010519cc4 0x2229d20190c8 0x12508864520c0 (WTree4.node 68705435728 0x128080e230ca4 0x10649c0328444 0x49410c008ce5 0xe50a50650880 (WTree4.node 68705411332 0xe64a00509043 0xc83a4a010c81 0x120394620a0c4 0x670a502228c0 (WTree4.node 68705411208 0x127020c111464 0xe9400c328444 0x2229d20190c8 0x12508864520c0 (WTree4.node 68705407492 0xe90190128883 0xe64240518824 0x122194e00a086 0x125098e850880 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68705428482 0x4900468214e6 0xe83240328824 0x122194e00a086 0x670a502228c0 (WTree4.node 68705427552 0xc74a00509043 0x294004538c86 0x1224188009c65 0x12309482520c0 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 68705458704 0xc8480e509043 0xe93200328444 0x1282846039882 0x12508864520c0 (WTree4.node 68705443841 0x1270810230ca4 0x1074980221423 0x494188008ce5 0xe50a12650880 (WTree4.node 68705436162 0x128080e231464 0x10649c0328824 0x494188008ce5 0xe50a50650880 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68705462544 0x1210204719885 0x291200519cc4 0x222a4e0190c8 0x12508864520c0 WTree4.empty WTree4.empty))) (WTree4.node 68705522178 0x106480e508883 0x10931c0328824 0x122194e00a086 0x125098e850880 (WTree4.node 68705493072 0x490046821ca6 0xe83240328444 0x12219ca00a086 0x12509cc850880 (WTree4.node 68705464836 0x1201050719885 0x1063a40518824 0x6249ca009106 0x12509cc850880 (WTree4.node 68705464464 0x1210204730ca4 0x291200519cc4 0x222a4e0190c8 0x12508864520c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68705521744 0x106480e509043 0x10931c0328444 0x12219ca00a086 0x125098e850880 (WTree4.node 68705493506 0x4900468214e6 0xe83240328824 0x122194e00a086 0x12509cc850880 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 68705529857 0x1270810611464 0xe94180221423 0x6249ca009106 0x125098e850880 (WTree4.node 68705526018 0x2900868214e6 0x12110105198e4 0x6229d20090c8 0x126088e850ca0 (WTree4.node 68705525832 0x290086821ca6 0x1211010519cc4 0x6229d20090c8 0x126088e850ca0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68705593504 0x1201890121ca6 0xe84980309482 0x25124e020cc8 0x12409462520c0 WTree4.empty WTree4.empty)))) (WTree4.node 68705722436 0xe64240509043 0x8901503098e2 0x122194e00a086 0x1250990750880 (WTree4.node 68705665092 0x12110103390c5 0x832992011d01 0xc90088839423 0x1050a4c750880 (WTree4.node 68705607812 0x290204730ca4 0x1073240518824 0x12139460120c4 0x126088e850ca0 (WTree4.node 68705602052 0x12008903390c5 0xe83240518824 0x6149ca011106 0x1050a4c750880 (WTree4.node 68705601680 0x12200d0121ca6 0xe94180309482 0x222a4e0190c8 0x12508883520c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68705651714 0x4148068214e6 0xe94180328824 0x121194e012086 0x126088e850ca0 (WTree4.node 68705650784 0x414806821ca6 0xe94180328444 0x1213946041844 0xc90890751460 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 68705716304 0x1263a00509043 0x107480c309482 0x2938ca0408c4 0x1250990750880 (WTree4.node 68705667073 0x109080e230ca4 0x1274180221423 0x6149ca011106 0x1050a4c750880 (WTree4.node 68705665154 0x1211010339885 0x832992011d01 0xc90088839423 0x1050a4c750880 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68705716738 0x1263a00508883 0x107480c3090a2 0x2939460408c4 0x1250990750880 WTree4.empty WTree4.empty))) (WTree4.node 68705888544 0x12801c2611464 0x294080538c86 0x25124e020cc8 0x12309482520c0 (WTree4.node 68705779778 0x290204638ca4 0x1073240328824 0x12139460120c4 0x126088e850ca0 (WTree4.node 68705724417 0x1263a00509043 0x107480c4104a3 0x2939460408c4 0x1250990750880 (WTree4.node 68705722498 0xe64240508883 0x8901503098e2 0x122194e00a086 0x1250990750880 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68705885200 0x1270190128883 0x1073240328444 0x291188041c65 0x12508c44520c0 (WTree4.node 68705884704 0x4902023390c5 0x1073240328444 0x1254046031c82 0x12309482520c0 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 68705891332 0xe90190509043 0xe83240518824 0x122194e00a086 0x12708c48510c0 (WTree4.node 68705890464 0x12801c2628883 0x294080538c86 0x25124e020cc8 0x12309482520c0 (WTree4.node 68705889288 0x1210204719885 0xe83240328444 0xc908ca041c44 0x12708c48510c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68705896720 0x120404e230ca4 0x284880538c86 0x412a4e0190c8 0x670a502510c0 WTree4.empty WTree4.empty))))) (WTree4.node 68706017352 0x2900903390c5 0x1211010519cc4 0x6229d20090c8 0x12708c48510c0 (WTree4.node 68705948674 0xe90190129043 0xe83240328824 0x122194e00a086 0x12708c48510c0 (WTree4.node 68705917960 0x12102043390c5 0xe83240328444 0xc908ca041c44 0x12708c48510c0 (WTree4.node 68705902728 0x127020c111464 0xe9400c328444 0x2229d20190c8 0x12508c44520c0 (WTree4.node 68705899012 0x1203850611464 0x1063a40518824 0x6249ca009106 0x12509cc850880 (WTree4.node 68705898640 0x120404e219885 0x284880538c86 0x412a4e0190c8 0x670a502510c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68705917216 0x12801c2230ca4 0x294080538c86 0x25124e020cc8 0x12309482520c0 (WTree4.node 68705902852 0x2900903390c5 0x12110103298e4 0x6229d20090c8 0x12708c48510c0 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 68705931524 0x290090719885 0x12110103298e4 0x6229d20090c8 0x12708c48510c0 (WTree4.node 68705931400 0x127020c111464 0x2312406220e5 0x10928c2039882 0x12708c48228c0 (WTree4.node 68705929480 0x127020c128883 0x2312406220e5 0x10928c2039882 0x12708c48228c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68705947744 0x4902023390c5 0x1073240328444 0x1224188009c65 0x12309482520c0 WTree4.empty WTree4.empty))) (WTree4.node 68705986824 0x1014804719885 0x294080538c86 0x12828c2039882 0x12508c44520c0 (WTree4.node 68705964033 0x1270a00230ca4 0x107480c4104a3 0x494188008ce5 0xe50a50650880 (WTree4.node 68705960194 0x127020c129043 0xe9400c3090a2 0x6229d20090c8 0x12708c48510c0 (WTree4.node 68705960008 0x127020c128883 0xe9400c309482 0x6229d20090c8 0x12708c48510c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68705982984 0x290090719885 0x1211010519cc4 0x2229d20190c8 0x12508c44520c0 (WTree4.node 68705982736 0x12102043390c5 0x291200519cc4 0x222a4e0190c8 0x12508c44520c0 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 68706013264 0x4900c2821ca6 0xe83240328444 0x12219ca00a086 0x12509cc850880 (WTree4.node 68705988868 0x127020c509043 0xe9400c1190a2 0x6229d20090c8 0x12708c48510c0 (WTree4.node 68705988744 0x1014804730ca4 0x294080538c86 0x12828c2039882 0x12508c44520c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68706013698 0x4900c28214e6 0xe83240328824 0x122194e00a086 0x12509cc850880 WTree4.empty WTree4.empty)))) (WTree4.node 68706143234 0x4148068214e6 0xe94180328824 0x121194e012086 0x12309c4851880 (WTree4.node 68706114564 0x2902043390c5 0x1073240518824 0x121194e012086 0x12309c4851880 (WTree4.node 68706046024 0x290090719885 0x1211010519cc4 0x6229d20090c8 0x12708c48510c0 (WTree4.node 68706021377 0x1213810230ca4 0xe94180221423 0x6249ca009106 0x12509cc850880 (WTree4.node 68706017538 0x290090339885 0x12110105198e4 0x6229d20090c8 0x12708c48510c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68706113696 0x12801c4130ca4 0x294080538c86 0x25124e020cc8 0x12309444520c0 (WTree4.node 68706046210 0x2900907190c5 0x12110105198e4 0x6229d20090c8 0x12708c48510c0 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 68706128004 0x1210204730ca4 0xe83240518824 0xe928c2041882 0x650a444520c0 (WTree4.node 68706126084 0x1210204719885 0xe83240518824 0xe928c2041882 0x650a444520c0 (WTree4.node 68706125960 0x12202061390c5 0xe9400c328444 0x2229d20190c8 0x12509043520c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68706142304 0x414806821ca6 0xe94180328444 0x1213946041844 0x12309c48228c0 WTree4.empty WTree4.empty))) (WTree4.node 68706242628 0x126400e509043 0x8940c0538826 0x6249ca009106 0x1250990750880 (WTree4.node 68706158593 0x1273200509043 0x109380c4104a3 0x6149ca011106 0xe50a4c850880 (WTree4.node 68706156674 0x1273200508883 0x832a4c0120e1 0xc90088839423 0xe50a4c850880 (WTree4.node 68706156612 0x1273200509043 0x832a4c0120e1 0xc90088839423 0xe50a4c850880 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68706240770 0x121400e231464 0xe84980328824 0xe928c2041882 0xe50a4c812880 (WTree4.node 68706240584 0x121400e230ca4 0xe84980328444 0xe928c2041882 0xe50a4c812880 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 68706271298 0x290204638ca4 0x1073240328824 0x12139460120c4 0x12309c4851880 (WTree4.node 68706244609 0x126400e509043 0xe84980221423 0x2939460408c4 0x1250990750880 (WTree4.node 68706242690 0x126400e508883 0x8940c0538826 0x6249ca009106 0x1250990750880 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68706375824 0x12102062390c5 0x291200519cc4 0x222a4e0190c8 0x12508c82520c0 WTree4.empty WTree4.empty)))))) (WTree4.node 68711699072 0x12801cc111464 0x294080519cc4 0x812a4e0188c8 0xc90890751460 (WTree4.node 68711305984 0x12100c4821ca6 0x2918806410a7 0x832a4e0088c8 0x12409443520c0 (WTree4.node 68706439236 0x1273010509043 0x8928c0830827 0x6249ca009106 0x125098e850880 (WTree4.node 68706410564 0x12110103390c5 0x8928c0830827 0x6249ca009106 0x12509cc850880 (WTree4.node 68706381956 0x1210204730ca4 0xe83240518824 0xe928c2041882 0xe50a50612880 (WTree4.node 68706380036 0x1210204719885 0xe83240518824 0xe928c2041882 0xe50a50612880 (WTree4.node 68706379912 0x127020a609043 0xe9400c328444 0x2229d20190c8 0x12508c82520c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68706404866 0x4148068214e6 0xe94180328824 0x121194e012086 0x12509cc850880 (WTree4.node 68706404432 0x414806821ca6 0xe94180328444 0x12119ca012086 0x12509cc850880 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 68706437192 0x1214004719885 0xe84980328444 0xe928c2041882 0xe50a50612880 (WTree4.node 68706412545 0x414806821ca6 0xe94180221423 0x121194e012086 0x12509cc850880 (WTree4.node 68706410626 0x1211010339885 0x8928c0830827 0x6249ca009106 0x12509cc850880 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68706437378 0x12140047190c5 0xe84980328824 0xe928c2041882 0xe50a50612880 WTree4.empty WTree4.empty))) (WTree4.node 68711208448 0x4902023390c5 0x1263a00328444 0x832a4e0088c8 0x12309482520c0 (WTree4.node 68706467906 0x290204638ca4 0x1073240328824 0x12139460120c4 0x670a502228c0 (WTree4.node 68706441217 0xe93010509043 0xe84980221423 0x121194e012086 0x125098e850880 (WTree4.node 68706439298 0x1273010508883 0x8928c0830827 0x6249ca009106 0x125098e850880 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68706633858 0x2248068214e6 0x12740c0620825 0x2939460408c4 0x1250990750880 (WTree4.node 68706633796 0x224806821ca6 0x12740c0620825 0x2939460408c4 0x1250990750880 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 68711277312 0x1200886821ca6 0x2348806220e5 0x832a4e0088c8 0x12309444520c0 (WTree4.node 68711265792 0xc9020e509043 0x1263a00328444 0x832a4e0088c8 0x12309444520c0 (WTree4.node 68711212288 0x1201046821ca6 0x284880538c86 0x832a4e0088c8 0x12309482520c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68711298304 0x1201882821ca6 0x284880538c86 0x832a4e0088c8 0x12409443520c0 WTree4.empty WTree4.empty)))) (WTree4.node 68711506304 0x109004e628883 0x1273200309482 0x812a4e0188c8 0x12309c48228c0 (WTree4.node 68711489024 0x109004e611464 0x1273200328444 0x812a4e0188c8 0x12309c48228c0 (WTree4.node 68711435520 0x1203a02611464 0x2312406220e5 0x22494e020d06 0x12409443520c0 (WTree4.node 68711408768 0x1201050321ca6 0xe84980309482 0x812a4e0188c8 0x12309c48228c0 (WTree4.node 68711403008 0x12010503390c5 0xe84980328444 0x812a4e0188c8 0x12309c48228c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68711466048 0x12010503390c5 0x1063a40328444 0x43494e009106 0xa30a44451900 (WTree4.node 68711437440 0x1203a02628883 0x2312406220e5 0x22494e020d06 0x12409443520c0 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 68711500544 0x12801c2611464 0x294080519cc4 0x812a4e0188c8 0xc90890751460 (WTree4.node 68711494784 0x12801c2628883 0x294080538c86 0x812a4e0188c8 0xc90890751460 (WTree4.node 68711492864 0x12801c2611464 0x294080538c86 0x812a4e0188c8 0xc90890751460 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68711502464 0x12801c2628883 0x294080519cc4 0x812a4e0188c8 0xc90890751460 WTree4.empty WTree4.empty))) (WTree4.node 68711670400 0x109004e219885 0x1273200309482 0x812a4e0188c8 0x6909d02510c0 (WTree4.node 68711552064 0xe90050611464 0x1073240328444 0x122410c008ce5 0x12409443520c0 (WTree4.node 68711531072 0xc93a00509043 0xe8480c309482 0x122220c008ca7 0x12309444520c0 (WTree4.node 68711523392 0xc74a00509043 0x294004538c86 0x122410c008ce5 0x12309444520c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68711656960 0x109004e230ca4 0x1273200328444 0x812a4e0188c8 0x6909d02510c0 (WTree4.node 68711563584 0x4900503390c5 0x2312406220e5 0x1283088009ca3 0x12409443520c0 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 68711691392 0x12801cc111464 0x294080538c86 0x812a4e0188c8 0xc90890751460 (WTree4.node 68711689472 0x12801cc128883 0x294080538c86 0x812a4e0188c8 0xc90890751460 (WTree4.node 68711685632 0x109004e611464 0x1273200328444 0x812a4e0188c8 0x6909d02510c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68711697152 0x12801cc128883 0x294080519cc4 0x812a4e0188c8 0xc90890751460 WTree4.empty WTree4.empty))))) (WTree4.node 68712223104 0x127400c520462 0x2248c06220e5 0xc9094603a044 0xe908c4851880 (WTree4.node 68711943232 0x414806821ca6 0xe94180328444 0x12138ca0408c4 0xc90890751460 (WTree4.node 68711785024 0x12008903390c5 0x10649c0328444 0x432a4e0090c8 0x127094c812880 (WTree4.node 68711727680 0xc93a00509043 0xe8480c309482 0x122220c008ca7 0x12309482520c0 (WTree4.node 68711720000 0xc74a00509043 0x294004538c86 0x122410c008ce5 0x12309482520c0 (WTree4.node 68711702912 0x109004e628883 0x1273200309482 0x812a4e0188c8 0x6909d02510c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68711756416 0x12041c2628883 0x2348806220e5 0x222a4e020cc8 0x12209483520c0 (WTree4.node 68711754496 0x12041c2611464 0x2348806220e5 0x222a4e020cc8 0x12209483520c0 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 68711885952 0x1203a04130ca4 0x1074980309482 0x242a4e010cc8 0xe908d0251880 (WTree4.node 68711817536 0x4908103390c5 0x2248c06410a7 0x122220c008ca7 0x12209483520c0 (WTree4.node 68711813696 0xe90050611464 0xe83240328444 0x122220c008ca7 0x12209483520c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68711893632 0x128004c711464 0xe93200309482 0x242a4e010cc8 0xe908d0251880 WTree4.empty WTree4.empty))) (WTree4.node 68712182912 0x127400c111464 0x2248c06410a7 0xc9094603a044 0xe908c4851880 (WTree4.node 68712014016 0x12041c2628883 0xe84980309482 0x232a4e0110c8 0x1260950712880 (WTree4.node 68712008256 0x12041c2611464 0xe84980328444 0x232a4e0110c8 0x1260950712880 (WTree4.node 68711956672 0x4148068390c5 0xe94180309482 0x12119ca040886 0xc90890751460 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68712180992 0x127400c128883 0x2248c06410a7 0xc9094603a044 0xe908c4851880 (WTree4.node 68712177152 0x1270190128883 0x1073240328444 0xc9284603a082 0xe908c4851880 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 68712194432 0x1270190111464 0x1073240309482 0xc9284603a082 0xe908c4851880 (WTree4.node 68712190592 0x127400c111464 0x2248c06220e5 0xc9094603a044 0xe908c4851880 (WTree4.node 68712188672 0x127400c128883 0x2248c06220e5 0xc9094603a044 0xe908c4851880 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68712209664 0x127400c509043 0x2248c06410a7 0xc9094603a044 0xe908c4851880 WTree4.empty WTree4.empty)))) (WTree4.node 68712448192 0x4148068390c5 0xe94180309482 0x12119ca040886 0x12309c48228c0 (WTree4.node 68712309056 0x29020e230ca4 0x221a406220e5 0x122220c008ca7 0x12309444520c0 (WTree4.node 68712274688 0x1210090719885 0x4918406410a7 0x222a4e020cc8 0x12309444520c0 (WTree4.node 68712251712 0xe90202611464 0x2312406220e5 0x1283088009ca3 0x12309482520c0 (WTree4.node 68712240192 0x4902023390c5 0x1073240328444 0x122410c008ce5 0x12309482520c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68712305216 0xe94040611464 0x4148066410a7 0x122220c008ca7 0x12309444520c0 (WTree4.node 68712280448 0x1210090730ca4 0x4918406410a7 0x222a4e020cc8 0x12309444520c0 WTree4.empty WTree4.empty) WTree4.empty)) (WTree4.node 68712417664 0x12801c4119885 0x294080519cc4 0x812a4e0188c8 0x12309c48228c0 (WTree4.node 68712406144 0x12801c4130ca4 0x294080538c86 0x812a4e0188c8 0x12309c48228c0 (WTree4.node 68712337728 0x2901d0230ca4 0x221a406220e5 0x122220c008ca7 0x12409443520c0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68712434752 0x414806821ca6 0xe94180328444 0x12138ca0408c4 0x12309c48228c0 WTree4.empty WTree4.empty))) (WTree4.node 68712696384 0x414806821ca6 0xe94180328444 0x1272846041882 0x127094c812880 (WTree4.node 68712667776 0xe9400a609043 0x2348806220e5 0x1282846031c82 0x12309482520c0 (WTree4.node 68712534208 0x290090321ca6 0x221a406220e5 0x12119ca040886 0x890a043514e0 (WTree4.node 68712532288 0x2900903390c5 0x221a406220e5 0x12119ca040886 0x890a043514e0 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68712671616 0xe9400a620462 0x2348806220e5 0x1282846031c82 0x12309482520c0 WTree4.empty WTree4.empty)) (WTree4.node 68712730816 0x291010321ca6 0x2248c06410a7 0x12119ca040886 0x122098e81a8a0 (WTree4.node 68712728896 0x2910103390c5 0x2248c06410a7 0x12119ca040886 0x122098e81a8a0 (WTree4.node 68712702144 0x4148068390c5 0xe94180309482 0x1272846041882 0x127094c812880 WTree4.empty WTree4.empty) WTree4.empty) (WTree4.node 68712925376 0x120404c711464 0xe84980309482 0x232a4e0110c8 0x1270950612880 WTree4.empty WTree4.empty)))))))))

private def c2_bit (m k : ℕ) : ℕ :=
  (m >>> k) &&& 1

private lemma c2_bit_eq (m k : ℕ) : c2_bit m k = (m / 2 ^ k) % 2 := by
  simp only [c2_bit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

private lemma c2_bit_le_one (m k : ℕ) : c2_bit m k ≤ 1 := by
  rw [c2_bit_eq]
  omega

private lemma c2_bit_div (m s k : ℕ) : c2_bit (m / 2 ^ s) k = c2_bit m (s + k) := by
  simp only [c2_bit_eq, Nat.div_div_eq_div_mul, pow_add]

private lemma c2_bit_mod (m w k : ℕ) (hk : k < w) : c2_bit (m % 2 ^ w) k = c2_bit m k := by
  simp only [c2_bit_eq]
  have h1 : 2 ^ w = 2 ^ k * 2 ^ (w - k) := by rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hk)]
  have h2 : 2 ^ (w - k) = 2 * 2 ^ (w - k - 1) := by
    obtain ⟨d, hd⟩ : ∃ d, w - k = d + 1 := ⟨w - k - 1, by omega⟩
    rw [hd, pow_succ', Nat.add_sub_cancel]
  rw [h1, Nat.mod_mul_right_div_self, h2, Nat.mod_mul_right_mod]

private def c2_packBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * c2_packBits bs

private lemma c2_packBits_lt (l : List Bool) : c2_packBits l < 2 ^ l.length := by
  induction l with
  | nil => simp [c2_packBits]
  | cons b bs ih =>
    simp only [c2_packBits, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

private lemma c2_packBits_lt_of_len (l : List Bool) (k : ℕ) (h : l.length = k) :
    c2_packBits l < 2 ^ k :=
  h ▸ c2_packBits_lt l

private lemma c2_bit_packBits (l : List Bool) (k : ℕ) :
    c2_bit (c2_packBits l) k = if l.getD k false then 1 else 0 := by
  induction l generalizing k with
  | nil => simp [c2_packBits, c2_bit_eq]
  | cons b bs ih =>
    cases k with
    | zero =>
      simp only [c2_packBits, c2_bit_eq, pow_zero, Nat.div_one, List.getD_cons_zero]
      cases b <;> simp
    | succ k =>
      simp only [c2_packBits, c2_bit_eq, pow_succ', List.getD_cons_succ]
      rw [← Nat.div_div_eq_div_mul]
      have hdiv : ((if b then 1 else 0) + 2 * c2_packBits bs) / 2 = c2_packBits bs := by
        cases b
        · simp
        · simp only [↓reduceIte]; omega
      rw [hdiv]
      simpa [c2_bit_eq] using ih k

private lemma c2_bit_packBits_zero (b : Bool) (bs : List Bool) :
    c2_bit (c2_packBits (b :: bs)) 0 = if b then 1 else 0 :=
  c2_bit_packBits (b :: bs) 0

private lemma c2_bit_packBits_succ (b : Bool) (bs : List Bool) (k : ℕ) :
    c2_bit (c2_packBits (b :: bs)) (k + 1) = c2_bit (c2_packBits bs) k := by
  rw [c2_bit_packBits, c2_bit_packBits]; rfl

private lemma c2_ite_not_beq_zero (b : Bool) : ((if !b then 1 else 0) == 0) = b := by
  cases b <;> rfl

private def c2_pairIdx7 (u v : ℕ) : ℕ :=
  u * (13 - u) / 2 + (v - u - 1)

private def c2_getRow7 (r0 r1 r2 r3 r4 r5 r6 i : ℕ) : ℕ :=
  match i with
  | 0 => r0
  | 1 => r1
  | 2 => r2
  | 3 => r3
  | 4 => r4
  | 5 => r5
  | _ => r6

private def c2_ws4 (w0 w1 w2 w3 : ℕ) : ℕ → ℕ
  | 0 => w0
  | 1 => w1
  | 2 => w2
  | _ => w3

private def c2_pop2 (r : ℕ) : ℕ :=
  c2_bit r 0 + c2_bit r 1

private def c2_pop3 (r : ℕ) : ℕ :=
  c2_bit r 0 + c2_bit r 1 + c2_bit r 2

private def c2_pop4 (r : ℕ) : ℕ :=
  c2_bit r 0 + c2_bit r 1 + c2_bit r 2 + c2_bit r 3

private def c2_pop5 (r : ℕ) : ℕ :=
  c2_bit r 0 + c2_bit r 1 + c2_bit r 2 + c2_bit r 3 + c2_bit r 4

private def c2_pop6 (r : ℕ) : ℕ :=
  c2_bit r 0 + c2_bit r 1 + c2_bit r 2 + c2_bit r 3 + c2_bit r 4 + c2_bit r 5

private def c2_compDegA (m i : ℕ) : ℕ :=
  match i with
  | 0 => c2_bit m 0 + c2_bit m 1 + c2_bit m 2 + c2_bit m 3 + c2_bit m 4 + c2_bit m 5
  | 1 => c2_bit m 0 + c2_bit m 6 + c2_bit m 7 + c2_bit m 8 + c2_bit m 9 + c2_bit m 10
  | 2 => c2_bit m 1 + c2_bit m 6 + c2_bit m 11 + c2_bit m 12 + c2_bit m 13 + c2_bit m 14
  | 3 => c2_bit m 2 + c2_bit m 7 + c2_bit m 11 + c2_bit m 15 + c2_bit m 16 + c2_bit m 17
  | 4 => c2_bit m 3 + c2_bit m 8 + c2_bit m 12 + c2_bit m 15 + c2_bit m 18 + c2_bit m 19
  | 5 => c2_bit m 4 + c2_bit m 9 + c2_bit m 13 + c2_bit m 16 + c2_bit m 18 + c2_bit m 20
  | _ => c2_bit m 5 + c2_bit m 10 + c2_bit m 14 + c2_bit m 17 + c2_bit m 19 + c2_bit m 20

private def c2_key107 (mB r0 r1 r2 r3 r4 r5 r6 compA : ℕ) : ℕ :=
  compA + 2097152 * (r0 + 4 * (r1 + 4 * (r2 + 4 * (r3 + 4 * (r4 + 4 * (r5 + 4 * (r6 + 4 * mB)))))))

private def c2_adj107 (mB r0 r1 r2 r3 r4 r5 r6 compA u v : ℕ) : Bool :=
  if u == 0 then v ≤ 7
  else if v ≤ 7 then c2_bit compA (c2_pairIdx7 (u - 1) (v - 1)) == 0
  else if u ≤ 7 then c2_bit (c2_getRow7 r0 r1 r2 r3 r4 r5 r6 (u - 1)) (v - 8) == 1
  else (mB &&& 1) == 1

private def c2_verify107 (mB r0 r1 r2 r3 r4 r5 r6 compA : ℕ) : Bool :=
  let (w0, w1, w2, w3) := lookupW4 tree107 (c2_key107 mB r0 r1 r2 r3 r4 r5 r6 compA)
  verifyWitness 10 4 (c2_adj107 mB r0 r1 r2 r3 r4 r5 r6 compA) (c2_ws4 w0 w1 w2 w3)

private def c2_allRange (lo : ℕ) (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => f (lo + k) && c2_allRange lo f k

private lemma c2_allRange_sound {lo n : ℕ} {f : ℕ → Bool}
    (h : c2_allRange lo f n = true) {x : ℕ} (hlo : lo ≤ x) (hhi : x < lo + n) :
    f x = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [c2_allRange, Bool.and_eq_true] at h
    by_cases hx : x = lo + k
    · subst hx; exact h.1
    · exact ih h.2 (by omega)

private def c2_inList (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => (x == y) || c2_inList x ys

private lemma c2_inList_sound {x : ℕ} {l : List ℕ} (h : c2_inList x l = true) : x ∈ l := by
  induction l with
  | nil => simp [c2_inList] at h
  | cons y ys ih =>
    simp only [c2_inList, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (ih h)

private def c2_allList (f : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | x :: xs => f x && c2_allList f xs

private lemma c2_allList_sound {f : ℕ → Bool} {l : List ℕ}
    (h : c2_allList f l = true) {x : ℕ} (hx : x ∈ l) : f x = true := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [c2_allList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact ih h.2 hmem

private lemma c2_allList_append (f : ℕ → Bool) (l1 l2 : List ℕ) :
    c2_allList f (l1 ++ l2) = (c2_allList f l1 && c2_allList f l2) := by
  induction l1 with
  | nil => simp [c2_allList]
  | cons x xs ih => simp [c2_allList, ih, Bool.and_assoc]

private def c2_masks6_2a : List ℕ := [3, 5, 6, 9, 10, 12, 17, 18]
private def c2_masks6_2b : List ℕ := [20, 24, 33, 34, 36, 40, 48]

private def c2_masks (w r : ℕ) : List ℕ :=
  match w, r with
  | 6, 0 => [0]
  | 6, 1 => [1, 2, 4, 8, 16, 32]
  | 6, 2 => c2_masks6_2a ++ c2_masks6_2b
  | 5, 0 => [0]
  | 5, 1 => [1, 2, 4, 8, 16]
  | 5, 2 => [3, 5, 6, 9, 10, 12, 17, 18, 20, 24]
  | 4, 0 => [0]
  | 4, 1 => [1, 2, 4, 8]
  | 4, 2 => [3, 5, 6, 9, 10, 12]
  | 3, 0 => [0]
  | 3, 1 => [1, 2, 4]
  | 3, 2 => [3, 5, 6]
  | 2, 0 => [0]
  | 2, 1 => [1, 2]
  | 2, 2 => [3]
  | _, _ => []

private lemma c2_masks_complete_ok :
    (c2_allRange 0 (fun a => !(c2_pop6 a ≤ 2) || c2_inList a (c2_masks 6 (c2_pop6 a))) 64 &&
     c2_allRange 0 (fun a => !(c2_pop5 a ≤ 2) || c2_inList a (c2_masks 5 (c2_pop5 a))) 32 &&
     c2_allRange 0 (fun a => !(c2_pop4 a ≤ 2) || c2_inList a (c2_masks 4 (c2_pop4 a))) 16 &&
     c2_allRange 0 (fun a => !(c2_pop3 a ≤ 2) || c2_inList a (c2_masks 3 (c2_pop3 a))) 8 &&
     c2_allRange 0 (fun a => !(c2_pop2 a ≤ 2) || c2_inList a (c2_masks 2 (c2_pop2 a))) 4) = true := by
  decide +kernel

private lemma c2_mem_masks6 {a : ℕ} (ha : a < 64) (hp : c2_pop6 a ≤ 2) :
    a ∈ c2_masks 6 (c2_pop6 a) := by
  have h := c2_masks_complete_ok
  simp only [Bool.and_eq_true] at h
  have ha' := c2_allRange_sound h.1.1.1.1 (Nat.zero_le a) (by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at ha'
  rcases ha' with hgt | hin
  · omega
  · exact c2_inList_sound hin

private lemma c2_mem_masks5 {a : ℕ} (ha : a < 32) (hp : c2_pop5 a ≤ 2) :
    a ∈ c2_masks 5 (c2_pop5 a) := by
  have h := c2_masks_complete_ok
  simp only [Bool.and_eq_true] at h
  have ha' := c2_allRange_sound h.1.1.1.2 (Nat.zero_le a) (by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at ha'
  rcases ha' with hgt | hin
  · omega
  · exact c2_inList_sound hin

private lemma c2_mem_masks4 {a : ℕ} (ha : a < 16) (hp : c2_pop4 a ≤ 2) :
    a ∈ c2_masks 4 (c2_pop4 a) := by
  have h := c2_masks_complete_ok
  simp only [Bool.and_eq_true] at h
  have ha' := c2_allRange_sound h.1.1.2 (Nat.zero_le a) (by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at ha'
  rcases ha' with hgt | hin
  · omega
  · exact c2_inList_sound hin

private lemma c2_mem_masks3 {a : ℕ} (ha : a < 8) (hp : c2_pop3 a ≤ 2) :
    a ∈ c2_masks 3 (c2_pop3 a) := by
  have h := c2_masks_complete_ok
  simp only [Bool.and_eq_true] at h
  have ha' := c2_allRange_sound h.1.2 (Nat.zero_le a) (by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at ha'
  rcases ha' with hgt | hin
  · omega
  · exact c2_inList_sound hin

private lemma c2_mem_masks2 {a : ℕ} (ha : a < 4) (hp : c2_pop2 a ≤ 2) :
    a ∈ c2_masks 2 (c2_pop2 a) := by
  have h := c2_masks_complete_ok
  simp only [Bool.and_eq_true] at h
  have ha' := c2_allRange_sound h.2 (Nat.zero_le a) (by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at ha'
  rcases ha' with hgt | hin
  · omega
  · exact c2_inList_sound hin

private def c2_checkCompAFrom (d1 d2 d3 d4 d5 d6 : ℕ) (P : ℕ → Bool) (a0 : ℕ) : Bool :=
  let p1 := c2_bit a0 0; let p2 := c2_bit a0 1; let p3 := c2_bit a0 2
  let p4 := c2_bit a0 3; let p5 := c2_bit a0 4; let p6 := c2_bit a0 5
  if p1 ≤ d1 && p2 ≤ d2 && p3 ≤ d3 && p4 ≤ d4 && p5 ≤ d5 && p6 ≤ d6 then
    c2_allList (fun a1 =>
      let q2 := p2 + c2_bit a1 0; let q3 := p3 + c2_bit a1 1
      let q4 := p4 + c2_bit a1 2; let q5 := p5 + c2_bit a1 3; let q6 := p6 + c2_bit a1 4
      if q2 ≤ d2 && q3 ≤ d3 && q4 ≤ d4 && q5 ≤ d5 && q6 ≤ d6 then
        c2_allList (fun a2 =>
          let r3 := q3 + c2_bit a2 0; let r4 := q4 + c2_bit a2 1
          let r5 := q5 + c2_bit a2 2; let r6 := q6 + c2_bit a2 3
          if r3 ≤ d3 && r4 ≤ d4 && r5 ≤ d5 && r6 ≤ d6 then
            c2_allList (fun a3 =>
              let s4 := r4 + c2_bit a3 0; let s5 := r5 + c2_bit a3 1; let s6 := r6 + c2_bit a3 2
              if s4 ≤ d4 && s5 ≤ d5 && s6 ≤ d6 then
                c2_allList (fun a4 =>
                  let t5 := s5 + c2_bit a4 0; let t6 := s6 + c2_bit a4 1
                  if t5 ≤ d5 && d5 ≤ t5 + 1 && t6 + (d5 - t5) == d6 then
                    P (a0 + 64 * (a1 + 32 * (a2 + 16 * (a3 + 8 * (a4 + 4 * (d5 - t5))))))
                  else true) (c2_masks 2 (d4 - s4))
              else true) (c2_masks 3 (d3 - r3))
          else true) (c2_masks 4 (d2 - q2))
      else true) (c2_masks 5 (d1 - p1))
  else true

private def c2_checkCompA (d0 d1 d2 d3 d4 d5 d6 : ℕ) (P : ℕ → Bool) : Bool :=
  c2_allList (c2_checkCompAFrom d1 d2 d3 d4 d5 d6 P) (c2_masks 6 d0)

private lemma c2_compA_decomp (m : ℕ) (hm : m < 2097152) :
    let a0 := m % 64
    let a1 := (m / 64) % 32
    let a2 := (m / 2048) % 16
    let a3 := (m / 32768) % 8
    let a4 := (m / 262144) % 4
    let e56 := m / 1048576
    m = a0 + 64 * (a1 + 32 * (a2 + 16 * (a3 + 8 * (a4 + 4 * e56)))) ∧
    c2_compDegA m 0 = c2_pop6 a0 ∧
    c2_compDegA m 1 = c2_bit a0 0 + c2_pop5 a1 ∧
    c2_compDegA m 2 = c2_bit a0 1 + c2_bit a1 0 + c2_pop4 a2 ∧
    c2_compDegA m 3 = c2_bit a0 2 + c2_bit a1 1 + c2_bit a2 0 + c2_pop3 a3 ∧
    c2_compDegA m 4 = c2_bit a0 3 + c2_bit a1 2 + c2_bit a2 1 + c2_bit a3 0 + c2_pop2 a4 ∧
    c2_compDegA m 5 = c2_bit a0 4 + c2_bit a1 3 + c2_bit a2 2 + c2_bit a3 1 + c2_bit a4 0 + e56 ∧
    c2_compDegA m 6 = c2_bit a0 5 + c2_bit a1 4 + c2_bit a2 3 + c2_bit a3 2 + c2_bit a4 1 + e56 := by
  have hb0 : ∀ k < 6, c2_bit (m % 64) k = c2_bit m k := fun k hk => c2_bit_mod m 6 k hk
  have hb1 : ∀ k < 5, c2_bit ((m / 64) % 32) k = c2_bit m (6 + k) := fun k hk => by
    rw [show (32 : ℕ) = 2 ^ 5 from rfl, c2_bit_mod _ 5 k hk,
      show (64 : ℕ) = 2 ^ 6 from rfl, c2_bit_div]
  have hb2 : ∀ k < 4, c2_bit ((m / 2048) % 16) k = c2_bit m (11 + k) := fun k hk => by
    rw [show (16 : ℕ) = 2 ^ 4 from rfl, c2_bit_mod _ 4 k hk,
      show (2048 : ℕ) = 2 ^ 11 from rfl, c2_bit_div]
  have hb3 : ∀ k < 3, c2_bit ((m / 32768) % 8) k = c2_bit m (15 + k) := fun k hk => by
    rw [show (8 : ℕ) = 2 ^ 3 from rfl, c2_bit_mod _ 3 k hk,
      show (32768 : ℕ) = 2 ^ 15 from rfl, c2_bit_div]
  have hb4 : ∀ k < 2, c2_bit ((m / 262144) % 4) k = c2_bit m (18 + k) := fun k hk => by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, c2_bit_mod _ 2 k hk,
      show (262144 : ℕ) = 2 ^ 18 from rfl, c2_bit_div]
  have hb5 : m / 1048576 = c2_bit m 20 := by
    rw [c2_bit_eq]
    have : m / 1048576 < 2 := by omega
    exact (Nat.mod_eq_of_lt this).symm
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [c2_compDegA, c2_pop6, hb0 0 (by omega), hb0 1 (by omega), hb0 2 (by omega),
      hb0 3 (by omega), hb0 4 (by omega), hb0 5 (by omega)]
  · simp only [c2_compDegA, c2_pop5, hb0 0 (by omega), hb1 0 (by omega), hb1 1 (by omega),
      hb1 2 (by omega), hb1 3 (by omega), hb1 4 (by omega), add_assoc]
  · simp only [c2_compDegA, c2_pop4, hb0 1 (by omega), hb1 0 (by omega), hb2 0 (by omega),
      hb2 1 (by omega), hb2 2 (by omega), hb2 3 (by omega), add_assoc]
  · simp only [c2_compDegA, c2_pop3, hb0 2 (by omega), hb1 1 (by omega), hb2 0 (by omega),
      hb3 0 (by omega), hb3 1 (by omega), hb3 2 (by omega), add_assoc]
  · simp only [c2_compDegA, c2_pop2, hb0 3 (by omega), hb1 2 (by omega), hb2 1 (by omega),
      hb3 0 (by omega), hb4 0 (by omega), hb4 1 (by omega), add_assoc]
  · simp only [c2_compDegA, hb0 4 (by omega), hb1 3 (by omega), hb2 2 (by omega),
      hb3 1 (by omega), hb4 0 (by omega), hb5, add_assoc]
  · simp only [c2_compDegA, hb0 5 (by omega), hb1 4 (by omega), hb2 3 (by omega),
      hb3 2 (by omega), hb4 1 (by omega), hb5, add_assoc]

private lemma c2_checkCompA_sound {d0 d1 d2 d3 d4 d5 d6 : ℕ} {P : ℕ → Bool}
    (hd0le : d0 ≤ 2) (hd1le : d1 ≤ 2) (hd2le : d2 ≤ 2) (hd3le : d3 ≤ 2) (hd4le : d4 ≤ 2)
    (h : c2_checkCompA d0 d1 d2 d3 d4 d5 d6 P = true)
    {m : ℕ} (hm : m < 2097152)
    (hd0 : c2_compDegA m 0 = d0) (hd1 : c2_compDegA m 1 = d1) (hd2 : c2_compDegA m 2 = d2)
    (hd3 : c2_compDegA m 3 = d3) (hd4 : c2_compDegA m 4 = d4) (hd5 : c2_compDegA m 5 = d5)
    (hd6 : c2_compDegA m 6 = d6) :
    P m = true := by
  have ⟨hmEq, hg0, hg1, hg2, hg3, hg4, hg5, hg6⟩ := c2_compA_decomp m hm
  set a0 := m % 64
  set a1 := (m / 64) % 32
  set a2 := (m / 2048) % 16
  set a3 := (m / 32768) % 8
  set a4 := (m / 262144) % 4
  set e56 := m / 1048576
  have ha0lt : a0 < 64 := Nat.mod_lt _ (by omega)
  have ha1lt : a1 < 32 := Nat.mod_lt _ (by omega)
  have ha2lt : a2 < 16 := Nat.mod_lt _ (by omega)
  have ha3lt : a3 < 8 := Nat.mod_lt _ (by omega)
  have ha4lt : a4 < 4 := Nat.mod_lt _ (by omega)
  have he56le : e56 ≤ 1 := by omega
  have hp0 : c2_pop6 a0 = d0 := hg0.symm.trans hd0
  have hmem0 : a0 ∈ c2_masks 6 d0 := hp0 ▸ c2_mem_masks6 ha0lt (by omega)
  have h0 := c2_allList_sound h hmem0
  unfold c2_checkCompAFrom at h0
  have hc0 : (decide (c2_bit a0 0 ≤ d1) && decide (c2_bit a0 1 ≤ d2) &&
      decide (c2_bit a0 2 ≤ d3) && decide (c2_bit a0 3 ≤ d4) &&
      decide (c2_bit a0 4 ≤ d5) && decide (c2_bit a0 5 ≤ d6)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hc0, ↓reduceIte] at h0
  have hp1 : c2_pop5 a1 = d1 - c2_bit a0 0 := by omega
  have hmem1 : a1 ∈ c2_masks 5 (d1 - c2_bit a0 0) := hp1 ▸ c2_mem_masks5 ha1lt (by omega)
  have h1 := c2_allList_sound h0 hmem1
  have hc1 : (decide (c2_bit a0 1 + c2_bit a1 0 ≤ d2) &&
      decide (c2_bit a0 2 + c2_bit a1 1 ≤ d3) &&
      decide (c2_bit a0 3 + c2_bit a1 2 ≤ d4) &&
      decide (c2_bit a0 4 + c2_bit a1 3 ≤ d5) &&
      decide (c2_bit a0 5 + c2_bit a1 4 ≤ d6)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hc1, ↓reduceIte] at h1
  have hp2 : c2_pop4 a2 = d2 - (c2_bit a0 1 + c2_bit a1 0) := by omega
  have hmem2 : a2 ∈ c2_masks 4 (d2 - (c2_bit a0 1 + c2_bit a1 0)) :=
    hp2 ▸ c2_mem_masks4 ha2lt (by omega)
  have h2 := c2_allList_sound h1 hmem2
  have hc2 : (decide (c2_bit a0 2 + c2_bit a1 1 + c2_bit a2 0 ≤ d3) &&
      decide (c2_bit a0 3 + c2_bit a1 2 + c2_bit a2 1 ≤ d4) &&
      decide (c2_bit a0 4 + c2_bit a1 3 + c2_bit a2 2 ≤ d5) &&
      decide (c2_bit a0 5 + c2_bit a1 4 + c2_bit a2 3 ≤ d6)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hc2, ↓reduceIte] at h2
  have hp3 : c2_pop3 a3 = d3 - (c2_bit a0 2 + c2_bit a1 1 + c2_bit a2 0) := by omega
  have hmem3 : a3 ∈ c2_masks 3 (d3 - (c2_bit a0 2 + c2_bit a1 1 + c2_bit a2 0)) :=
    hp3 ▸ c2_mem_masks3 ha3lt (by omega)
  have h3 := c2_allList_sound h2 hmem3
  have hc3 : (decide (c2_bit a0 3 + c2_bit a1 2 + c2_bit a2 1 + c2_bit a3 0 ≤ d4) &&
      decide (c2_bit a0 4 + c2_bit a1 3 + c2_bit a2 2 + c2_bit a3 1 ≤ d5) &&
      decide (c2_bit a0 5 + c2_bit a1 4 + c2_bit a2 3 + c2_bit a3 2 ≤ d6)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hc3, ↓reduceIte] at h3
  have hp4 : c2_pop2 a4 = d4 - (c2_bit a0 3 + c2_bit a1 2 + c2_bit a2 1 + c2_bit a3 0) := by omega
  have hmem4 : a4 ∈ c2_masks 2 (d4 - (c2_bit a0 3 + c2_bit a1 2 + c2_bit a2 1 + c2_bit a3 0)) :=
    hp4 ▸ c2_mem_masks2 ha4lt (by omega)
  have h4 := c2_allList_sound h3 hmem4
  have hc4 : (decide (c2_bit a0 4 + c2_bit a1 3 + c2_bit a2 2 + c2_bit a3 1 + c2_bit a4 0 ≤ d5) &&
      decide (d5 ≤ c2_bit a0 4 + c2_bit a1 3 + c2_bit a2 2 + c2_bit a3 1 + c2_bit a4 0 + 1) &&
      (c2_bit a0 5 + c2_bit a1 4 + c2_bit a2 3 + c2_bit a3 2 + c2_bit a4 1 +
        (d5 - (c2_bit a0 4 + c2_bit a1 3 + c2_bit a2 2 + c2_bit a3 1 + c2_bit a4 0)) == d6)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
  simp only [hc4, ↓reduceIte] at h4
  have hdiff : d5 - (c2_bit a0 4 + c2_bit a1 3 + c2_bit a2 2 + c2_bit a3 1 + c2_bit a4 0) = e56 := by
    omega
  rw [hdiff, ← hmEq] at h4
  exact h4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma c2_check107_case0a :
    c2_allList (c2_checkCompAFrom 2 2 2 2 2 2 (c2_verify107 0 3 3 3 3 3 3 3)) c2_masks6_2a = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma c2_check107_case0b :
    c2_allList (c2_checkCompAFrom 2 2 2 2 2 2 (c2_verify107 0 3 3 3 3 3 3 3)) c2_masks6_2b = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma c2_check107_case1 :
    c2_checkCompA 0 2 2 2 2 2 2 (c2_verify107 1 0 3 3 3 3 3 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma c2_check107_case2 :
    c2_checkCompA 1 1 2 2 2 2 2 (c2_verify107 1 1 2 3 3 3 3 3) = true := by
  decide +kernel

private lemma c2_check107_case0 :
    c2_checkCompA 2 2 2 2 2 2 2 (c2_verify107 0 3 3 3 3 3 3 3) = true := by
  change c2_allList (c2_checkCompAFrom 2 2 2 2 2 2 (c2_verify107 0 3 3 3 3 3 3 3))
    (c2_masks6_2a ++ c2_masks6_2b) = true
  rw [c2_allList_append, c2_check107_case0a, c2_check107_case0b]
  rfl

private lemma c2_rows_cases {mB r0 r1 r2 r3 r4 r5 r6 : ℕ}
    (hmB : mB < 2) (hr6 : r6 < 4)
    (h01 : r0 ≤ r1) (h12 : r1 ≤ r2) (h23 : r2 ≤ r3)
    (h34 : r3 ≤ r4) (h45 : r4 ≤ r5) (h56 : r5 ≤ r6)
    (hc0 : c2_bit r0 0 + c2_bit r1 0 + c2_bit r2 0 + c2_bit r3 0 +
      c2_bit r4 0 + c2_bit r5 0 + c2_bit r6 0 + mB = 7)
    (hc1 : c2_bit r0 1 + c2_bit r1 1 + c2_bit r2 1 + c2_bit r3 1 +
      c2_bit r4 1 + c2_bit r5 1 + c2_bit r6 1 + mB = 7) :
    (mB = 0 ∧ r0 = 3 ∧ r1 = 3 ∧ r2 = 3 ∧ r3 = 3 ∧ r4 = 3 ∧ r5 = 3 ∧ r6 = 3) ∨
    (mB = 1 ∧ r0 = 0 ∧ r1 = 3 ∧ r2 = 3 ∧ r3 = 3 ∧ r4 = 3 ∧ r5 = 3 ∧ r6 = 3) ∨
    (mB = 1 ∧ r0 = 1 ∧ r1 = 2 ∧ r2 = 3 ∧ r3 = 3 ∧ r4 = 3 ∧ r5 = 3 ∧ r6 = 3) := by
  have hdec : ∀ r < 4, r = c2_bit r 0 + 2 * c2_bit r 1 := fun r hr => by
    simp only [c2_bit_eq]; omega
  have hsum : r0 + r1 + r2 + r3 + r4 + r5 + r6 + 3 * mB = 21 := by
    have e0 := hdec r0 (by omega); have e1 := hdec r1 (by omega)
    have e2 := hdec r2 (by omega); have e3 := hdec r3 (by omega)
    have e4 := hdec r4 (by omega); have e5 := hdec r5 (by omega)
    have e6 := hdec r6 hr6
    linarith only [e0, e1, e2, e3, e4, e5, e6, hc0, hc1]
  by_cases hm : mB = 0
  · left
    exact ⟨hm, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · right
    have hm1 : mB = 1 := by omega
    have hr2eq : r2 = 3 := by
      by_contra hne
      have hr0 : r0 = 2 := by omega
      have hr1 : r1 = 2 := by omega
      have hr2 : r2 = 2 := by omega
      have b0 : c2_bit r0 0 = 0 := by rw [hr0]; rfl
      have b1 : c2_bit r1 0 = 0 := by rw [hr1]; rfl
      have b2 : c2_bit r2 0 = 0 := by rw [hr2]; rfl
      have b3 := c2_bit_le_one r3 0
      have b4 := c2_bit_le_one r4 0
      have b5 := c2_bit_le_one r5 0
      have b6 := c2_bit_le_one r6 0
      linarith only [hc0, hm1, b0, b1, b2, b3, b4, b5, b6]
    have hr01 : (r0 = 0 ∧ r1 = 3) ∨ (r0 = 1 ∧ r1 = 2) := by omega
    rcases hr01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left; exact ⟨hm1, h0, h1, hr2eq, by omega, by omega, by omega, by omega⟩
    · right; exact ⟨hm1, h0, h1, hr2eq, by omega, by omega, by omega, by omega⟩

private lemma c2_check107_sound {mB r0 r1 r2 r3 r4 r5 r6 compA : ℕ}
    (hmB : mB < 2) (hr6 : r6 < 4) (hcompA : compA < 2097152)
    (h01 : r0 ≤ r1) (h12 : r1 ≤ r2) (h23 : r2 ≤ r3)
    (h34 : r3 ≤ r4) (h45 : r4 ≤ r5) (h56 : r5 ≤ r6)
    (hc0 : c2_bit r0 0 + c2_bit r1 0 + c2_bit r2 0 + c2_bit r3 0 +
      c2_bit r4 0 + c2_bit r5 0 + c2_bit r6 0 + mB = 7)
    (hc1 : c2_bit r0 1 + c2_bit r1 1 + c2_bit r2 1 + c2_bit r3 1 +
      c2_bit r4 1 + c2_bit r5 1 + c2_bit r6 1 + mB = 7)
    (hd0 : c2_compDegA compA 0 = c2_pop2 r0)
    (hd1 : c2_compDegA compA 1 = c2_pop2 r1)
    (hd2 : c2_compDegA compA 2 = c2_pop2 r2)
    (hd3 : c2_compDegA compA 3 = c2_pop2 r3)
    (hd4 : c2_compDegA compA 4 = c2_pop2 r4)
    (hd5 : c2_compDegA compA 5 = c2_pop2 r5)
    (hd6 : c2_compDegA compA 6 = c2_pop2 r6) :
    c2_verify107 mB r0 r1 r2 r3 r4 r5 r6 compA = true := by
  rcases c2_rows_cases hmB hr6 h01 h12 h23 h34 h45 h56 hc0 hc1 with
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact c2_checkCompA_sound (by omega) (by omega) (by omega) (by omega) (by omega)
      c2_check107_case0 hcompA hd0 hd1 hd2 hd3 hd4 hd5 hd6
  · exact c2_checkCompA_sound (by omega) (by omega) (by omega) (by omega) (by omega)
      c2_check107_case1 hcompA hd0 hd1 hd2 hd3 hd4 hd5 hd6
  · exact c2_checkCompA_sound (by omega) (by omega) (by omega) (by omega) (by omega)
      c2_check107_case2 hcompA hd0 hd1 hd2 hd3 hd4 hd5 hd6

private def c2_pullback {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) : SimpleGraph W :=
  G.comap e.symm

private lemma c2_ite_adj_comm {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj] (u v : α) :
    (if G.Adj u v then (1 : ℕ) else 0) = if G.Adj v u then 1 else 0 :=
  if_congr (G.adj_comm u v) rfl rfl

private lemma c2_ite_adj_self {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj] (u : α) :
    (if G.Adj u u then (1 : ℕ) else 0) = 0 :=
  if_neg (G.loopless.irrefl u)

private lemma c2_ite_adj_add_not {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj] (u v : α) :
    (if G.Adj u v then (1 : ℕ) else 0) + (if !decide (G.Adj u v) then 1 else 0) = 1 := by
  by_cases h : G.Adj u v <;> simp [h]

private lemma c2_pullback_adj_iff {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) (u v : V) :
    G.Adj u v ↔ (c2_pullback e G).Adj (e u) (e v) := by
  change G.Adj u v ↔ G.Adj (e.symm (e u)) (e.symm (e v))
  rw [e.symm_apply_apply, e.symm_apply_apply]

private lemma c2_pullback_degree {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel (c2_pullback e G).Adj] (w : W) :
    (c2_pullback e G).degree w = G.degree (e.symm w) := by
  simp only [SimpleGraph.degree]
  refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
  · intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx ⊢
    exact hx
  · intro x _ y _ hxy
    exact e.symm.injective hxy
  · intro y hy
    refine ⟨e y, ?_, e.symm_apply_apply y⟩
    rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    change G.Adj (e.symm w) (e.symm (e y))
    rwa [e.symm_apply_apply]

private lemma c2_norm_7reg {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10) (hreg : ∀ v, G.degree v = 7) :
    ∃ (G' : SimpleGraph (Fin 10)) (_ : DecidableRel G'.Adj),
      (∀ v, G'.degree v = 7) ∧
      (∀ v : Fin 10, G'.Adj ⟨0, by omega⟩ v ↔ (1 ≤ v.val ∧ v.val ≤ 7)) ∧
      (HasLinearForestDecomposition G' 4 → HasLinearForestDecomposition G 4) := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hne
  let A : Finset V := G.neighborFinset v₀
  let B : Finset V := (insert v₀ A)ᶜ
  have hv₀A : v₀ ∉ A := G.notMem_neighborFinset_self v₀
  have hA : A.card = 7 := hreg v₀
  have hB : B.card = 2 := by
    have h1 : (insert v₀ A).card = 8 := by rw [Finset.card_insert_of_notMem hv₀A, hA]
    have h2 : B.card = Fintype.card V - (insert v₀ A).card := Finset.card_compl (insert v₀ A)
    omega
  let eA : A ≃ Fin 7 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA])
  let eB : B ≃ Fin 2 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB])
  let toFun : V → Fin 10 := fun v =>
    if hv0 : v = v₀ then ⟨0, by omega⟩
    else if hvA : v ∈ A then ⟨1 + (eA ⟨v, hvA⟩).val, by omega⟩
    else ⟨8 + (eB ⟨v, by simp [B, hv0, hvA]⟩).val, by omega⟩
  let invFun : Fin 10 → V := fun k =>
    if hk0 : k.val = 0 then v₀
    else if hkA : k.val ≤ 7 then (eA.symm ⟨k.val - 1, by omega⟩).val
    else (eB.symm ⟨k.val - 8, by omega⟩).val
  have hleft : Function.LeftInverse invFun toFun := by
    intro v
    by_cases hv0 : v = v₀
    · simp only [toFun, invFun, dif_pos hv0, dif_pos rfl]
      exact hv0.symm
    · by_cases hvA : v ∈ A
      · simp only [toFun, dif_neg hv0, dif_pos hvA, invFun]
        have h1 : ¬ (1 + (eA ⟨v, hvA⟩).val = 0) := by omega
        have h2 : 1 + (eA ⟨v, hvA⟩).val ≤ 7 := by omega
        simp only [dif_neg h1, dif_pos h2, Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
      · simp only [toFun, dif_neg hv0, dif_neg hvA, invFun]
        have h1 : ¬ (8 + (eB ⟨v, by simp [B, hv0, hvA]⟩).val = 0) := by omega
        have h2 : ¬ (8 + (eB ⟨v, by simp [B, hv0, hvA]⟩).val ≤ 7) := by omega
        simp only [dif_neg h1, dif_neg h2, Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
  have hright : Function.RightInverse invFun toFun := by
    intro k
    by_cases hk0 : k.val = 0
    · apply Fin.ext
      simp only [invFun, dif_pos hk0, toFun, dif_pos rfl]
      exact hk0.symm
    · by_cases hkA : k.val ≤ 7
      · have hinv : invFun k = (eA.symm ⟨k.val - 1, by omega⟩).val := by
          simp only [invFun, dif_neg hk0, dif_pos hkA]
        rw [hinv]
        set x := eA.symm ⟨k.val - 1, by omega⟩
        have hxA : x.val ∈ A := x.2
        have hx0 : x.val ≠ v₀ := fun h => hv₀A (h ▸ hxA)
        have hxe : eA x = ⟨k.val - 1, by omega⟩ := eA.apply_symm_apply _
        apply Fin.ext
        simp only [toFun, dif_neg hx0, dif_pos hxA, Subtype.coe_eta, hxe]
        omega
      · have hinv : invFun k = (eB.symm ⟨k.val - 8, by omega⟩).val := by
          simp only [invFun, dif_neg hk0, dif_neg hkA]
        rw [hinv]
        set x := eB.symm ⟨k.val - 8, by omega⟩
        have hxB : x.val ∈ B := x.2
        have hx0 : x.val ≠ v₀ := by simp [B] at hxB; exact hxB.1
        have hxA : x.val ∉ A := by simp [B] at hxB; exact hxB.2
        have hxe : eB x = ⟨k.val - 8, by omega⟩ := eB.apply_symm_apply _
        apply Fin.ext
        simp only [toFun, dif_neg hx0, dif_neg hxA, Subtype.coe_eta, hxe]
        omega
  let e : V ≃ Fin 10 := ⟨toFun, invFun, hleft, hright⟩
  let G' : SimpleGraph (Fin 10) := c2_pullback e G
  refine ⟨G', inferInstance, ?_, ?_, ?_⟩
  · intro v
    rw [c2_pullback_degree e G v]
    exact hreg (e.symm v)
  · intro v
    change G.Adj (invFun ⟨0, by omega⟩) (invFun v) ↔ 1 ≤ v.val ∧ v.val ≤ 7
    have h0 : invFun ⟨0, by omega⟩ = v₀ := by simp [invFun]
    rw [h0]
    by_cases hv0 : v.val = 0
    · simp only [invFun, dif_pos hv0, G.loopless.irrefl v₀, false_iff]
      omega
    · by_cases hvA : v.val ≤ 7
      · simp only [invFun, dif_neg hv0, dif_pos hvA]
        have hm : (eA.symm ⟨v.val - 1, by omega⟩).val ∈ A := (eA.symm ⟨v.val - 1, by omega⟩).2
        simp only [A, SimpleGraph.mem_neighborFinset] at hm
        exact ⟨fun _ => ⟨by omega, hvA⟩, fun _ => hm⟩
      · simp only [invFun, dif_neg hv0, dif_neg hvA]
        have hm : (eB.symm ⟨v.val - 8, by omega⟩).val ∈ B := (eB.symm ⟨v.val - 8, by omega⟩).2
        simp only [B, Finset.mem_compl, Finset.mem_insert, not_or, A,
          SimpleGraph.mem_neighborFinset] at hm
        exact ⟨fun h => absurd h hm.2, fun h => absurd h.2 hvA⟩
  · intro hdec
    exact decomp_of_equiv e (c2_pullback_adj_iff e G) hdec

private def c2_liftA7 (π : Equiv.Perm (Fin 7)) : Equiv.Perm (Fin 10) where
  toFun k :=
    if hk : 1 ≤ k.val ∧ k.val ≤ 7 then ⟨1 + (π.symm ⟨k.val - 1, by omega⟩).val, by omega⟩
    else k
  invFun k :=
    if hk : 1 ≤ k.val ∧ k.val ≤ 7 then ⟨1 + (π ⟨k.val - 1, by omega⟩).val, by omega⟩
    else k
  left_inv k := by
    by_cases hk : 1 ≤ k.val ∧ k.val ≤ 7
    · apply Fin.ext
      have h1 : 1 ≤ 1 + (π.symm ⟨k.val - 1, by omega⟩).val ∧
          1 + (π.symm ⟨k.val - 1, by omega⟩).val ≤ 7 := by omega
      simp only [dif_pos hk, dif_pos h1, Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
      omega
    · simp only [dif_neg hk]
  right_inv k := by
    by_cases hk : 1 ≤ k.val ∧ k.val ≤ 7
    · apply Fin.ext
      have h1 : 1 ≤ 1 + (π ⟨k.val - 1, by omega⟩).val ∧
          1 + (π ⟨k.val - 1, by omega⟩).val ≤ 7 := by omega
      simp only [dif_pos hk, dif_pos h1, Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
      omega
    · simp only [dif_neg hk]

private lemma c2_degree_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    G.degree v = ∑ w : Fin n, if G.Adj v w then 1 else 0 := by
  rw [Finset.sum_boole, Nat.cast_id, SimpleGraph.degree]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

private lemma c2_sum_fin10 (f : Fin 10 → ℕ) :
    ∑ w : Fin 10, f w =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
      f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ + f ⟨7, by omega⟩ +
      f ⟨8, by omega⟩ + f ⟨9, by omega⟩ := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [← add_assoc]
  rfl

private def c2_compA (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj] : ℕ :=
  c2_packBits [
    !decide (G.Adj ⟨1, by omega⟩ ⟨2, by omega⟩),
    !decide (G.Adj ⟨1, by omega⟩ ⟨3, by omega⟩),
    !decide (G.Adj ⟨1, by omega⟩ ⟨4, by omega⟩),
    !decide (G.Adj ⟨1, by omega⟩ ⟨5, by omega⟩),
    !decide (G.Adj ⟨1, by omega⟩ ⟨6, by omega⟩),
    !decide (G.Adj ⟨1, by omega⟩ ⟨7, by omega⟩),
    !decide (G.Adj ⟨2, by omega⟩ ⟨3, by omega⟩),
    !decide (G.Adj ⟨2, by omega⟩ ⟨4, by omega⟩),
    !decide (G.Adj ⟨2, by omega⟩ ⟨5, by omega⟩),
    !decide (G.Adj ⟨2, by omega⟩ ⟨6, by omega⟩),
    !decide (G.Adj ⟨2, by omega⟩ ⟨7, by omega⟩),
    !decide (G.Adj ⟨3, by omega⟩ ⟨4, by omega⟩),
    !decide (G.Adj ⟨3, by omega⟩ ⟨5, by omega⟩),
    !decide (G.Adj ⟨3, by omega⟩ ⟨6, by omega⟩),
    !decide (G.Adj ⟨3, by omega⟩ ⟨7, by omega⟩),
    !decide (G.Adj ⟨4, by omega⟩ ⟨5, by omega⟩),
    !decide (G.Adj ⟨4, by omega⟩ ⟨6, by omega⟩),
    !decide (G.Adj ⟨4, by omega⟩ ⟨7, by omega⟩),
    !decide (G.Adj ⟨5, by omega⟩ ⟨6, by omega⟩),
    !decide (G.Adj ⟨5, by omega⟩ ⟨7, by omega⟩),
    !decide (G.Adj ⟨6, by omega⟩ ⟨7, by omega⟩)
  ]

private lemma c2_compA_lt (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj] :
    c2_compA G < 2097152 := by
  unfold c2_compA
  exact c2_packBits_lt_of_len _ 21 rfl

private def c2_row107 (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj] (i : Fin 7) : ℕ :=
  c2_packBits [
    decide (G.Adj ⟨1 + i.val, by omega⟩ ⟨8, by omega⟩),
    decide (G.Adj ⟨1 + i.val, by omega⟩ ⟨9, by omega⟩)
  ]

private lemma c2_row107_lt (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj] (i : Fin 7) :
    c2_row107 G i < 4 := by
  unfold c2_row107
  exact c2_packBits_lt_of_len _ 2 rfl

private def c2_maskB107 (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj] : ℕ :=
  if G.Adj ⟨8, by omega⟩ ⟨9, by omega⟩ then 1 else 0

private lemma c2_getRow7_apply (f : Fin 7 → ℕ) {i : ℕ} (hi : i < 7) :
    c2_getRow7 (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) (f ⟨3, by omega⟩)
      (f ⟨4, by omega⟩) (f ⟨5, by omega⟩) (f ⟨6, by omega⟩) i = f ⟨i, hi⟩ := by
  interval_cases i <;> rfl

private lemma c2_bit_compA (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    {u v : ℕ} (hu1 : 1 ≤ u) (huv : u < v) (hv7 : v ≤ 7) :
    (c2_bit (c2_compA G) (c2_pairIdx7 (u - 1) (v - 1)) == 0) =
      decide (G.Adj ⟨u, by omega⟩ ⟨v, by omega⟩) := by
  have hu6 : u ≤ 6 := by omega
  interval_cases u <;> interval_cases v
  all_goals first
    | omega
    | (rw [c2_compA, c2_bit_packBits]; exact c2_ite_not_beq_zero _)

private lemma c2_bit_row107_val (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    (i : Fin 7) {j : ℕ} (hj : j < 2) :
    c2_bit (c2_row107 G i) j = if G.Adj ⟨1 + i.val, by omega⟩ ⟨8 + j, by omega⟩ then 1 else 0 := by
  interval_cases j
  · simp only [c2_row107, c2_bit_packBits_zero, decide_eq_true_eq]
  · simp only [c2_row107, c2_bit_packBits_succ, c2_bit_packBits_zero, decide_eq_true_eq]

private lemma c2_pop2_row107 (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj] (i : Fin 7) :
    c2_pop2 (c2_row107 G i) =
      (if G.Adj ⟨1 + i.val, by omega⟩ ⟨8, by omega⟩ then 1 else 0) +
      (if G.Adj ⟨1 + i.val, by omega⟩ ⟨9, by omega⟩ then 1 else 0) := by
  unfold c2_pop2
  rw [c2_bit_row107_val G i (by omega), c2_bit_row107_val G i (by omega)]

private lemma c2_col_row107 (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj] {j : ℕ} (hj : j < 2) :
    c2_bit (c2_row107 G ⟨0, by omega⟩) j + c2_bit (c2_row107 G ⟨1, by omega⟩) j +
    c2_bit (c2_row107 G ⟨2, by omega⟩) j + c2_bit (c2_row107 G ⟨3, by omega⟩) j +
    c2_bit (c2_row107 G ⟨4, by omega⟩) j + c2_bit (c2_row107 G ⟨5, by omega⟩) j +
    c2_bit (c2_row107 G ⟨6, by omega⟩) j =
      (if G.Adj ⟨8 + j, by omega⟩ ⟨1, by omega⟩ then 1 else 0) +
      (if G.Adj ⟨8 + j, by omega⟩ ⟨2, by omega⟩ then 1 else 0) +
      (if G.Adj ⟨8 + j, by omega⟩ ⟨3, by omega⟩ then 1 else 0) +
      (if G.Adj ⟨8 + j, by omega⟩ ⟨4, by omega⟩ then 1 else 0) +
      (if G.Adj ⟨8 + j, by omega⟩ ⟨5, by omega⟩ then 1 else 0) +
      (if G.Adj ⟨8 + j, by omega⟩ ⟨6, by omega⟩ then 1 else 0) +
      (if G.Adj ⟨8 + j, by omega⟩ ⟨7, by omega⟩ then 1 else 0) := by
  rw [c2_bit_row107_val G ⟨0, by omega⟩ hj, c2_bit_row107_val G ⟨1, by omega⟩ hj,
    c2_bit_row107_val G ⟨2, by omega⟩ hj, c2_bit_row107_val G ⟨3, by omega⟩ hj,
    c2_bit_row107_val G ⟨4, by omega⟩ hj, c2_bit_row107_val G ⟨5, by omega⟩ hj,
    c2_bit_row107_val G ⟨6, by omega⟩ hj,
    c2_ite_adj_comm G ⟨8 + j, by omega⟩ ⟨1, by omega⟩,
    c2_ite_adj_comm G ⟨8 + j, by omega⟩ ⟨2, by omega⟩,
    c2_ite_adj_comm G ⟨8 + j, by omega⟩ ⟨3, by omega⟩,
    c2_ite_adj_comm G ⟨8 + j, by omega⟩ ⟨4, by omega⟩,
    c2_ite_adj_comm G ⟨8 + j, by omega⟩ ⟨5, by omega⟩,
    c2_ite_adj_comm G ⟨8 + j, by omega⟩ ⟨6, by omega⟩,
    c2_ite_adj_comm G ⟨8 + j, by omega⟩ ⟨7, by omega⟩]
  rfl

private lemma c2_degA_add_compDegA (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj] (i : Fin 7) :
    (if G.Adj ⟨1 + i.val, by omega⟩ ⟨1, by omega⟩ then 1 else 0) +
    (if G.Adj ⟨1 + i.val, by omega⟩ ⟨2, by omega⟩ then 1 else 0) +
    (if G.Adj ⟨1 + i.val, by omega⟩ ⟨3, by omega⟩ then 1 else 0) +
    (if G.Adj ⟨1 + i.val, by omega⟩ ⟨4, by omega⟩ then 1 else 0) +
    (if G.Adj ⟨1 + i.val, by omega⟩ ⟨5, by omega⟩ then 1 else 0) +
    (if G.Adj ⟨1 + i.val, by omega⟩ ⟨6, by omega⟩ then 1 else 0) +
    (if G.Adj ⟨1 + i.val, by omega⟩ ⟨7, by omega⟩ then 1 else 0) +
    c2_compDegA (c2_compA G) i.val = 6 := by
  rcases i with ⟨i, hi⟩
  interval_cases i
  · simp only [c2_compDegA, c2_compA, c2_bit_packBits_succ, c2_bit_packBits_zero, Nat.reduceAdd]
    rw [c2_ite_adj_self G ⟨1, by omega⟩, zero_add]
    have h2 := c2_ite_adj_add_not G ⟨1, by omega⟩ ⟨2, by omega⟩
    have h3 := c2_ite_adj_add_not G ⟨1, by omega⟩ ⟨3, by omega⟩
    have h4 := c2_ite_adj_add_not G ⟨1, by omega⟩ ⟨4, by omega⟩
    have h5 := c2_ite_adj_add_not G ⟨1, by omega⟩ ⟨5, by omega⟩
    have h6 := c2_ite_adj_add_not G ⟨1, by omega⟩ ⟨6, by omega⟩
    have h7 := c2_ite_adj_add_not G ⟨1, by omega⟩ ⟨7, by omega⟩
    omega
  · simp only [c2_compDegA, c2_compA, c2_bit_packBits_succ, c2_bit_packBits_zero, Nat.reduceAdd]
    rw [c2_ite_adj_self G ⟨2, by omega⟩, c2_ite_adj_comm G ⟨2, by omega⟩ ⟨1, by omega⟩]
    have h1 := c2_ite_adj_add_not G ⟨1, by omega⟩ ⟨2, by omega⟩
    have h3 := c2_ite_adj_add_not G ⟨2, by omega⟩ ⟨3, by omega⟩
    have h4 := c2_ite_adj_add_not G ⟨2, by omega⟩ ⟨4, by omega⟩
    have h5 := c2_ite_adj_add_not G ⟨2, by omega⟩ ⟨5, by omega⟩
    have h6 := c2_ite_adj_add_not G ⟨2, by omega⟩ ⟨6, by omega⟩
    have h7 := c2_ite_adj_add_not G ⟨2, by omega⟩ ⟨7, by omega⟩
    omega
  · simp only [c2_compDegA, c2_compA, c2_bit_packBits_succ, c2_bit_packBits_zero, Nat.reduceAdd]
    rw [c2_ite_adj_self G ⟨3, by omega⟩, c2_ite_adj_comm G ⟨3, by omega⟩ ⟨1, by omega⟩,
      c2_ite_adj_comm G ⟨3, by omega⟩ ⟨2, by omega⟩]
    have h1 := c2_ite_adj_add_not G ⟨1, by omega⟩ ⟨3, by omega⟩
    have h2 := c2_ite_adj_add_not G ⟨2, by omega⟩ ⟨3, by omega⟩
    have h4 := c2_ite_adj_add_not G ⟨3, by omega⟩ ⟨4, by omega⟩
    have h5 := c2_ite_adj_add_not G ⟨3, by omega⟩ ⟨5, by omega⟩
    have h6 := c2_ite_adj_add_not G ⟨3, by omega⟩ ⟨6, by omega⟩
    have h7 := c2_ite_adj_add_not G ⟨3, by omega⟩ ⟨7, by omega⟩
    omega
  · simp only [c2_compDegA, c2_compA, c2_bit_packBits_succ, c2_bit_packBits_zero, Nat.reduceAdd]
    rw [c2_ite_adj_self G ⟨4, by omega⟩, c2_ite_adj_comm G ⟨4, by omega⟩ ⟨1, by omega⟩,
      c2_ite_adj_comm G ⟨4, by omega⟩ ⟨2, by omega⟩,
      c2_ite_adj_comm G ⟨4, by omega⟩ ⟨3, by omega⟩]
    have h1 := c2_ite_adj_add_not G ⟨1, by omega⟩ ⟨4, by omega⟩
    have h2 := c2_ite_adj_add_not G ⟨2, by omega⟩ ⟨4, by omega⟩
    have h3 := c2_ite_adj_add_not G ⟨3, by omega⟩ ⟨4, by omega⟩
    have h5 := c2_ite_adj_add_not G ⟨4, by omega⟩ ⟨5, by omega⟩
    have h6 := c2_ite_adj_add_not G ⟨4, by omega⟩ ⟨6, by omega⟩
    have h7 := c2_ite_adj_add_not G ⟨4, by omega⟩ ⟨7, by omega⟩
    omega
  · simp only [c2_compDegA, c2_compA, c2_bit_packBits_succ, c2_bit_packBits_zero, Nat.reduceAdd]
    rw [c2_ite_adj_self G ⟨5, by omega⟩, c2_ite_adj_comm G ⟨5, by omega⟩ ⟨1, by omega⟩,
      c2_ite_adj_comm G ⟨5, by omega⟩ ⟨2, by omega⟩,
      c2_ite_adj_comm G ⟨5, by omega⟩ ⟨3, by omega⟩,
      c2_ite_adj_comm G ⟨5, by omega⟩ ⟨4, by omega⟩]
    have h1 := c2_ite_adj_add_not G ⟨1, by omega⟩ ⟨5, by omega⟩
    have h2 := c2_ite_adj_add_not G ⟨2, by omega⟩ ⟨5, by omega⟩
    have h3 := c2_ite_adj_add_not G ⟨3, by omega⟩ ⟨5, by omega⟩
    have h4 := c2_ite_adj_add_not G ⟨4, by omega⟩ ⟨5, by omega⟩
    have h6 := c2_ite_adj_add_not G ⟨5, by omega⟩ ⟨6, by omega⟩
    have h7 := c2_ite_adj_add_not G ⟨5, by omega⟩ ⟨7, by omega⟩
    omega
  · simp only [c2_compDegA, c2_compA, c2_bit_packBits_succ, c2_bit_packBits_zero, Nat.reduceAdd]
    rw [c2_ite_adj_self G ⟨6, by omega⟩, c2_ite_adj_comm G ⟨6, by omega⟩ ⟨1, by omega⟩,
      c2_ite_adj_comm G ⟨6, by omega⟩ ⟨2, by omega⟩,
      c2_ite_adj_comm G ⟨6, by omega⟩ ⟨3, by omega⟩,
      c2_ite_adj_comm G ⟨6, by omega⟩ ⟨4, by omega⟩,
      c2_ite_adj_comm G ⟨6, by omega⟩ ⟨5, by omega⟩]
    have h1 := c2_ite_adj_add_not G ⟨1, by omega⟩ ⟨6, by omega⟩
    have h2 := c2_ite_adj_add_not G ⟨2, by omega⟩ ⟨6, by omega⟩
    have h3 := c2_ite_adj_add_not G ⟨3, by omega⟩ ⟨6, by omega⟩
    have h4 := c2_ite_adj_add_not G ⟨4, by omega⟩ ⟨6, by omega⟩
    have h5 := c2_ite_adj_add_not G ⟨5, by omega⟩ ⟨6, by omega⟩
    have h7 := c2_ite_adj_add_not G ⟨6, by omega⟩ ⟨7, by omega⟩
    omega
  · simp only [c2_compDegA, c2_compA, c2_bit_packBits_succ, c2_bit_packBits_zero, Nat.reduceAdd]
    rw [c2_ite_adj_self G ⟨7, by omega⟩, c2_ite_adj_comm G ⟨7, by omega⟩ ⟨1, by omega⟩,
      c2_ite_adj_comm G ⟨7, by omega⟩ ⟨2, by omega⟩,
      c2_ite_adj_comm G ⟨7, by omega⟩ ⟨3, by omega⟩,
      c2_ite_adj_comm G ⟨7, by omega⟩ ⟨4, by omega⟩,
      c2_ite_adj_comm G ⟨7, by omega⟩ ⟨5, by omega⟩,
      c2_ite_adj_comm G ⟨7, by omega⟩ ⟨6, by omega⟩]
    have h1 := c2_ite_adj_add_not G ⟨1, by omega⟩ ⟨7, by omega⟩
    have h2 := c2_ite_adj_add_not G ⟨2, by omega⟩ ⟨7, by omega⟩
    have h3 := c2_ite_adj_add_not G ⟨3, by omega⟩ ⟨7, by omega⟩
    have h4 := c2_ite_adj_add_not G ⟨4, by omega⟩ ⟨7, by omega⟩
    have h5 := c2_ite_adj_add_not G ⟨5, by omega⟩ ⟨7, by omega⟩
    have h6 := c2_ite_adj_add_not G ⟨6, by omega⟩ ⟨7, by omega⟩
    omega

private lemma decomp_10_7 {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10) (hreg : ∀ v, G.degree v = 7) :
    HasLinearForestDecomposition G 4 := by
  classical
  obtain ⟨G1, _, hreg1, h01, hback1⟩ := c2_norm_7reg G hcard hreg
  let π : Equiv.Perm (Fin 7) := Tuple.sort (c2_row107 G1)
  let eA : Equiv.Perm (Fin 10) := c2_liftA7 π
  let G2 : SimpleGraph (Fin 10) := c2_pullback eA G1
  apply hback1
  apply decomp_of_equiv eA (c2_pullback_adj_iff eA G1)
  have hreg2 : ∀ v : Fin 10, G2.degree v = 7 := fun v => by
    rw [c2_pullback_degree eA G1 v]; exact hreg1 _
  have h02 : ∀ v : Fin 10, G2.Adj ⟨0, by omega⟩ v ↔ 1 ≤ v.val ∧ v.val ≤ 7 := by
    intro v
    change G1.Adj (eA.symm ⟨0, by omega⟩) (eA.symm v) ↔ _
    have h0fix : eA.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := by simp [eA, c2_liftA7]
    rw [h0fix, h01]
    by_cases hv : 1 ≤ v.val ∧ v.val ≤ 7
    · simp only [eA, c2_liftA7, Equiv.coe_fn_symm_mk, dif_pos hv]
      omega
    · simp only [eA, c2_liftA7, Equiv.coe_fn_symm_mk, dif_neg hv]
  have hrow2 : ∀ i : Fin 7, c2_row107 G2 i = c2_row107 G1 (π i) := by
    intro i
    simp only [c2_row107]
    congr 1
    have hi : 1 ≤ 1 + i.val ∧ 1 + i.val ≤ 7 := by omega
    have h8 : ¬ (1 ≤ (8 : ℕ) ∧ (8 : ℕ) ≤ 7) := by omega
    have h9 : ¬ (1 ≤ (9 : ℕ) ∧ (9 : ℕ) ≤ 7) := by omega
    have hadj8 : G2.Adj ⟨1 + i.val, by omega⟩ ⟨8, by omega⟩ ↔
        G1.Adj ⟨1 + (π i).val, by omega⟩ ⟨8, by omega⟩ := by
      change G1.Adj (eA.symm ⟨1 + i.val, by omega⟩) (eA.symm ⟨8, by omega⟩) ↔ _
      simp only [eA, c2_liftA7, Equiv.coe_fn_symm_mk, dif_pos hi, dif_neg h8,
        Nat.add_sub_cancel_left, Fin.eta]
    have hadj9 : G2.Adj ⟨1 + i.val, by omega⟩ ⟨9, by omega⟩ ↔
        G1.Adj ⟨1 + (π i).val, by omega⟩ ⟨9, by omega⟩ := by
      change G1.Adj (eA.symm ⟨1 + i.val, by omega⟩) (eA.symm ⟨9, by omega⟩) ↔ _
      simp only [eA, c2_liftA7, Equiv.coe_fn_symm_mk, dif_pos hi, dif_neg h9,
        Nat.add_sub_cancel_left, Fin.eta]
    simp only [hadj8, hadj9]
  have hmono : Monotone (c2_row107 G2) := by
    intro i j hij
    rw [hrow2 i, hrow2 j]
    exact Tuple.monotone_sort (c2_row107 G1) hij
  set mB := c2_maskB107 G2
  set r0 := c2_row107 G2 ⟨0, by omega⟩
  set r1 := c2_row107 G2 ⟨1, by omega⟩
  set r2 := c2_row107 G2 ⟨2, by omega⟩
  set r3 := c2_row107 G2 ⟨3, by omega⟩
  set r4 := c2_row107 G2 ⟨4, by omega⟩
  set r5 := c2_row107 G2 ⟨5, by omega⟩
  set r6 := c2_row107 G2 ⟨6, by omega⟩
  set compA := c2_compA G2
  have hmB : mB < 2 := by simp only [mB, c2_maskB107]; split_ifs <;> omega
  have hr6 : r6 < 4 := c2_row107_lt G2 ⟨6, by omega⟩
  have hcompA : compA < 2097152 := c2_compA_lt G2
  have h01' : r0 ≤ r1 := hmono (Fin.mk_le_mk.mpr (by omega))
  have h12' : r1 ≤ r2 := hmono (Fin.mk_le_mk.mpr (by omega))
  have h23' : r2 ≤ r3 := hmono (Fin.mk_le_mk.mpr (by omega))
  have h34' : r3 ≤ r4 := hmono (Fin.mk_le_mk.mpr (by omega))
  have h45' : r4 ≤ r5 := hmono (Fin.mk_le_mk.mpr (by omega))
  have h56' : r5 ≤ r6 := hmono (Fin.mk_le_mk.mpr (by omega))
  have hdegEq : ∀ v : Fin 10, ∑ w : Fin 10, (if G2.Adj v w then 1 else 0) = 7 := fun v => by
    rw [← c2_degree_eq_sum]; exact hreg2 v
  have hc0 : c2_bit r0 0 + c2_bit r1 0 + c2_bit r2 0 + c2_bit r3 0 +
      c2_bit r4 0 + c2_bit r5 0 + c2_bit r6 0 + mB = 7 := by
    have h8 := hdegEq ⟨8, by omega⟩
    rw [c2_sum_fin10] at h8
    have h80 : ¬ G2.Adj ⟨8, by omega⟩ ⟨0, by omega⟩ := fun h => by
      have hm := (h02 ⟨8, by omega⟩).mp h.symm
      dsimp only at hm; omega
    simp only [h80, ↓reduceIte, zero_add] at h8
    rw [c2_ite_adj_self G2 ⟨8, by omega⟩, add_zero] at h8
    rw [c2_col_row107 G2 (j := 0) (by omega)]
    exact h8
  have hc1 : c2_bit r0 1 + c2_bit r1 1 + c2_bit r2 1 + c2_bit r3 1 +
      c2_bit r4 1 + c2_bit r5 1 + c2_bit r6 1 + mB = 7 := by
    have h9 := hdegEq ⟨9, by omega⟩
    rw [c2_sum_fin10] at h9
    have h90 : ¬ G2.Adj ⟨9, by omega⟩ ⟨0, by omega⟩ := fun h => by
      have hm := (h02 ⟨9, by omega⟩).mp h.symm
      dsimp only at hm; omega
    simp only [h90, ↓reduceIte, zero_add] at h9
    rw [c2_ite_adj_self G2 ⟨9, by omega⟩, add_zero,
      c2_ite_adj_comm G2 ⟨9, by omega⟩ ⟨8, by omega⟩] at h9
    rw [c2_col_row107 G2 (j := 1) (by omega)]
    exact h9
  have hdA : ∀ i : Fin 7, c2_compDegA compA i.val = c2_pop2 (c2_row107 G2 i) := by
    intro i
    dsimp only [compA]
    have hi := hdegEq ⟨1 + i.val, by omega⟩
    rw [c2_sum_fin10] at hi
    have h0i : G2.Adj ⟨1 + i.val, by omega⟩ ⟨0, by omega⟩ :=
      ((h02 ⟨1 + i.val, by omega⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩).symm
    simp only [h0i, ↓reduceIte] at hi
    have hsum := c2_degA_add_compDegA G2 i
    rw [c2_pop2_row107 G2 i]
    omega
  have hadj : ∀ (u v : Fin 10), u.val < v.val →
      (c2_adj107 mB r0 r1 r2 r3 r4 r5 r6 compA u.val v.val = true ↔ G2.Adj u v) := by
    intro u v huv
    by_cases hu0 : u.val = 0
    · have hu : u = ⟨0, by omega⟩ := Fin.ext hu0
      rw [hu] at huv ⊢
      simp only [c2_adj107, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq, h02]
      exact ⟨fun hv => ⟨by dsimp at huv; omega, hv⟩, fun hv => hv.2⟩
    · have hu0b : (u.val == 0) = false := beq_false_of_ne hu0
      by_cases hv7 : v.val ≤ 7
      · simp only [c2_adj107, hu0b, Bool.false_eq_true, ↓reduceIte, hv7]
        rw [c2_bit_compA G2 (by omega) huv hv7, decide_eq_true_eq]
      · by_cases hu7 : u.val ≤ 7
        · simp only [c2_adj107, hu0b, Bool.false_eq_true, ↓reduceIte, hv7, hu7]
          rw [c2_getRow7_apply (c2_row107 G2) (i := u.val - 1) (by omega)]
          rw [c2_bit_row107_val G2 ⟨u.val - 1, by omega⟩ (j := v.val - 8) (by omega)]
          have hu' : (⟨1 + (u.val - 1), by omega⟩ : Fin 10) = u :=
            Fin.ext (by dsimp; omega)
          have hv' : (⟨8 + (v.val - 8), by omega⟩ : Fin 10) = v :=
            Fin.ext (by dsimp; omega)
          rw [hu', hv']
          by_cases h : G2.Adj u v
          · simp only [if_pos h]
            exact ⟨fun _ => h, fun _ => rfl⟩
          · simp only [if_neg h]
            exact ⟨fun h0 => absurd h0 (by decide), fun h1 => absurd h1 h⟩
        · simp only [c2_adj107, hu0b, Bool.false_eq_true, ↓reduceIte, hv7, hu7]
          have hu' : u = ⟨8, by omega⟩ :=
            Fin.ext (by dsimp only; have := u.isLt; have := v.isLt; omega)
          have hv' : v = ⟨9, by omega⟩ :=
            Fin.ext (by dsimp only; have := u.isLt; have := v.isLt; omega)
          rw [hu', hv']
          simp only [mB, c2_maskB107]
          by_cases h : G2.Adj ⟨8, by omega⟩ ⟨9, by omega⟩
          · simp only [if_pos h]
            exact ⟨fun _ => h, fun _ => rfl⟩
          · simp only [if_neg h]
            exact ⟨fun h0 => absurd h0 (by decide), fun h1 => absurd h1 h⟩
  have hok := c2_check107_sound hmB hr6 hcompA h01' h12' h23' h34' h45' h56' hc0 hc1
    (hdA ⟨0, by omega⟩) (hdA ⟨1, by omega⟩) (hdA ⟨2, by omega⟩) (hdA ⟨3, by omega⟩)
    (hdA ⟨4, by omega⟩) (hdA ⟨5, by omega⟩) (hdA ⟨6, by omega⟩)
  unfold c2_verify107 at hok
  rcases h : lookupW4 tree107 (c2_key107 mB r0 r1 r2 r3 r4 r5 r6 compA) with ⟨w0, w1, w2, w3⟩
  rw [h] at hok
  exact decomp_of_verifyWitness G2 (c2_adj107 mB r0 r1 r2 r3 r4 r5 r6 compA)
    (c2_ws4 w0 w1 w2 w3) hadj hok

theorem OMA.solution :
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R2_H3_R1.H1 := by
  intro V _ _ G _ k hcard hreg
  rcases card_cases G k hcard hreg with
    rfl | rfl | ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩
  · exact decomp_k0 G hreg
  · exact decomp_k1 G hreg
  · exact decomp_complete G 2 (Or.inl rfl) hc hreg
  · exact decomp_8_5 G hc hreg
  · exact decomp_complete G 3 (Or.inr (Or.inl rfl)) hc hreg
  · exact decomp_10_5 G hc hreg
  · exact decomp_10_7 G hc hreg
  · exact decomp_complete G 4 (Or.inr (Or.inr rfl)) hc hreg
