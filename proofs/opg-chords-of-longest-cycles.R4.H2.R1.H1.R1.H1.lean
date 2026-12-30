import OMAReductions.R_opg_chords_of_longest_cycles_R4_H2_R1_H1_R1

/-!
# Proof of opg-chords-of-longest-cycles.R4.H2.R1.H1.R1.H1

Proves that every 3-connected graph on at most 10 vertices with a longest cycle
`c` of length at least 8 and an isolated vertex `v1` outside `c` (with the
outside subgraph disconnected) has a chord on `c`:

1. `c` has at least 8 distinct vertices, and disconnectedness outside `c` gives
   two distinct vertices `v1, v2` outside `c`, so `|V| = 10`, `c.length = 8`,
   and neither `v1` nor `v2` is adjacent to any vertex outside `c`.
2. Assume `c` has no chord. By 3-connectivity, every vertex has degree >= 3,
   so every vertex of `c` must be adjacent to `v1` or `v2`.
3. Neither `v1` nor `v2` can be adjacent to two consecutive vertices of `c`,
   otherwise inserting it yields a 9-cycle, contradicting maximality of `c`.
4. Thus the neighborhoods of `v1` and `v2` on `c` are independent sets in
   `C_8` covering all 8 vertices, so one is `{c_0, c_2, c_4, c_6}` and the
   other is `{c_1, c_3, c_5, c_7}`.
5. The walk `a - c_0 - c_7 - c_6 - c_5 - b - c_1 - c_2 - c_3 - c_4 - a` is a
   10-cycle, contradicting `c.length = 8`.
-/

namespace OMA.P_opg_chords_of_longest_cycles_R4_H2_R1_H1_R1_H1

open OMA.S_opg_chords_of_longest_cycles SimpleGraph
open scoped Classical

private lemma edges_get_eq_sym2 {V : Type} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (k : ℕ) (hk : k < w.edges.length),
      w.edges[k] = s(w.getVert k, w.getVert (k + 1))
  | _, _, .nil, _, hk => by simp at hk
  | _, _, .cons _ _, 0, _ => by simp
  | _, _, .cons _ rest, k + 1, hk => by
    simp only [Walk.edges_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
    exact edges_get_eq_sym2 rest k (by simpa using hk)

private lemma cycle_of_ten {V : Type} {G : SimpleGraph V} (f : Fin 10 → V)
    (hinj : Function.Injective f)
    (hadj : ∀ i : Fin 10, G.Adj (f i) (f ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩)) :
    ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ w.length = 10 := by
  let w : G.Walk (f 0) (f 0) :=
    Walk.cons (hadj 0) (Walk.cons (hadj 1) (Walk.cons (hadj 2) (Walk.cons (hadj 3)
      (Walk.cons (hadj 4) (Walk.cons (hadj 5) (Walk.cons (hadj 6) (Walk.cons (hadj 7)
        (Walk.cons (hadj 8) (Walk.cons (hadj 9) Walk.nil)))))))))
  refine ⟨f 0, w, ?_, rfl⟩
  have hne : ∀ i j : Fin 10, i ≠ j → f i ≠ f j := fun i j hij h => hij (hinj h)
  refine ⟨⟨⟨?_⟩, by simp [w]⟩, ?_⟩
  · simp [w]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      repeat' constructor
    all_goals first
      | (intro h; exact hne _ _ (by decide) h)
      | (intro h _; exact hne _ _ (by decide) h)
  · simp [w]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      repeat' constructor
    all_goals exact hne _ _ (by decide)

private lemma cycle_of_nine {V : Type} {G : SimpleGraph V} (f : Fin 9 → V)
    (hinj : Function.Injective f)
    (hadj : ∀ i : Fin 9, G.Adj (f i) (f ⟨(i.val + 1) % 9, Nat.mod_lt _ (by omega)⟩)) :
    ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ w.length = 9 := by
  let w : G.Walk (f 0) (f 0) :=
    Walk.cons (hadj 0) (Walk.cons (hadj 1) (Walk.cons (hadj 2) (Walk.cons (hadj 3)
      (Walk.cons (hadj 4) (Walk.cons (hadj 5) (Walk.cons (hadj 6) (Walk.cons (hadj 7)
        (Walk.cons (hadj 8) Walk.nil))))))))
  refine ⟨f 0, w, ?_, rfl⟩
  have hne : ∀ i j : Fin 9, i ≠ j → f i ≠ f j := fun i j hij h => hij (hinj h)
  refine ⟨⟨⟨?_⟩, by simp [w]⟩, ?_⟩
  · simp [w]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      repeat' constructor
    all_goals first
      | (intro h; exact hne _ _ (by decide) h)
      | (intro h _; exact hne _ _ (by decide) h)
  · simp [w]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      repeat' constructor
    all_goals exact hne _ _ (by decide)

theorem main : OMA.R_opg_chords_of_longest_cycles_R4_H2_R1_H1_R1.H1 := by
  intro V _ G hle hconn u c hlong hlen _ hdisconn ⟨v1, hv1, hv1_iso⟩
  by_contra hnochord
  have hcyc : c.IsCycle := hlong.1
  have hnodup : c.support.tail.Nodup := hcyc.support_nodup
  have hlen_tail : c.support.tail.length = c.length := by
    rw [List.length_tail, Walk.length_support]; omega
  let C : Finset V := c.support.tail.toFinset
  have hC_card_eq : C.card = c.length := by
    rw [List.toFinset_card_of_nodup hnodup, hlen_tail]
  have hC_mem_iff : ∀ x : V, x ∈ C ↔ x ∈ c.support := by
    intro x
    rw [List.mem_toFinset]
    constructor
    · exact List.mem_of_mem_tail
    · intro hx
      obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hx
      rw [Walk.length_support] at hk
      by_cases hk0 : k = 0
      · have hu : x = u := by
          rw [← hgk, ← Walk.getVert_eq_support_getElem c (by omega), hk0, Walk.getVert_zero]
        have hl : c.support.tail[c.length - 1]'(by omega) = x := by
          rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem c (by omega),
              show c.length - 1 + 1 = c.length by omega, Walk.getVert_length, hu]
        exact hl ▸ List.getElem_mem _
      · have : c.support.tail[k - 1]'(by omega) = x := by
          rw [List.getElem_tail]
          simpa [show k - 1 + 1 = k by omega] using hgk
        exact this ▸ List.getElem_mem _
  -- Find second vertex v2 outside c
  let O := {v : V | v ∉ c.support}
  let x1 : O := ⟨v1, hv1⟩
  have hex_x2 : ∃ x2 : O, x2 ≠ x1 := by
    by_contra h
    push Not at h
    have : Nonempty O := ⟨x1⟩
    refine hdisconn ⟨fun a b => ?_⟩
    rw [h a, h b]
  obtain ⟨⟨v2, hv2⟩, hx2ne⟩ := hex_x2
  have hv12 : v1 ≠ v2 := fun heq => hx2ne (Subtype.ext heq.symm)
  have hdisj : Disjoint C ({v1, v2} : Finset V) := by
    rw [Finset.disjoint_left]
    intro v hvC hv12m
    have hmem := (hC_mem_iff v).mp hvC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv12m
    rcases hv12m with rfl | rfl
    · exact hv1 hmem
    · exact hv2 hmem
  have htot := Finset.card_le_univ (C ∪ {v1, v2})
  rw [Finset.card_union_of_disjoint hdisj, hC_card_eq, Finset.card_pair hv12] at htot
  have hcard10 : Fintype.card V = 10 := by omega
  have hclen8 : c.length = 8 := by omega
  have hC_univ : C ∪ {v1, v2} = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_union_of_disjoint hdisj, hC_card_eq, Finset.card_pair hv12, hclen8, hcard10])
  -- Parameterize the 8-cycle as p i = c.getVert i.val
  let p : Fin 8 → V := fun i => c.getVert i.val
  have hgv8 : c.getVert 8 = c.getVert 0 := by
    rw [Walk.getVert_zero, ← hclen8, Walk.getVert_length]
  have hp_mem : ∀ i : Fin 8, p i ∈ c.support := fun i => Walk.getVert_mem_support c i.val
  have htail_eq : ∀ k : ℕ, (hk : k < 8) → c.support.tail[k]'(by omega) = c.getVert (k + 1) := by
    intro k hk
    rw [List.getElem_tail, Walk.getVert_eq_support_getElem c (by omega)]
  have hp_inj : Function.Injective p := by
    intro i j hij
    have hpos : ∀ x : Fin 8, p x = c.support.tail[if x.val = 0 then 7 else x.val - 1]'(by split_ifs <;> omega) := by
      intro x
      by_cases hx : x.val = 0
      · simp only [hx, ↓reduceIte, htail_eq 7 (by omega), hgv8, p]
      · simp only [hx, ↓reduceIte, htail_eq (x.val - 1) (by omega), p]
        congr 1; omega
    let ii : Fin c.support.tail.length := ⟨if i.val = 0 then 7 else i.val - 1, by split_ifs <;> omega⟩
    let jj : Fin c.support.tail.length := ⟨if j.val = 0 then 7 else j.val - 1, by split_ifs <;> omega⟩
    have heq : ii = jj := (List.nodup_iff_injective_getElem.mp hnodup) ((hpos i).symm.trans (hij.trans (hpos j)))
    have hidx : ii.val = jj.val := congrArg Fin.val heq
    dsimp [ii, jj] at hidx
    exact Fin.ext (by by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp_all <;> omega)
  have hp_adj : ∀ i : Fin 8, G.Adj (p i) (p ⟨(i.val + 1) % 8, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    have ha := Walk.adj_getVert_succ c (by omega : i.val < c.length)
    change G.Adj (c.getVert i.val) (c.getVert ((i.val + 1) % 8))
    by_cases h7 : i.val = 7
    · have hm : (i.val + 1) % 8 = 0 := by omega
      rw [hm, ← hgv8]
      rw [h7] at ha ⊢
      exact ha
    · rw [show (i.val + 1) % 8 = i.val + 1 by omega]; exact ha
  have hp_surj : ∀ v ∈ c.support, ∃ i : Fin 8, p i = v := by
    intro v hv
    obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hv
    have hk9 : k ≤ 8 := by rw [Walk.length_support] at hk; omega
    have hv_eq : c.getVert k = v := by rw [Walk.getVert_eq_support_getElem c (by omega), hgk]
    by_cases h8 : k = 8
    · exact ⟨0, by dsimp [p]; rw [← hgv8, ← h8, hv_eq]⟩
    · exact ⟨⟨k, by omega⟩, hv_eq⟩
  -- Every vertex on c is adjacent to v1 or v2 (else deleting its 2 cycle neighbors isolates it)
  have hcov : ∀ i : Fin 8, G.Adj v1 (p i) ∨ G.Adj v2 (p i) := by
    intro i
    by_contra hnone
    push Not at hnone
    let S : Finset V := {p ⟨(i.val + 7) % 8, by omega⟩, p ⟨(i.val + 1) % 8, by omega⟩}
    have hScard : S.card < 3 := Finset.card_le_two.trans_lt (by omega)
    have hcon := hconn.2 S hScard
    have hi_notS : p i ∉ S := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by have := congrArg Fin.val (hp_inj h); dsimp at this; omega,
             fun h => by have := congrArg Fin.val (hp_inj h); dsimp at this; omega⟩
    have hv1_notS : v1 ∉ S := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hv1 (h ▸ hp_mem _), fun h => hv1 (h ▸ hp_mem _)⟩
    have hno_edge : ∀ w : V, w ∉ S → ¬ G.Adj (p i) w := by
      intro w hw hadj
      have hw_mem : w ∈ C ∪ {v1, v2} := by rw [hC_univ]; exact Finset.mem_univ w
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw_mem
      rcases hw_mem with hwC | rfl | rfl
      · obtain ⟨j, rfl⟩ := hp_surj w ((hC_mem_iff w).mp hwC)
        have hnot_eq : j ≠ i := fun h => G.loopless.irrefl (p i) (h ▸ hadj)
        have hnot_next : j.val ≠ (i.val + 1) % 8 := fun h => hw (by
          rw [show j = ⟨(i.val + 1) % 8, by omega⟩ from Fin.ext h]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hnot_prev : j.val ≠ (i.val + 7) % 8 := fun h => hw (by
          rw [show j = ⟨(i.val + 7) % 8, by omega⟩ from Fin.ext h]
          exact Finset.mem_insert_self _ _)
        have hnot_edge : s(p i, p j) ∉ c.edges := by
          intro hmem
          obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hmem
          have hk8 : k < 8 := by rw [Walk.length_edges] at hk; omega
          have hed := edges_get_eq_sym2 c k hk
          rw [hed] at hke
          have e1 : c.getVert k = p ⟨k, hk8⟩ := rfl
          have e2 : c.getVert (k + 1) = p ⟨(k + 1) % 8, by omega⟩ := by
            by_cases h7 : k = 7
            · rw [h7, hgv8]
            · dsimp [p]; congr 1; exact (Nat.mod_eq_of_lt (by omega)).symm
          rw [e1, e2, Sym2.eq_iff] at hke
          rcases hke with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hi_k := congrArg Fin.val (hp_inj h1)
            have hj_k := congrArg Fin.val (hp_inj h2)
            dsimp at hi_k hj_k; omega
          · have hi_k := congrArg Fin.val (hp_inj h1)
            have hj_k := congrArg Fin.val (hp_inj h2)
            dsimp at hi_k hj_k; omega
        exact hnochord ⟨p i, p j, hadj, hp_mem i, hp_mem j, hnot_edge⟩
      · exact hnone.1 hadj.symm
      · exact hnone.2 hadj.symm
    obtain ⟨w⟩ := hcon.preconnected ⟨p i, hi_notS⟩ ⟨v1, hv1_notS⟩
    cases w with
    | nil => exact hv1 (hp_mem i)
    | @cons _ y _ hadj _ => exact hno_edge y.val y.property hadj
  -- Neither v1 nor v2 can be adjacent to two consecutive vertices of c (else a 9-cycle)
  have hno_consec : ∀ v : V, v ∉ c.support → ∀ i : Fin 8,
      ¬ (G.Adj v (p i) ∧ G.Adj v (p ⟨(i.val + 1) % 8, by omega⟩)) := by
    intro v hv i ⟨h1, h2⟩
    let f : Fin 9 → V := fun t =>
      if t.val = 0 then v else p ⟨(i.val + t.val) % 8, Nat.mod_lt _ (by omega)⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      dsimp only [f] at hab
      by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
      · exact Fin.ext (by omega)
      · rw [if_pos ha, if_neg hb] at hab; exact absurd (hab ▸ hp_mem _) hv
      · rw [if_neg ha, if_pos hb] at hab; exact absurd (hab.symm ▸ hp_mem _) hv
      · rw [if_neg ha, if_neg hb] at hab
        have hv_eq := congrArg Fin.val (hp_inj hab)
        dsimp at hv_eq; exact Fin.ext (by omega)
    have hf_adj : ∀ t : Fin 9, G.Adj (f t) (f ⟨(t.val + 1) % 9, Nat.mod_lt _ (by omega)⟩) := by
      intro t
      dsimp only [f]
      by_cases h0 : t.val = 0
      · rw [if_pos h0, if_neg (by omega : (t.val + 1) % 9 ≠ 0)]
        convert h2 using 2; exact Fin.ext (by dsimp; omega)
      · by_cases h8 : t.val = 8
        · rw [if_neg h0, if_pos (by omega : (t.val + 1) % 9 = 0)]
          have : (i.val + t.val) % 8 = i.val := by omega
          exact (show p ⟨(i.val + t.val) % 8, _⟩ = p i by congr 1; exact Fin.ext this) ▸ h1.symm
        · rw [if_neg h0, if_neg (by omega : (t.val + 1) % 9 ≠ 0)]
          have ha := hp_adj ⟨(i.val + t.val) % 8, Nat.mod_lt _ (by omega)⟩
          convert ha using 2; exact Fin.ext (by dsimp; omega)
    obtain ⟨u9, w9, hcyc9, hlen9⟩ := cycle_of_nine f hf_inj hf_adj
    have := hlong.2 u9 w9 hcyc9
    omega
  -- Hence alternating neighborhoods on C_8 yield a 10-cycle
  have h10_of_parity : ∀ a b : V, a ∉ c.support → b ∉ c.support → a ≠ b →
      (∀ i : Fin 8, i.val % 2 = 0 → G.Adj a (p i)) →
      (∀ i : Fin 8, i.val % 2 = 1 → G.Adj b (p i)) → False := by
    intro a b ha hb hab heven hodd
    let f : Fin 10 → V := ![a, p 0, p 7, p 6, p 5, b, p 1, p 2, p 3, p 4]
    have hidx_ne : ∀ (x y : Fin 10), f x = f y → x = y := by
      have hp_ne : ∀ (x y : Fin 8), p x = p y → x = y := fun _ _ h => hp_inj h
      intro x y hxy
      have h10 : ∀ t : Fin 10, (f t = a → t = 0) ∧ (f t = b → t = 5) := by
        intro t
        refine ⟨fun ht => ?_, fun ht => ?_⟩
        · fin_cases t
          · rfl
          · exact absurd (ht ▸ hp_mem 0) ha
          · exact absurd (ht ▸ hp_mem 7) ha
          · exact absurd (ht ▸ hp_mem 6) ha
          · exact absurd (ht ▸ hp_mem 5) ha
          · exact absurd ht.symm hab
          · exact absurd (ht ▸ hp_mem 1) ha
          · exact absurd (ht ▸ hp_mem 2) ha
          · exact absurd (ht ▸ hp_mem 3) ha
          · exact absurd (ht ▸ hp_mem 4) ha
        · fin_cases t
          · exact absurd ht hab
          · exact absurd (ht ▸ hp_mem 0) hb
          · exact absurd (ht ▸ hp_mem 7) hb
          · exact absurd (ht ▸ hp_mem 6) hb
          · exact absurd (ht ▸ hp_mem 5) hb
          · rfl
          · exact absurd (ht ▸ hp_mem 1) hb
          · exact absurd (ht ▸ hp_mem 2) hb
          · exact absurd (ht ▸ hp_mem 3) hb
          · exact absurd (ht ▸ hp_mem 4) hb
      let code : Fin 10 → Fin 8 := ![0, 0, 7, 6, 5, 0, 1, 2, 3, 4]
      have hcode : ∀ t : Fin 10, t ≠ 0 → t ≠ 5 → f t = p (code t) := by
        intro t h0 h5
        fin_cases t
        · exact absurd rfl h0
        · rfl
        · rfl
        · rfl
        · rfl
        · exact absurd rfl h5
        · rfl
        · rfl
        · rfl
        · rfl
      by_cases hx0 : x = 0
      · subst hx0; exact ((h10 y).1 hxy.symm).symm
      · by_cases hx5 : x = 5
        · subst hx5; exact ((h10 y).2 hxy.symm).symm
        · have hy0 : y ≠ 0 := fun hy => hx0 ((h10 x).1 (by rw [hxy, hy]; rfl))
          have hy5 : y ≠ 5 := fun hy => hx5 ((h10 x).2 (by rw [hxy, hy]; rfl))
          have hc : code x = code y := hp_ne _ _ (by rw [← hcode x hx0 hx5, ← hcode y hy0 hy5, hxy])
          have hcinj : ∀ u v : Fin 10, u ≠ 0 → u ≠ 5 → v ≠ 0 → v ≠ 5 → code u = code v → u = v := by
            decide
          exact hcinj x y hx0 hx5 hy0 hy5 hc
    have hf_adj : ∀ t : Fin 10, G.Adj (f t) (f ⟨(t.val + 1) % 10, Nat.mod_lt _ (by omega)⟩) := by
      intro t
      fin_cases t <;> dsimp [f]
      · exact heven 0 (by omega)
      · exact (hp_adj 7).symm
      · exact (hp_adj 6).symm
      · exact (hp_adj 5).symm
      · exact (hodd 5 (by omega)).symm
      · exact hodd 1 (by omega)
      · exact hp_adj 1
      · exact hp_adj 2
      · exact hp_adj 3
      · exact (heven 4 (by omega)).symm
    obtain ⟨u10, w10, hcyc10, hlen10⟩ := cycle_of_ten f hidx_ne hf_adj
    have := hlong.2 u10 w10 hcyc10
    omega
  -- Case split on G.Adj v1 (p 0)
  by_cases h0 : G.Adj v1 (p 0)
  · have halt : ∀ k : ℕ, (hk : k < 8) →
        (k % 2 = 0 → G.Adj v1 (p ⟨k, hk⟩)) ∧ (k % 2 = 1 → G.Adj v2 (p ⟨k, hk⟩)) := by
      intro k hk
      induction k with
      | zero => exact ⟨fun _ => h0, fun h => by omega⟩
      | succ m ih =>
        obtain ⟨h1m, h2m⟩ := ih (by omega)
        by_cases he : m % 2 = 0
        · have hv1_not : ¬ G.Adj v1 (p ⟨m + 1, hk⟩) := fun hx =>
            hno_consec v1 hv1 ⟨m, by omega⟩ ⟨h1m he, by convert hx using 2; exact Fin.ext (by dsimp; omega)⟩
          exact ⟨fun h => by omega, fun _ => (hcov ⟨m + 1, hk⟩).resolve_left hv1_not⟩
        · have ho : m % 2 = 1 := by omega
          have hv2_not : ¬ G.Adj v2 (p ⟨m + 1, hk⟩) := fun hx =>
            hno_consec v2 hv2 ⟨m, by omega⟩ ⟨h2m ho, by convert hx using 2; exact Fin.ext (by dsimp; omega)⟩
          exact ⟨fun _ => (hcov ⟨m + 1, hk⟩).resolve_right hv2_not, fun h => by omega⟩
    exact h10_of_parity v1 v2 hv1 hv2 hv12
      (fun i hi => (halt i.val i.isLt).1 hi) (fun i hi => (halt i.val i.isLt).2 hi)
  · have h0' : G.Adj v2 (p 0) := (hcov 0).resolve_left h0
    have halt : ∀ k : ℕ, (hk : k < 8) →
        (k % 2 = 0 → G.Adj v2 (p ⟨k, hk⟩)) ∧ (k % 2 = 1 → G.Adj v1 (p ⟨k, hk⟩)) := by
      intro k hk
      induction k with
      | zero => exact ⟨fun _ => h0', fun h => by omega⟩
      | succ m ih =>
        obtain ⟨h2m, h1m⟩ := ih (by omega)
        by_cases he : m % 2 = 0
        · have hv2_not : ¬ G.Adj v2 (p ⟨m + 1, hk⟩) := fun hx =>
            hno_consec v2 hv2 ⟨m, by omega⟩ ⟨h2m he, by convert hx using 2; exact Fin.ext (by dsimp; omega)⟩
          exact ⟨fun h => by omega, fun _ => (hcov ⟨m + 1, hk⟩).resolve_right hv2_not⟩
        · have ho : m % 2 = 1 := by omega
          have hv1_not : ¬ G.Adj v1 (p ⟨m + 1, hk⟩) := fun hx =>
            hno_consec v1 hv1 ⟨m, by omega⟩ ⟨h1m ho, by convert hx using 2; exact Fin.ext (by dsimp; omega)⟩
          exact ⟨fun _ => (hcov ⟨m + 1, hk⟩).resolve_left hv1_not, fun h => by omega⟩
    exact h10_of_parity v2 v1 hv2 hv1 hv12.symm
      (fun i hi => (halt i.val i.isLt).1 hi) (fun i hi => (halt i.val i.isLt).2 hi)

end OMA.P_opg_chords_of_longest_cycles_R4_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_opg_chords_of_longest_cycles_R4_H2_R1_H1_R1.H1 :=
  OMA.P_opg_chords_of_longest_cycles_R4_H2_R1_H1_R1_H1.main
