import OMAReductions.R_opg_partitioning_planar_digraphs_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @yi908478-oss
-- Source: https://www.openproblemgarden.org/op/partitioning_planar_digraphs
/-!
We prove the small-order transitive-triangle branch of the reduction of
the two-colour conjecture. We use neither a rotation system nor an Euler
formula assumption. An obstruction for a continuous drawing of K3,3 is
obtained by lifting differences to the complex logarithm.
-/

namespace ThreePaths

open scoped Classical

variable {V : Type}

-- A four-leaf star has at least twelve incidences with at most five outside
-- vertices. Some outside vertex must see three of the leaves.
private theorem findCore (r : V → V → Prop)
    (sym : ∀ x y, r x y → r y x) (irr : ∀ x, ¬ r x x)
    (nt : ∀ x y z, r x y → r y z → ¬ r x z)
    (T : Finset V) (small : T.card ≤ 10) (v : V) (hv : v ∈ T)
    (deg : ∀ x ∈ T, 4 ≤ (T.filter (r x)).card) :
    ∃ w ∈ T, v ≠ w ∧ ∃ C ⊆ T, C.card = 3 ∧ ∀ c ∈ C, r v c ∧ r w c := by
  obtain ⟨A, ha, ca⟩ := Finset.exists_subset_card_eq (deg v hv)
  have av (x) (hx : x ∈ A) := Finset.mem_filter.mp (ha hx)
  have nv : v ∉ A := fun h => irr v (av v h).2
  let B := T \ insert v A
  have cb : B.card ≤ 5 := by
    have h : insert v A ⊆ T := Finset.insert_subset hv (fun x hx => (av x hx).1)
    dsimp only [B]
    rw [Finset.card_sdiff_of_subset h, Finset.card_insert_of_notMem nv, ca]
    omega
  have low : ∀ x ∈ A, 3 ≤ (B.filter (r x)).card := by
    intro x hx
    have sub : T.filter (r x) ⊆ insert v (B.filter (r x)) := by
      intro y hy
      obtain ⟨yt, xy⟩ := Finset.mem_filter.mp hy
      by_cases yv : y = v
      · exact Finset.mem_insert.mpr (.inl yv)
      have yn : y ∉ A := fun h => nt v x y (av x hx).2 xy (av y h).2
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨yt, by simp [yv, yn]⟩, xy⟩)
    have l := deg x (av x hx).1
    have u := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    omega
  have found : ∃ w ∈ B, 3 ≤ (A.filter (fun x => r x w)).card := by
    by_contra hn
    have high : ∀ w ∈ B, (A.filter (fun x => r x w)).card ≤ 2 := by
      intro w hw
      exact Nat.le_of_not_lt (fun h => hn ⟨w, hw, h⟩)
    have dbl : (∑ x ∈ A, (B.filter (r x)).card) =
        ∑ w ∈ B, (A.filter (fun x => r x w)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have l : 12 ≤ ∑ x ∈ A, (B.filter (r x)).card := by
      simpa [ca] using Finset.sum_le_sum low
    have u : (∑ w ∈ B, (A.filter (fun x => r x w)).card) ≤ B.card * 2 := by
      simpa using Finset.sum_le_sum high
    omega
  obtain ⟨w, hw, hwc⟩ := found
  obtain ⟨C, hc, cc⟩ := Finset.exists_subset_card_eq hwc
  have cv (c) (h : c ∈ C) := Finset.mem_filter.mp (hc h)
  obtain ⟨wt, out⟩ := Finset.mem_sdiff.mp hw
  have vw : v ≠ w := fun e => out (Finset.mem_insert.mpr (.inl e.symm))
  refine ⟨w, wt, vw, C, fun c h => (av c (cv c h).1).1, cc, ?_⟩
  exact fun c h => ⟨(av c (cv c h).1).2, sym c w (cv c h).2⟩

-- A neighbor of v or w sees none of C. Every other vertex missing some
-- member of C also has at most two neighbors in the five-vertex core.
private theorem twoOutside (r : V → V → Prop)
    (nt : ∀ x y z, r x y → r y z → ¬ r x z)
    (T C : Finset V) (v w : V) (cc : C.card = 3)
    (pair : ∀ c ∈ C, r v c ∧ r w c) (y : V)
    (deg : 4 ≤ (T.filter (r y)).card) (miss : ¬ ∀ c ∈ C, r y c) :
    2 ≤ ((T \ insert v (insert w C)).filter (r y)).card := by
  let K := insert v (insert w C)
  have covered : ∃ M : Finset V, M.card ≤ 2 ∧ ∀ c ∈ K, r y c → c ∈ M := by
    by_cases h : r y v ∨ r y w
    · refine ⟨{v,w}, (Finset.card_insert_le _ _).trans (by simp), ?_⟩
      intro c hc yc
      rcases Finset.mem_insert.mp hc with e | h'
      · exact Finset.mem_insert.mpr (.inl e)
      rcases Finset.mem_insert.mp h' with e | hc'
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr e)
      rcases h with h | h
      · exact (nt y v c h (pair c hc').1 yc).elim
      · exact (nt y w c h (pair c hc').2 yc).elim
    · have missingNeighbor : ∃ c ∈ C, ¬ r y c := by
        by_contra hh
        exact miss (fun x hx => Classical.byContradiction fun h' => hh ⟨x, hx, h'⟩)
      obtain ⟨e, he, hn⟩ := missingNeighbor
      refine ⟨C.erase e, by simp [Finset.card_erase_of_mem he, cc], ?_⟩
      intro c hc yc
      rcases Finset.mem_insert.mp hc with eq | hc'
      · subst c
        exact (h (.inl yc)).elim
      rcases Finset.mem_insert.mp hc' with eq | hc''
      · subst c
        exact (h (.inr yc)).elim
      exact Finset.mem_erase.mpr ⟨fun eq => hn (eq ▸ yc), hc''⟩
  obtain ⟨M, cm, cover⟩ := covered
  have sub : T.filter (r y) ⊆ (T \ K).filter (r y) ∪ M := by
    intro c hc
    obtain ⟨ct, yc⟩ := Finset.mem_filter.mp hc
    by_cases ck : c ∈ K
    · exact Finset.mem_union.mpr (.inr (cover c ck yc))
    · exact Finset.mem_union.mpr (.inl
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ct, ck⟩, yc⟩))
  have hu := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  change 2 ≤ ((T \ K).filter (r y)).card
  omega

-- In a set of at most five vertices, two closed neighborhoods of
-- cardinality at least three intersect. Append the final edge into c.
private theorem shortRoute (r : V → V → Prop)
    (sym : ∀ x y, r x y → r y x) (irr : ∀ x, ¬ r x x)
    (D : Finset V) (cd : D.card ≤ 5)
    (low : ∀ x ∈ D, 2 ≤ (D.filter (r x)).card)
    (z c : V) (hz : z ∈ D) (hc : 2 ≤ (D.filter (r c)).card) :
    Relation.TransGen
      (fun x y => x ∈ insert c (D : Set V) ∧ y ∈ insert c (D : Set V) ∧ r x y) z c := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hc)
  obtain ⟨xd, cx⟩ := Finset.mem_filter.mp hx
  let ball := fun u => insert u (D.filter (r u))
  have inside (u) (h : u ∈ D) : ball u ⊆ D :=
    Finset.insert_subset h (Finset.filter_subset _ _)
  have big (u) (h : u ∈ D) : 3 ≤ (ball u).card := by
    have out : u ∉ D.filter (r u) := fun h' => irr u (Finset.mem_filter.mp h').2
    dsimp only [ball]
    rw [Finset.card_insert_of_notMem out]
    exact Nat.succ_le_succ (low u h)
  have un : ball z ∪ ball x ⊆ D := Finset.union_subset (inside z hz) (inside x xd)
  have pos : 0 < (ball z ∩ ball x).card := by
    have h₁ := big z hz
    have h₂ := big x xd
    have h₃ := Finset.card_le_card un
    have h₄ := Finset.card_union_add_card_inter (ball z) (ball x)
    omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp pos
  obtain ⟨tz, tx⟩ := Finset.mem_inter.mp ht
  have td := inside z hz tz
  let E := fun u v => u ∈ insert c (D : Set V) ∧ v ∈ insert c (D : Set V) ∧ r u v
  have edge (u v) (hu : u ∈ D) (hv : v ∈ D) (h : r u v) : E u v :=
    ⟨Set.mem_insert_of_mem _ hu, Set.mem_insert_of_mem _ hv, h⟩
  have endStep : Relation.TransGen E x c :=
    .single ⟨Set.mem_insert_of_mem _ xd, Set.mem_insert _ _, sym _ _ cx⟩
  have tailPath : Relation.TransGen E t c := by
    rcases Finset.mem_insert.mp tx with eq | h
    · rw [eq]
      exact endStep
    · exact Relation.TransGen.head (edge t x td xd (sym _ _ (Finset.mem_filter.mp h).2)) endStep
  rcases Finset.mem_insert.mp tz with eq | h
  · rw [eq] at tailPath
    exact tailPath
  · exact Relation.TransGen.head (edge z t hz td (Finset.mem_filter.mp h).2) tailPath

theorem routes {V : Type} [Fintype V] (r : V → V → Prop)
    (sym : ∀ x y, r x y → r y x) (irr : ∀ x, ¬ r x x)
    (nt : ∀ x y z, r x y → r y z → ¬ r x z)
    (small : Fintype.card V ≤ 10) (S : Set V) (ne : S.Nonempty)
    (deg : ∀ x ∈ S, 4 ≤ (S ∩ {y | r x y}).ncard) :
    ∃ (a b : Fin 3 → V) (D : Fin 3 → Fin 3 → Set V),
      (∀ i j, Relation.TransGen (fun x y => x ∈ D i j ∧ y ∈ D i j ∧ r x y) (a i) (b j)) ∧
      (∀ i j k l, i ≠ k → j ≠ l → Disjoint (D i j) (D k l)) := by
  let T : Finset V := S.toFinset
  have ts := (Finset.card_le_univ T).trans small
  have degree : ∀ x ∈ T, 4 ≤ (T.filter (r x)).card := by
    intro x hx
    have h := deg x (by simpa [T] using hx)
    have e : S ∩ {y | r x y} = (T.filter (r x) : Set V) := by
      ext y
      simp [T]
    rw [e, Set.ncard_coe_finset] at h
    exact h
  obtain ⟨v, vs⟩ := ne
  have vt : v ∈ T := by simpa [T] using vs
  obtain ⟨w, wt, vw, C, ct, cc, pair⟩ := findCore r sym irr nt T ts v vt degree
  have nv : v ∉ C := fun h => irr v (pair v h).1
  have nw : w ∉ C := fun h => irr w (pair w h).2
  let D := T \ insert v (insert w C)
  have hdc : D.card ≤ 5 := by
    have sub := Finset.insert_subset vt (Finset.insert_subset wt ct)
    dsimp only [D]
    rw [Finset.card_sdiff_of_subset sub, Finset.card_insert_of_notMem (by simp [vw, nv]),
      Finset.card_insert_of_notMem nw, cc]
    omega
  have ndv : v ∉ D := by simp [D]
  have ndw : w ∉ D := by simp [D]
  have ndc (c) (hc : c ∈ C) : c ∉ D := fun h =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc))
  have cLow (c) (hc : c ∈ C) : 2 ≤ (D.filter (r c)).card :=
    twoOutside r nt T C v w cc pair c (degree c (ct hc)) (fun h => irr c (h c hc))
  have third : ∃ z ∈ D, ∀ c ∈ C, Relation.TransGen
      (fun x y => x ∈ insert c (D : Set V) ∧ y ∈ insert c (D : Set V) ∧ r x y) z c := by
    by_cases all : ∃ z ∈ D, ∀ c ∈ C, r z c
    · obtain ⟨z, hz, hall⟩ := all
      exact ⟨z, hz, fun c hc =>
        .single ⟨Set.mem_insert_of_mem _ hz, Set.mem_insert _ _, hall c hc⟩⟩
    · have dl : ∀ y ∈ D, 2 ≤ (D.filter (r y)).card := by
        intro y hy
        exact twoOutside r nt T C v w cc pair y (degree y (Finset.mem_sdiff.mp hy).1)
          (fun h => all ⟨y, hy, h⟩)
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (cLow c hc))
      have zd := (Finset.mem_filter.mp hz).1
      exact ⟨z, zd, fun d hd => shortRoute r sym irr D hdc dl z d zd (cLow d hd)⟩
  obtain ⟨z, _, reach⟩ := third
  let f := (Finset.equivFinOfCardEq cc).symm
  let b : Fin 3 → V := fun j => (f j).val
  have bc (j) : b j ∈ C := (f j).property
  have binj : Function.Injective b := fun _ _ e => f.injective (Subtype.ext e)
  let a : Fin 3 → V := ![v,w,z]
  let L : Fin 3 → Set V := ![{v}, {w}, (D : Set V)]
  have lvw : Disjoint ({v} : Set V) {w} := by simp [vw]
  have lvd : Disjoint ({v} : Set V) (D : Set V) := Set.disjoint_singleton_left.mpr ndv
  have lwd : Disjoint ({w} : Set V) (D : Set V) := Set.disjoint_singleton_left.mpr ndw
  have sep (i k) (h : i ≠ k) : Disjoint (L i) (L k) := by
    fin_cases i <;> fin_cases k
    · exact (h rfl).elim
    · exact lvw
    · exact lvd
    · exact lvw.symm
    · exact (h rfl).elim
    · exact lwd
    · exact lvd.symm
    · exact lwd.symm
    · exact (h rfl).elim
  have apart (i j) : b j ∉ L i := by
    fin_cases i
    · exact fun e => nv ((Set.mem_singleton_iff.mp e) ▸ bc j)
    · exact fun e => nw ((Set.mem_singleton_iff.mp e) ▸ bc j)
    · exact ndc _ (bc j)
  refine ⟨a, b, fun i j => insert (b j) (L i), ?_, ?_⟩
  · intro i j
    fin_cases i
    · exact .single ⟨Set.mem_insert_of_mem _ (Set.mem_singleton v), Set.mem_insert _ _,
        (pair _ (bc j)).1⟩
    · exact .single ⟨Set.mem_insert_of_mem _ (Set.mem_singleton w), Set.mem_insert _ _,
        (pair _ (bc j)).2⟩
    · exact reach _ (bc j)
  · intro i j k l ik jl
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases Set.mem_insert_iff.mp hx with e | u
    · subst x
      rcases Set.mem_insert_iff.mp hy with f' | t
      · exact jl (binj f')
      · exact apart k j t
    · rcases Set.mem_insert_iff.mp hy with e | t
      · subst x
        exact apart i l u
      · exact Set.disjoint_left.mp (sep i k ik) u t

end ThreePaths

namespace PlaneTest
noncomputable section

-- A continuous logarithm of a map on a square (or a path).
private theorem liftExp {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (f : C(X, ℂ)) (x : X) (h : ∀ t, f t ≠ 0) :
    ∃ F : C(X, ℂ), ∀ t, Complex.exp (F t) = f t := by
  obtain ⟨F, ⟨_, hF⟩, _⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f
      (a₀ := x) (e₀ := Complex.log (f x)) (Complex.exp_log (h x)) (fun t => h t)
  exact ⟨F, fun t => congrFun hF t⟩

private abbrev Line := C(unitInterval, ℂ)

-- Multiplying by a nonzero constant does not change the increment.
private def Reads (p : Line) (w : ℂ) (L : Line) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ t, Complex.exp (L t) = c * (p t - w)

private def half (p : Line) (w : ℂ) : ℂ := by
  classical
  exact if h : ∃ L, Reads p w L then
    Complex.exp ((h.choose 1 - h.choose 0) / 2)
  else 1

private theorem half_ne (p : Line) (w : ℂ) : half p w ≠ 0 := by
  unfold half
  split
  · exact Complex.exp_ne_zero _
  · exact one_ne_zero

private theorem read_half (p : Line) (w : ℂ) (L : Line) (hL : Reads p w L) :
    half p w = Complex.exp ((L 1 - L 0) / 2) := by
  have h : ∃ F, Reads p w F := ⟨L, hL⟩
  unfold half
  rw [dif_pos h]
  obtain ⟨a, _, ha⟩ := h.choose_spec
  obtain ⟨b, _, hb⟩ := hL
  have he (t : unitInterval) : Complex.exp (h.choose t - L t) = a / b := by
    have hn : p t - w ≠ 0 := by
      intro hz
      apply Complex.exp_ne_zero (L t)
      rw [hb, hz, mul_zero]
    rw [Complex.exp_sub, ha, hb, mul_div_mul_right _ _ hn]
  have eq := Complex.isCoveringMap_exp.const_of_comp
    (g := fun t => h.choose t - L t) (h.choose.continuous.sub L.continuous)
    (fun s t => Subtype.ext ((he s).trans (he t).symm)) 1 0
  have hh : h.choose 1 - h.choose 0 = L 1 - L 0 := by
    change h.choose 1 - L 1 = h.choose 0 - L 0 at eq
    linear_combination eq
  rw [hh]

private theorem icontract : ContractibleSpace unitInterval :=
  (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩

private theorem half_sq (p : Line) (w : ℂ) (h : ∀ t, p t ≠ w) :
    half p w ^ 2 = (p 1 - w) / (p 0 - w) := by
  let _ := icontract
  let _ : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨L, hL⟩ := liftExp (⟨fun t => p t - w, p.continuous.sub continuous_const⟩ :
    C(unitInterval, ℂ)) 0 (fun t => sub_ne_zero.mpr (h t))
  change ∀ t, Complex.exp (L t) = p t - w at hL
  rw [read_half p w L ⟨1, one_ne_zero, by simpa using hL⟩, sq,
    ← Complex.exp_add, show (L 1 - L 0) / 2 + (L 1 - L 0) / 2 = L 1 - L 0 by ring,
    Complex.exp_sub, hL, hL]

-- The two ways around the parameter square give the same value.
private theorem rectangle (p q : Line) (h : ∀ s t, p s ≠ q t) :
    half p (q 0) * half q (p 1) = half q (p 0) * half p (q 1) := by
  let _ := icontract
  let _ : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).locallyPathConnectedSpace
  let f : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun z => p z.1 - q z.2, (p.continuous.comp continuous_fst).sub
      (q.continuous.comp continuous_snd)⟩
  obtain ⟨F, hF⟩ := liftExp f (0, 0) (fun t => sub_ne_zero.mpr (h t.1 t.2))
  have H (s t) : Complex.exp (F (s, t)) = p s - q t := hF (s, t)
  have row (t : unitInterval) :
      half p (q t) = Complex.exp ((F (1,t) - F (0,t)) / 2) := by
    apply read_half p (q t) ⟨fun s => F (s,t), F.continuous.comp
      (continuous_id.prodMk continuous_const)⟩
    exact ⟨1, one_ne_zero, fun s => by simpa using H s t⟩
  have col (s : unitInterval) :
      half q (p s) = Complex.exp ((F (s,1) - F (s,0)) / 2) := by
    apply read_half q (p s) ⟨fun t => F (s,t), F.continuous.comp
      (continuous_const.prodMk continuous_id)⟩
    refine ⟨-1, neg_ne_zero.mpr one_ne_zero, fun t => ?_⟩
    change Complex.exp (F (s,t)) = -1 * (q t - p s)
    rw [H, neg_one_mul, neg_sub]
  rw [row, col, col, row, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

-- Cycle the columns in the two possible directions. The products for
-- the same row have opposite squares. Rectangles on every pair of rows
-- force the products to have equal squares, as there are three rows.
private theorem obstruction (a b : Fin 3 → ℂ) (p : Fin 3 → Fin 3 → Line)
    (start : ∀ i j, p i j 0 = a i) (stop : ∀ i j, p i j 1 = b j)
    (sep : ∀ i j k l, i ≠ k → j ≠ l → ∀ s t, p i j s ≠ p k l t) : False := by
  have avoid (i j l : Fin 3) (h : j ≠ l) (t : unitInterval) : p i j t ≠ b l := by
    obtain ⟨k, hk⟩ := exists_ne i
    have ht := sep i j k l (Ne.symm hk) h t 1
    rwa [stop] at ht
  let P (i k : Fin 3) := half (p i 0) (a k) * half (p i 1) (a k) * half (p i 2) (a k)
  let M (i : Fin 3) := half (p i 0) (b 2) * half (p i 1) (b 0) * half (p i 2) (b 1)
  let N (i : Fin 3) := half (p i 0) (b 1) * half (p i 1) (b 2) * half (p i 2) (b 0)
  have p0 (i k) : P i k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (half_ne _ _) (half_ne _ _)) (half_ne _ _)
  have n0 (i) : N i ≠ 0 :=
    mul_ne_zero (mul_ne_zero (half_ne _ _) (half_ne _ _)) (half_ne _ _)
  have sqr (i) : M i ^ 2 = -(N i ^ 2) := by
    dsimp only [M, N]
    simp only [mul_pow]
    rw [half_sq _ _ (avoid i 0 2 (by decide)), half_sq _ _ (avoid i 1 0 (by decide)),
      half_sq _ _ (avoid i 2 1 (by decide)), half_sq _ _ (avoid i 0 1 (by decide)),
      half_sq _ _ (avoid i 1 2 (by decide)), half_sq _ _ (avoid i 2 0 (by decide))]
    simp only [start, stop, div_mul_div_comm]
    rw [← neg_div]
    congr 1 <;> ring
  have pair (i k : Fin 3) (h : i ≠ k) : P i k * M k = P k i * N i := by
    have recEq (j l : Fin 3) (g : j ≠ l) :
        half (p i j) (a k) * half (p k l) (b j) =
        half (p k l) (a i) * half (p i j) (b l) := by
      have hh := rectangle _ _ (sep i j k l h g)
      rwa [start, stop, start, stop] at hh
    have e := congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (recEq 0 1 (by decide)) (recEq 1 2 (by decide))) (recEq 2 0 (by decide))
    dsimp only [P, M, N]
    refine Eq.trans ?_ (e.trans ?_) <;> ac_rfl
  have swap (i k : Fin 3) (h : i ≠ k) : M i * M k = N i * N k := by
    apply mul_left_cancel₀ (p0 i k)
    calc
      _ = P i k * M k * M i := by ring
      _ = P k i * N i * M i := by rw [pair i k h]
      _ = P k i * M i * N i := by ring
      _ = P i k * N k * N i := by rw [pair k i h.symm]
      _ = _ := by ring
  have same : M 1 ^ 2 = N 1 ^ 2 := by
    apply mul_right_cancel₀ (mul_ne_zero (n0 0) (n0 2))
    calc
      _ = M 1 ^ 2 * (M 0 * M 2) := by rw [swap 0 2 (by decide)]
      _ = (M 0 * M 1) * (M 1 * M 2) := by ring
      _ = _ := by rw [swap 0 1 (by decide), swap 1 2 (by decide)]; ring
  apply pow_ne_zero 2 (n0 1)
  linear_combination (sqr 1 - same) / 2

variable {V : Type} {G : SimpleGraph V}

private abbrev Pt := ℝ × ℝ

-- Keep only the endpoints and open arcs belonging to a given set of vertices.
private def region (G : SimpleGraph V) (pos : V → Pt)
    (arc : G.edgeSet → C(unitInterval, Pt)) (D : Set V) : Set Pt :=
  {z | (∃ x ∈ D, pos x = z) ∨
    ∃ (e : G.edgeSet) (x y : V), e.1 = s(x,y) ∧ x ∈ D ∧ y ∈ D ∧
      ∃ t : unitInterval, (t : ℝ) ∈ Set.Ioo 0 1 ∧ arc e t = z}

private theorem regions_disjoint (pos : V → Pt)
    (arc : G.edgeSet → C(unitInterval, Pt)) (inj : Function.Injective pos)
    (avoid : ∀ e (t : unitInterval), (t : ℝ) ∈ Set.Ioo 0 1 → ∀ x, arc e t ≠ pos x)
    (apart : ∀ e f, e ≠ f → ∀ t u : unitInterval,
      (t : ℝ) ∈ Set.Ioo 0 1 → (u : ℝ) ∈ Set.Ioo 0 1 → arc e t ≠ arc f u)
    (D E : Set V) (d : Disjoint D E) :
    Disjoint (region G pos arc D) (region G pos arc E) := by
  apply Set.disjoint_left.mpr
  intro z hD hE
  have no := Set.disjoint_left.mp d
  rcases hD with ⟨x, hx, rfl⟩ | ⟨e, x, y, he, hx, _, t, ht, rfl⟩
  · rcases hE with ⟨y, hy, h⟩ | ⟨f, _, _, _, _, _, u, hu, h⟩
    · exact no hx (inj h ▸ hy)
    · exact avoid f u hu x h
  · rcases hE with ⟨v, _, h⟩ | ⟨f, a, b, hf, ha, hb, u, hu, h⟩
    · exact avoid e t ht v h.symm
    have hne : e ≠ f := by
      rintro rfl
      have hxy := Sym2.eq_iff.mp (he.symm.trans hf)
      rcases hxy with hxy | hxy
      · exact no hx (hxy.1.symm ▸ ha)
      · exact no hx (hxy.1.symm ▸ hb)
    exact apart e f hne t u ht hu h.symm

private theorem one_path (pos : V → Pt)
    (arc : G.edgeSet → C(unitInterval, Pt))
    (ends : ∀ e, Sym2.map pos e.1 = s(arc e 0, arc e 1)) (D : Set V)
    {x y : V} (hx : x ∈ D) (hy : y ∈ D) (h : G.Adj x y) :
    ∃ p : Path (pos x) (pos y), Set.range p ⊆ region G pos arc D := by
  let e : G.edgeSet := ⟨s(x,y), h⟩
  have hxy : s(pos x, pos y) = s(arc e 0, arc e 1) := ends e
  have sub : Set.range (arc e) ⊆ region G pos arc D := by
    rintro _ ⟨t, rfl⟩
    rcases lt_or_eq_of_le t.2.1 with h0 | h0
    · rcases lt_or_eq_of_le t.2.2 with h1 | h1
      · exact Or.inr ⟨e, x, y, rfl, hx, hy, t, ⟨h0, h1⟩, rfl⟩
      · have ht : t = 1 := Subtype.ext h1
        rw [ht]
        rcases Sym2.eq_iff.mp hxy with a | a
        · exact Or.inl ⟨y, hy, a.2⟩
        · exact Or.inl ⟨x, hx, a.1⟩
    · have ht : t = 0 := Subtype.ext h0.symm
      rw [ht]
      rcases Sym2.eq_iff.mp hxy with a | a
      · exact Or.inl ⟨x, hx, a.1⟩
      · exact Or.inl ⟨y, hy, a.2⟩
  rcases Sym2.eq_iff.mp hxy with a | a
  · exact ⟨⟨arc e, a.1.symm, a.2.symm⟩, sub⟩
  · let q : Path (pos y) (pos x) := ⟨arc e, a.2.symm, a.1.symm⟩
    exact ⟨q.symm, by rw [Path.symm_range]; exact sub⟩

private theorem joined_path (pos : V → Pt)
    (arc : G.edgeSet → C(unitInterval, Pt))
    (ends : ∀ e, Sym2.map pos e.1 = s(arc e 0, arc e 1)) (D : Set V)
    {x y : V} (h : Relation.TransGen (fun v w => v ∈ D ∧ w ∈ D ∧ G.Adj v w) x y) :
    ∃ p : Path (pos x) (pos y), Set.range p ⊆ region G pos arc D := by
  induction h with
  | single h => exact one_path pos arc ends D h.1 h.2.1 h.2.2
  | tail _ h ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := one_path pos arc ends D h.1 h.2.1 h.2.2
    exact ⟨p.trans q, by rw [Path.trans_range]; exact Set.union_subset hp hq⟩

open OMA.S_opg_partitioning_planar_digraphs

private theorem forces_crossing (hplan : IsPlanar G) (a b : Fin 3 → V)
    (D : Fin 3 → Fin 3 → Set V)
    (walk : ∀ i j, Relation.TransGen
      (fun x y => x ∈ D i j ∧ y ∈ D i j ∧ G.Adj x y) (a i) (b j))
    (free : ∀ i j k l, i ≠ k → j ≠ l → Disjoint (D i j) (D k l)) : False := by
  obtain ⟨pos, arc, inj, _, ends, avoid, apart⟩ := hplan
  choose q hq using fun i j => joined_path pos arc ends (D i j) (walk i j)
  let c := Complex.equivRealProdCLM.symm
  let p (i j : Fin 3) : Line :=
    ⟨fun t => c (q i j t), c.continuous.comp (q i j).continuous⟩
  apply obstruction (fun i => c (pos (a i))) (fun j => c (pos (b j))) p
  · exact fun i j => congrArg c (q i j).source
  · exact fun i j => congrArg c (q i j).target
  · intro i j k l ik jl s t h
    have he : q i j s = q k l t := c.injective h
    exact Set.disjoint_left.mp (regions_disjoint pos arc inj avoid apart _ _
      (free i j k l ik jl)) (hq i j ⟨s, he⟩) (hq k l ⟨t, rfl⟩)

end
end PlaneTest


theorem OMA.solution : OMA.R_opg_partitioning_planar_digraphs_R1_H4_R1_H1_R1_H1_R1.H1 := by
  classical
  intro V _ G small hor hp hn S hs hout hin
  by_contra no
  have trans (x y z) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
      (e : G.Adj x y) (f : G.Adj y z) (g : G.Adj x z) : False :=
    no ⟨x, hx, y, hy, z, hz, e, f, g⟩
  let U := SimpleGraph.fromRel G.Adj
  let r (x y : V) := x ∈ S ∧ y ∈ S ∧ U.Adj x y
  have sym (x y) (h : r x y) : r y x := ⟨h.2.1, h.1, h.2.2.symm⟩
  have irr (x) (h : r x x) : False := U.loopless.irrefl x h.2.2
  have nt (x y z) (e : r x y) (f : r y z) (g : r x z) : False := by
    have hx := e.1
    have hy := f.1
    have hz := g.2.1
    rcases (SimpleGraph.fromRel_adj _ _ _).mp e.2.2 with ⟨_, e | e⟩ <;>
      rcases (SimpleGraph.fromRel_adj _ _ _).mp f.2.2 with ⟨_, f | f⟩ <;>
      rcases (SimpleGraph.fromRel_adj _ _ _).mp g.2.2 with ⟨_, g | g⟩
    · exact trans x y z hx hy hz e f g
    · exact hn x y z ⟨e, f, g⟩
    · exact trans x z y hx hz hy g f e
    · exact trans z x y hz hx hy g e f
    · exact trans y x z hy hx hz e g f
    · exact trans y z x hy hz hx f g e
    · exact hn y x z ⟨e, g, f⟩
    · exact trans z y x hz hy hx f e g
  have neq (x y) (h : G.Adj x y) : x ≠ y := by
    rintro rfl
    exact hor _ _ h h
  have deg (x) (hx : x ∈ S) : 4 ≤ (S ∩ {y | r x y}).ncard := by
    obtain ⟨y, hy, z, hz, yz, ey, ez⟩ := hout x hx
    obtain ⟨c, hc, d, hd, cd, ec, ed⟩ := hin x hx
    have diff (u v) (s : G.Adj x u) (t : G.Adj v x) : u ≠ v := by
      rintro rfl
      exact hor _ _ s t
    have sub : ({y,z,c,d} : Set V) ⊆ S ∩ {w | r x w} := by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact ⟨hy, hx, hy, neq _ _ ey, Or.inl ey⟩
      · exact ⟨hz, hx, hz, neq _ _ ez, Or.inl ez⟩
      · exact ⟨hc, hx, hc, (neq _ _ ec).symm, Or.inr ec⟩
      · exact ⟨hd, hx, hd, (neq _ _ ed).symm, Or.inr ed⟩
    have card : ({y,z,c,d} : Set V).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by simp [yz, diff _ _ ey ec, diff _ _ ey ed]),
        Set.ncard_insert_of_notMem (by simp [diff _ _ ez ec, diff _ _ ez ed]),
        Set.ncard_insert_of_notMem (by simpa using cd), Set.ncard_singleton]
    exact card ▸ Set.ncard_mono sub
  obtain ⟨a, b, D, walk, free⟩ := ThreePaths.routes r sym irr nt small S hs deg
  apply PlaneTest.forces_crossing hp a b D _ free
  intro i j
  exact Relation.TransGen.mono (fun _ _ h => ⟨h.1, h.2.1, h.2.2.2.2⟩) _ _ (walk i j)
