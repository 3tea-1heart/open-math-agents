import OMAStatements.S_bipartite_planar_graph_maximum_queue_number

namespace OMA.S_bipartite_planar_graph_maximum_queue_number

-- 将小的一侧分成两组，分别排在其余顶点之前、之后。同一队列在每组中
-- 至多对应一个顶点，因此同组的边共端点，异组的边也不可能嵌套。
private theorem layout_of_small_side (V : Type) [Fintype V] (G : SimpleGraph V)
    (S T : Set V) (k : ℕ) (hb : G.IsBipartiteWith S T) (hs : S.ncard ≤ 2 * k) :
    HasQueueLayout G k := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := S) (β := Fin (2 * k)) (by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
      exact hs)
  let N := Fintype.card V
  let mid := Fintype.equivFin V
  let p : V → ℕ := fun v =>
    if h : v ∈ S then
      let i := (e ⟨v, h⟩).val
      if i < k then i else N + i
    else k + (mid v).val
  let tag : V → ℕ := fun v =>
    if h : v ∈ S then
      let i := (e ⟨v, h⟩).val
      if i < k then i else i - k
    else 0
  let q : Sym2 V → ℕ := Sym2.lift ⟨fun a b => tag a + tag b, fun _ _ => Nat.add_comm _ _⟩
  have inside (v : V) (hv : v ∈ S) :
      tag v < k ∧ (p v = tag v ∨ p v = k + N + tag v) := by
    have hi := (e ⟨v, hv⟩).isLt
    simp only [p, tag, dif_pos hv]
    split <;> omega
  have outside (v : V) (hv : v ∉ S) :
      tag v = 0 ∧ k ≤ p v ∧ p v < k + N := by
    have hi : (mid v).val < N := (mid v).isLt
    simp [p, tag, hv, hi]
  have shape (a b : V) (h : G.Adj a b) :
      q s(a, b) < k ∧
      ((p a = q s(a, b) ∨ p a = k + N + q s(a, b)) ∧ k ≤ p b ∧ p b < k + N ∨
       (p b = q s(a, b) ∨ p b = k + N + q s(a, b)) ∧ k ≤ p a ∧ p a < k + N) := by
    rcases hb.mem_of_adj h with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
    · have hx := inside a ha
      have hy := outside b (Set.disjoint_right.mp hb.disjoint hb')
      simp only [q, Sym2.lift_mk, hy.1, add_zero]
      exact ⟨hx.1, Or.inl ⟨hx.2, hy.2⟩⟩
    · have hx := outside a (Set.disjoint_right.mp hb.disjoint ha)
      have hy := inside b hb'
      simp only [q, Sym2.lift_mk, hx.1, zero_add]
      exact ⟨hy.1, Or.inr ⟨hy.2, hx.2⟩⟩
  refine ⟨p, q, ?_, fun a b h => (shape a b h).1, ?_⟩
  · intro a b hab
    by_cases ha : a ∈ S <;> by_cases hb' : b ∈ S
    · suffices (⟨a, ha⟩ : S) = ⟨b, hb'⟩ from congrArg Subtype.val this
      apply e.injective
      apply Fin.ext
      simp only [p, dif_pos ha, dif_pos hb'] at hab
      split_ifs at hab <;> omega
    · have := inside a ha
      have := outside b hb'
      omega
    · have := outside a ha
      have := inside b hb'
      omega
    · apply mid.injective
      apply Fin.ext
      simpa only [p, dif_neg ha, dif_neg hb', Nat.add_right_inj] using hab
  · intro a b c d had hbc hab hbc' hcd heq
    have outer := shape a d had
    have inner := shape b c hbc
    omega

private theorem bundle_bipartite (n : ℕ) :
    (triangleBundle n).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  constructor
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, h⟩
    cases h
  · rintro (a | a) (b | b) h
    · exact False.elim h
    · exact Or.inl ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    · exact Or.inr ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    · exact False.elim h

private theorem sort_three (r : Fin 3 → ℕ) (h : Function.Injective r) :
    ∃ i j l, r i < r j ∧ r j < r l := by
  have h01 : r 0 ≠ r 1 := h.ne (by decide)
  have h02 : r 0 ≠ r 2 := h.ne (by decide)
  have h12 : r 1 ≠ r 2 := h.ne (by decide)
  rcases lt_or_gt_of_ne h01 with h₁ | h₁
  · rcases lt_or_gt_of_ne h12 with h₂ | h₂
    · exact ⟨0, 1, 2, h₁, h₂⟩
    · rcases lt_or_gt_of_ne h02 with h₃ | h₃
      · exact ⟨0, 2, 1, h₃, h₂⟩
      · exact ⟨2, 0, 1, h₃, h₁⟩
  · rcases lt_or_gt_of_ne h02 with h₂ | h₂
    · exact ⟨1, 0, 2, h₁, h₂⟩
    · rcases lt_or_gt_of_ne h12 with h₃ | h₃
      · exact ⟨1, 2, 0, h₃, h₂⟩
      · exact ⟨2, 1, 0, h₃, h₁⟩

-- 在无嵌套的顺序中，三个公共邻点的中位点必位于两端点之间。
private theorem middle_neighbor {V : Type} {G : SimpleGraph V}
    (p : V → ℕ) (hp : Function.Injective p)
    (free : ∀ a b c d, G.Adj a d → G.Adj b c →
      p a < p b → p b < p c → p c < p d → False)
    (a b : V) (hab : p a < p b) (x : Fin 3 → V) (hx : Function.Injective x)
    (ha : ∀ i, G.Adj a (x i)) (hb : ∀ i, G.Adj b (x i)) :
    ∃ v, G.Adj a v ∧ G.Adj b v ∧ p a < p v ∧ p v < p b := by
  obtain ⟨i, j, l, hij, hjl⟩ := sort_three (p ∘ x) (hp.comp hx)
  refine ⟨x j, ha j, hb j, ?_, ?_⟩
  · rcases lt_or_gt_of_ne (hp.ne (ha j).ne) with h | h
    · exact h
    · exact (free _ _ _ _ (hb i).symm (ha j).symm hij h hab).elim
  · rcases lt_or_gt_of_ne (hp.ne (hb j).ne) with h | h
    · exact (free _ _ _ _ (ha l) (hb j) hab h hjl).elim
    · exact h

private theorem bundle_needs_two (n k : ℕ) (hn : 3 ≤ n)
    (h : HasQueueLayout (triangleBundle n) k) : 2 ≤ k := by
  by_contra hk
  obtain ⟨p, q, hp, bound, proper⟩ := h
  have free : ∀ a b c d, (triangleBundle n).Adj a d → (triangleBundle n).Adj b c →
      p a < p b → p b < p c → p c < p d → False := by
    intro a b c d ad bc ab bc' cd
    apply proper a b c d ad bc ab bc' cd
    have := bound a d ad
    have := bound b c bc
    omega
  obtain ⟨i, j, l, hij, hjl⟩ := sort_three (p ∘ Sum.inl) (hp.comp Sum.inl_injective)
  change p (.inl i) < p (.inl j) at hij
  change p (.inl j) < p (.inl l) at hjl
  have ij : i ≠ j := fun e => hij.ne (by rw [e])
  have jl : j ≠ l := fun e => hjl.ne (by rw [e])
  have il : i ≠ l := fun e => (hij.trans hjl).ne (by rw [e])
  let x := fun (r t : Fin 3) => (Sum.inr (r, Fin.castLE hn t) : Fin 3 ⊕ (Fin 3 × Fin n))
  have inj (r) : Function.Injective (x r) := by
    intro a b h
    have h' := congrArg Prod.snd (Sum.inr.inj h)
    exact Fin.ext (congrArg (@Fin.val n) h')
  have between := middle_neighbor p hp free
  obtain ⟨u, iu, ju, hiu, huj⟩ := between _ _ hij (x l) (inj l) (fun _ => il) (fun _ => jl)
  obtain ⟨v, jv, lv, hjv, hvl⟩ := between _ _ hjl (x i) (inj i) (fun _ => ij.symm) (fun _ => il.symm)
  obtain ⟨w, iw, lw, hiw, hwl⟩ :=
    between _ _ (hij.trans hjl) (x j) (inj j) (fun _ => ij) (fun _ => jl.symm)
  -- 外侧两顶点的公共邻点落在中间顶点的任一侧都会迫使两条边嵌套。
  rcases lt_trichotomy (p w) (p (.inl j)) with hw | hw | hw
  · exact free _ _ _ _ lw.symm jv hw hjv hvl
  · have he := hp hw
    rw [he] at iw
    exact iw
  · exact free _ _ _ _ iw ju.symm hiu huj hw

private theorem bundle_layout (n k : ℕ) (hk : 2 ≤ k) :
    HasQueueLayout (triangleBundle n) k := by
  apply layout_of_small_side _ _ _ _ k (bundle_bipartite n)
  rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

-- 三个主顶点放在横轴的 0,2,4 处。两组短路画在上半平面，
-- 跨越中点的长路画在下半平面，三组路的折点分别竖直排列。
private def hubX (i : Fin 3) : ℝ := 2 * (i.val : ℝ)

private def tipX (j : Fin 3) : ℝ := 3 - (j.val : ℝ)

private def tipY {n : ℕ} (j : Fin 3) (t : Fin n) : ℝ :=
  if j.val = 1 then -((t.val : ℝ) + 1) else (t.val : ℝ) + 1

private def draw {n : ℕ} : Fin 3 ⊕ (Fin 3 × Fin n) → ℝ × ℝ
  | .inl i => (hubX i, 0)
  | .inr (j, t) => (tipX j, tipY j t)

private theorem height_ne {n : ℕ} (j : Fin 3) (t : Fin n) : tipY j t ≠ 0 := by
  unfold tipY
  split
  · rw [neg_ne_zero]
    positivity
  · positivity

private theorem height_inj {n : ℕ} (j : Fin 3) :
    Function.Injective (@tipY n j) := by
  intro t u h
  unfold tipY at h
  split at h <;> simp only [neg_inj, add_left_inj] at h <;> exact Fin.ext (by exact_mod_cast h)

private theorem draw_inj (n : ℕ) : Function.Injective (@draw n) := by
  rintro (i | ⟨j, t⟩) (l | ⟨m, u⟩) h
  · have hx : hubX i = hubX l := congrArg Prod.fst h
    simp [hubX] at hx
    exact congrArg Sum.inl (Fin.ext hx)
  · exact (height_ne m u (congrArg Prod.snd h.symm)).elim
  · exact (height_ne j t (congrArg Prod.snd h)).elim
  · have hx : tipX j = tipX m := congrArg Prod.fst h
    simp [tipX] at hx
    have he : j = m := Fin.ext hx
    subst m
    rw [height_inj j (show tipY j t = tipY j u from congrArg Prod.snd h)]

-- 边内一点的纵坐标符号和横坐标所在区间唯一确定主顶点与路组。
private noncomputable def region (z : ℝ × ℝ) : Fin 3 × Fin 3 :=
  if z.2 < 0 then
    if z.1 < 2 then (0, 1) else (2, 1)
  else if z.1 < 1 then (0, 2)
  else if z.1 < 2 then (1, 2)
  else if z.1 < 3 then (1, 0)
  else (2, 0)

private theorem edge_region {n : ℕ} {i j : Fin 3} {t : Fin n} (h : i ≠ j)
    {z : ℝ × ℝ} (hz : z ∈ openSegment ℝ (hubX i, (0 : ℝ)) (tipX j, tipY j t)) :
    z.2 ≠ 0 ∧ z.1 ≠ tipX j ∧ region z = (i, j) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have ht : 0 < b * ((t.val : ℝ) + 1) := by positivity
  fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
  all_goals
    norm_num [hubX, tipX, tipY, region, mul_neg, ht.ne', ht, not_lt.mpr ht.le]
    split_ifs <;> grind

private theorem tip_region {n : ℕ} (j : Fin 3) (t : Fin n) :
    (region (tipX j, tipY j t)).2 = j := by
  have ht : 0 < (t.val : ℝ) + 1 := by positivity
  have hp : (-1 : ℝ) < (t.val : ℝ) := by linarith
  fin_cases j <;> norm_num [tipX, tipY, region, ht, not_lt.mpr ht.le, hp] <;> rfl

-- 同一组中，由横坐标可恢复线段参数，再由纵坐标恢复折点高度。
private theorem ray_unique {x y u v : ℝ} (hxy : x ≠ y) {z : ℝ × ℝ}
    (hz : z ∈ openSegment ℝ (x, (0 : ℝ)) (y, u))
    (hw : z ∈ openSegment ℝ (x, (0 : ℝ)) (y, v)) : u = v := by
  obtain ⟨a, b, _, hb, hab, rfl⟩ := hz
  obtain ⟨c, d, _, _, hcd, he⟩ := hw
  have ex : c * x + d * y = a * x + b * y := congrArg Prod.fst he
  have ey : c * 0 + d * v = a * 0 + b * u := congrArg Prod.snd he
  have heq : (d - b) * (y - x) = 0 := by
    linear_combination ex + x * hab - x * hcd
  have hdb := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (sub_ne_zero.mpr hxy.symm))
  subst d
  simp only [mul_zero, zero_add] at ey
  exact mul_left_cancel₀ hb.ne' ey.symm

private theorem orient {n : ℕ} {a b} (h : (triangleBundle n).Adj a b) :
    ∃ (i j : Fin 3) (t : Fin n), i ≠ j ∧ s(a, b) = s(Sum.inl i, Sum.inr (j, t)) ∧
      openSegment ℝ (draw a) (draw b) = openSegment ℝ (hubX i, (0 : ℝ)) (tipX j, tipY j t) := by
  rcases a with i | ⟨j, t⟩ <;> rcases b with l | ⟨m, u⟩
  · exact False.elim h
  · exact ⟨i, m, u, h, rfl, rfl⟩
  · exact ⟨l, j, t, h, Sym2.eq_swap, openSegment_symm ℝ _ _⟩
  · exact False.elim h

private theorem bundle_plane (n : ℕ) : HasPlaneDrawing (triangleBundle n) := by
  refine ⟨draw, draw_inj n, ?_, ?_⟩
  · intro a b hab v hv
    obtain ⟨i, j, t, hij, _, hs⟩ := orient hab
    rw [hs] at hv
    obtain ⟨hy, hx, hr⟩ := edge_region hij hv
    rcases v with l | ⟨m, u⟩
    · exact hy rfl
    · have e : m = j := (tip_region m u).symm.trans (congrArg Prod.snd hr)
      subst m
      exact hx rfl
  · intro a b c d hab hcd z hz hw
    obtain ⟨i, j, t, hij, he, hs⟩ := orient hab
    obtain ⟨l, m, u, hlm, hf, hr⟩ := orient hcd
    rw [hs] at hz
    rw [hr] at hw
    have same : (i, j) = (l, m) :=
      (edge_region hij hz).2.2.symm.trans (edge_region hlm hw).2.2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    have hxy : hubX i ≠ tipX j := by
      fin_cases i <;> fin_cases j <;> norm_num [hubX, tipX]
      exact hij rfl
    have htu : t = u := height_inj j (ray_unique hxy hz hw)
    rw [he, hf, htu]

end OMA.S_bipartite_planar_graph_maximum_queue_number

open OMA.S_bipartite_planar_graph_maximum_queue_number

theorem OMA.solution : type_of% @OMA.S_bipartite_planar_graph_maximum_queue_number.main := by
  refine ⟨layout_of_small_side, ?_⟩
  intro n hn
  exact ⟨bundle_bipartite n, bundle_plane n, fun k =>
    ⟨bundle_needs_two n k hn, bundle_layout n k⟩⟩
