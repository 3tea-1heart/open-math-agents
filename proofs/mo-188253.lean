import OMAStatements.S_mo_188253

/-!
对每个根附近的网格点，用短向量恢复一个整系数关系。归一化后得到
该根在 ℚ 上的最小多项式，故只需计算不同标签的个数。

* `Relations` 和 `Grid` 证明恢复条件、网格覆盖及剪枝后的规模界。
* `Reduction` 给出格基约化及中间有理数的位数界。
* `Output`、`Editor` 与 `Stack` 逐层把算法编译成题设的单带机器。
  `Stack.algorithm` 组合各步并给出统一的多项式时间界。
-/

namespace OMA.S_mo_188253

theorem rankFormula_proof : RankFormula := by
  intro r s block h
  have hi : LinearIndependent ℚ (indicator block) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    obtain ⟨i, hi⟩ := h j
    simpa [Finset.sum_apply, indicator, hi, mul_ite] using congrFun ha i
  rw [finrank_span_eq_card hi, Fintype.card_fin]

open Polynomial UniqueFactorizationMonoid

private def bits (a : ℤ) : List (Fin 4) :=
  (Nat.digits 2 a.natAbs).map fun d => ⟨d % 4, Nat.mod_lt _ (by decide)⟩

private def fieldWord (a : ℤ) : List (Fin 4) :=
  (if a < 0 then 1 else 0) :: (bits a ++ [2])

private theorem bits_lt (a : ℤ) {d : Fin 4} (hd : d ∈ bits a) : d.val < 2 := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
  have h := Nat.digits_lt_base (by decide : 1 < 2) hb
  change b % 4 < 2
  omega

theorem word_no_blank (f : ℤ[X]) : (3 : Fin 4) ∉ word f := by
  intro h
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
  change (3 : Fin 4) ∈ fieldWord (f.coeff i) at hi
  have hn : (3 : Fin 4) ∉ bits (f.coeff i) :=
    fun hm => (by decide : ¬(3 : Fin 4).val < 2) (bits_lt _ hm)
  unfold fieldWord at hi
  split at hi <;> simp_all

theorem factorCount_le_natDegree (f : ℤ[X]) (hf : f.Monic) : factorCount f ≤ f.natDegree := by
  have h (l : Multiset ℚ[X]) (hi : ∀ p ∈ l, Irreducible p) :
      l.card ≤ (l.map natDegree).sum := by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons a l ih =>
      have ha := (hi a (by simp)).natDegree_pos
      have hl := ih (fun b hb => hi b (Multiset.mem_cons_of_mem hb))
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
      omega
  have hp := prod_normalizedFactors (hf.map (Int.castRingHom ℚ)).ne_zero
  have hd := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hp)
  rw [natDegree_multiset_prod _ (zero_notMem_normalizedFactors _), hf.natDegree_map] at hd
  exact (Multiset.toFinset_card_le _).trans
    ((h _ (fun p hp => irreducible_of_normalized_factor p hp)).trans hd.le)

theorem factorCount_lt_length (f : ℤ[X]) (hf : f.Monic) : factorCount f < (word f).length := by
  have h (l : List ℕ) : l.length ≤ (l.flatMap (fieldWord ∘ f.coeff)).length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.length_cons, List.flatMap_cons, List.length_append]
      have ha : 0 < ((fieldWord ∘ f.coeff) a).length := by simp [fieldWord]
      omega
  have hl := h (List.range (f.natDegree + 1))
  rw [List.length_range] at hl
  exact lt_of_lt_of_le (Nat.lt_succ_of_le (factorCount_le_natDegree f hf)) hl

abbrev Table (q : ℕ) := Fin q → Fin 4 → Option (Fin q × Fin 4 × Bool)

namespace Output

/-- 从 x 开始是列表 l，紧接着是空白符。 -/
def Written (u : ℤ → Fin 4) (x : ℤ) : List (Fin 4) → Prop
  | [] => u x = 3
  | a :: l => u x = a ∧ Written u (x + 1) l

private theorem written_update {u : ℤ → Fin 4} {x y : ℤ} {l : List (Fin 4)}
    (h : Written u x l) (hy : y < x) (b : Fin 4) :
    Written (Function.update u y b) x l := by
  induction l generalizing x with
  | nil => simpa only [Written, Function.update_of_ne hy.ne'] using h
  | cons a l ih =>
    exact ⟨by rw [Function.update_of_ne hy.ne']; exact h.1, ih h.2 (by omega)⟩

private inductive Phase
  | reading | seek | placing | finish | stop
  deriving DecidableEq

open Phase

private instance : Fintype Phase where
  elems := {reading, seek, placing, finish, stop}
  complete a := by cases a <;> simp

variable {p q : ℕ} (T : Table p) (e : Fin p ⊕ Phase ≃ Fin q)

/-- 将所有分隔符向左压紧。读到末尾时向左找到最后一个分隔符，再右移一步。 -/
private def joined : Table q := fun s a =>
  match e.symm s with
  | .inl i =>
    match T i a with
    | some (j, b, d) => some (e (.inl j), b, d)
    | none => some (e (.inr reading), 3, true)
  | .inr reading =>
    if a = 3 then some (e (.inr finish), a, false)
    else if a = 2 then some (e (.inr seek), 0, false)
    else some (e (.inr reading), a, true)
  | .inr seek =>
    if a.val < 2 then some (e (.inr seek), a, false)
    else some (e (.inr placing), a, true)
  | .inr placing => some (e (.inr reading), 2, true)
  | .inr finish =>
    if a.val < 2 then some (e (.inr finish), a, false)
    else some (e (.inr stop), a, true)
  | .inr stop => none

private def atPos (s : Phase) (x : ℤ) (u : ℤ → Fin 4) : Config q :=
  ⟨e (.inr s), x, u⟩

private def Gap (u : ℤ → Fin 4) (z : ℤ) (d : ℕ) : Prop :=
  ∀ x : ℤ, z ≤ x → x < z + d → (u x).val < 2

private theorem left_run (s : Phase) (hs : s = seek ∨ s = finish)
    (u : ℤ → Fin 4) (z : ℤ) (d : ℕ) (hg : Gap u z d) :
    (step (joined T e))^[d] (atPos e s (z + d - 1) u) = atPos e s (z - 1) u := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    have hb := hg (z + d) (by omega) (by omega)
    have hs' : step (joined T e) (atPos e s (z + (d : ℤ)) u) =
        atPos e s (z + d - 1) u := by
      rcases hs with rfl | rfl <;>
        simp [atPos, step, joined, hb, Function.update_eq_self, sub_eq_add_neg]
    rw [show z + ((d + 1 : ℕ) : ℤ) - 1 = z + d by omega, hs']
    exact ih (fun x hx h => hg x hx (by omega))

private theorem read_bit (u : ℤ → Fin 4) (x : ℤ) (h : (u x).val < 2) :
    step (joined T e) (atPos e reading x u) = atPos e reading (x + 1) u := by
  have h3 : u x ≠ 3 := by omega
  have h2 : u x ≠ 2 := by omega
  simp [atPos, step, joined, h3, h2, Function.update_eq_self]

private theorem right_run (u : ℤ → Fin 4) (z : ℤ) (d : ℕ) (hg : Gap u z d) :
    (step (joined T e))^[d] (atPos e reading z u) = atPos e reading (z + d) u := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih (fun x hx h => hg x hx (by omega)),
      read_bit T e u _ (hg _ (by omega) (by omega))]
    congr 1
    omega

private theorem move_mark (u : ℤ → Fin 4) (z : ℤ) (d : ℕ) (hg : Gap u z d)
    (hz : ¬ (u (z-1)).val < 2) (ha : u (z+d) = 2) :
    let v := Function.update (Function.update u (z+d) 0) z 2
    (step (joined T e))^[d + (1 + (1 + (d + 1)))] (atPos e reading (z+d) u) =
      atPos e reading (z + 1 + d) v ∧ Gap v (z+1) d ∧ v z = 2 := by
  let w := Function.update u (z+d) 0
  let v := Function.update w z 2
  have h1 : step (joined T e) (atPos e reading (z+d) u) = atPos e seek (z+d-1) w := by
    simp [atPos, step, joined, ha, w, sub_eq_add_neg]
  have hw : Gap w z d := by
    intro x hx hxd
    unfold w
    rw [Function.update_of_ne hxd.ne]
    exact hg x hx hxd
  have hwz : ¬ (w (z-1)).val < 2 := by
    unfold w
    rw [Function.update_of_ne (by omega : z-1 ≠ z+d)]
    exact hz
  have h2 : step (joined T e) (atPos e seek (z-1) w) = atPos e placing z w := by
    simp [atPos, step, joined, hwz, Function.update_eq_self]
  have h3 : step (joined T e) (atPos e placing z w) = atPos e reading (z+1) v := by
    simp [atPos, step, joined, v]
  have hv : Gap v (z+1) d := by
    intro x hx hxd
    unfold v
    rw [Function.update_of_ne (by omega : x ≠ z)]
    by_cases he : x = z + d
    · simp [he, w]
    · exact hw x (by omega) (by omega)
  refine ⟨?_, hv, by simp⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
      Function.iterate_succ_apply _ d, h1, left_run T e seek (.inl rfl) w z d hw,
      Function.iterate_one, h2, h3]
  exact right_run T e v (z+1) d hv

private theorem finish_run (u : ℤ → Fin 4) (z : ℤ) (d : ℕ) (hg : Gap u z d)
    (hz : ¬ (u (z-1)).val < 2) (ha : u (z+d) = 3) :
    (step (joined T e))^[d+2] (atPos e reading (z+d) u) = atPos e stop z u := by
  have h1 : step (joined T e) (atPos e reading (z+d) u) = atPos e finish (z+d-1) u := by
    simp [atPos, step, joined, ha, sub_eq_add_neg]
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply',
    left_run T e finish (.inr rfl) u z d hg]
  simp [atPos, step, joined, hz, Function.update_eq_self]

private theorem count_marks (N : ℕ) (l : List (Fin 4)) (hnb : (3 : Fin 4) ∉ l)
    (u : ℤ → Fin 4) (z : ℤ) (d : ℕ) (hg : Gap u z d)
    (hz : ¬ (u (z-1)).val < 2) (hl : Written u (z+d) l) (hb : d + l.length ≤ N) :
    ∃ (t : ℕ) (v : ℤ → Fin 4), t ≤ (l.length+1) * (2*N+3) ∧
      (step (joined T e))^[t] (atPos e reading (z+d) u) =
        atPos e stop (z + (l.count 2 : ℤ)) v := by
  induction l generalizing u z d with
  | nil =>
    refine ⟨d+2, u, ?_, ?_⟩
    · simp only [List.length_nil, zero_add, one_mul]; simp at hb; omega
    · simpa using finish_run T e u z d hg hz hl
  | cons a l ih =>
    rw [List.length_cons] at hb ⊢
    have ha := hl.1
    have ht := hl.2
    have hnl : (3 : Fin 4) ∉ l := fun h => hnb (List.mem_cons_of_mem _ h)
    by_cases h : a = 2
    · subst h
      obtain ⟨hmove, hgap, hv⟩ := move_mark T e u z d hg hz ha
      let v := Function.update (Function.update u (z+d) 0) z 2
      have hbound : ¬ (v (z+1-1)).val < 2 := by simp [v]
      have hw : Written v (z + 1 + d) l := by
        rw [show z+1+d = z+d+1 by omega]
        exact written_update (written_update ht (by omega) 0) (by omega) 2
      obtain ⟨t, v', htime, he⟩ := ih hnl v (z+1) d hgap hbound hw (by omega)
      refine ⟨t + (d + (1 + (1 + (d + 1)))), v', ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · rw [Function.iterate_add_apply, hmove, he, List.count_cons_self]
        congr 1
        omega
    · have h3 : a ≠ 3 := fun h => hnb (by simp [h])
      have hbit : (u (z+d)).val < 2 := by rw [ha]; omega
      have hgap : Gap u z (d+1) := by
        intro x hx hy
        by_cases hxd : x = z+d
        · exact hxd.symm ▸ hbit
        · exact hg x hx (by omega)
      have hw : Written u (z + ((d+1 : ℕ) : ℤ)) l := by
        rw [show z + ((d+1 : ℕ) : ℤ) = z+d+1 by omega]; exact ht
      obtain ⟨t, v', htime, he⟩ := ih hnl u z (d+1) hgap hz hw (by omega)
      refine ⟨t+1, v', ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · rw [Function.iterate_succ_apply, read_bit T e _ _ hbit]
        simpa [List.count_cons, h, Ne.symm h, add_assoc] using he

private def embed (c : Config p) : Config q := ⟨e (.inl c.state), c.head, c.tape⟩

private theorem simulate (c : Config p) (t : ℕ) :
    ∃ r ≤ t, (step (joined T e))^[r] (embed e c) = embed e ((step T)^[t] c) := by
  induction t with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ t ih =>
    obtain ⟨r, hr, he⟩ := ih
    rw [Function.iterate_succ_apply']
    generalize (step T)^[t] c = b at *
    cases h : T b.state (b.tape b.head) with
    | none => exact ⟨r, by omega, by simpa only [step, h] using he⟩
    | some s =>
      obtain ⟨j, a, dir⟩ := s
      refine ⟨r+1, by omega, ?_⟩
      rw [Function.iterate_succ_apply', he]
      simp [step, embed, joined, h]

private theorem postprocess (c : Config p) (h : T c.state (c.tape c.head) = none)
    (hx : c.head = -1) (l : List (Fin 4)) (hnb : (3 : Fin 4) ∉ l) (hl : Written c.tape 0 l) :
    ∃ (t : ℕ) (v : ℤ → Fin 4), t ≤ (l.length+1)*(2*l.length+3)+1 ∧
      (step (joined T e))^[t] (embed e c) = atPos e stop (l.count 2) v := by
  let u := Function.update c.tape (-1) 3
  have hstart : step (joined T e) (embed e c) = atPos e reading 0 u := by
    simp only [step, embed, joined, Equiv.symm_apply_apply]
    rw [h]
    simp [atPos, hx, u]
  have hz : ¬ (u (0 - 1)).val < 2 := by simp [u]
  have hw : Written u (0 + ((0 : ℕ) : ℤ)) l := by
    simpa using written_update hl (show (-1 : ℤ) < 0 by decide) 3
  obtain ⟨t, v, ht, he⟩ := count_marks T e l.length l hnb u 0 0
    (fun x hx hy => by omega) hz hw (by simp)
  refine ⟨t+1, v, by omega, ?_⟩
  rw [Function.iterate_succ_apply, hstart]
  simpa using he

private theorem untouched (s : Fin p) (w : List (Fin 4)) (t : ℕ) :
    let c := (step T)^[t] (start s w)
    c.head ≤ t ∧ ∀ j : ℤ, t ≤ j → (w.length : ℤ) ≤ j → c.tape j = 3 := by
  induction t with
  | zero =>
    change (0 : ℤ) ≤ ↑(0 : ℕ) ∧ _
    refine ⟨by simp, fun j hj hw => ?_⟩
    simp [start, show ¬ j < 0 by omega, List.getElem?_eq_none (by omega : w.length ≤ j.toNat)]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    generalize (step T)^[t] (start s w) = c at *
    obtain ⟨hh, hu⟩ := ih
    simp only [step]
    split
    · exact ⟨by omega, fun j hj hw => hu j (by omega) hw⟩
    · constructor
      · dsimp; split <;> omega
      · intro j hj hw
        dsimp only
        rw [Function.update_of_ne (show j ≠ c.head by omega)]
        exact hu j (by omega) hw

private theorem written_bound (l : List (Fin 4)) (hnb : (3 : Fin 4) ∉ l)
    {u : ℤ → Fin 4} {x j : ℤ} (hl : Written u x l) (hj : x ≤ j) (hu : u j = 3) :
    x + l.length ≤ j := by
  induction l generalizing x with
  | nil => simpa using hj
  | cons a l ih =>
    have h : x ≠ j := by
      intro he
      subst j
      exact hnb (List.mem_cons.mpr (.inl (hu.symm.trans hl.1)))
    have := ih (fun h => hnb (List.mem_cons_of_mem a h)) hl.2 (by omega)
    rw [List.length_cons]
    omega

private theorem total_time {n C k r t l b : ℕ}
    (ht : t ≤ C * (n + 1)^k) (hr : r ≤ t) (hl : l ≤ max t n)
    (hb : b ≤ (l+1)*(2*l+3)+1) :
    b + r ≤ (5 * (C+1)^2) * (n+1)^((k+1)*2) := by
  let B := (C+1) * (n+1)^(k+1)
  have h1 : 1 ≤ (n+1)^k := Nat.one_le_pow _ _ (by omega)
  have ht' : t + 1 ≤ B := by
    unfold B
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left C (show (n+1)^k ≤ (n+1)^k * (n+1) by nlinarith)]
  have hn : n + 1 ≤ B := by
    unfold B
    rw [pow_succ, ← mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hl' : l+1 ≤ B := by omega
  have hm := Nat.mul_le_mul hl' (show 2*l+3 ≤ 3*B by omega)
  rw [pow_mul, mul_assoc, ← mul_pow]
  change b + r ≤ 5 * B^2
  nlinarith

/-- 输出从下标零开始，每个不同的因子对应一个分隔符。输出长度由运行时间控制。 -/
def Marks (s : Fin p) (T : Table p) (C k : ℕ) : Prop :=
  ∀ f : ℤ[X], f.Monic → f.coeff 0 = 1 →
    ∃ t : ℕ, t ≤ C * ((word f).length+1)^k ∧
      let c := (step T)^[t] (start s (word f))
      T c.state (c.tape c.head) = none ∧ c.head = -1 ∧
      ∃ l : List (Fin 4), 3 ∉ l ∧ Written c.tape 0 l ∧ l.count 2 = factorCount f

theorem of_marks {s : Fin p} {T : Table p} {C k : ℕ} (h : Marks s T C k) :
    PolyTimeCount := by
  let e := Fintype.equivFin (Fin p ⊕ Phase)
  refine ⟨_, e (.inl s), joined T e, 5 * (C+1)^2, (k+1)*2, ?_⟩
  intro f hf h0
  obtain ⟨t, ht, hhalt, hx, l, hnb, hw, hc⟩ := h f hf h0
  let n := max t (word f).length
  have hblank := (untouched T s (word f) t).2 n (by unfold n; omega) (by unfold n; omega)
  have hlen : l.length ≤ n := by
    have := written_bound l hnb hw (by omega) hblank
    omega
  obtain ⟨r, hr, he⟩ := simulate T e (start s (word f)) t
  obtain ⟨b, v, hb, hpost⟩ := postprocess T e _ hhalt hx l hnb hw
  refine ⟨b+r, total_time ht hr hlen hb, ?_⟩
  have eq : start (e (.inl s)) (word f) = embed e (start s (word f)) := rfl
  rw [eq, Function.iterate_add_apply, he, hpost]
  simp [atPos, joined, hc]

end Output

namespace Relations

variable {f : ℤ[X]} {z : ℂ}

private theorem change_base (g : ℤ[X]) (x : ℂ) :
    aeval x (g.map (Int.castRingHom ℚ)) = aeval x g :=
  aeval_map_algebraMap ℚ x g

/-- 允许同一根有多个近似样本，也允许多重根。 -/
structure Cover {ι : Type} (f : ℤ[X]) (r : ι → ℂ) : Prop where
  root : ∀ i, aeval (r i) f = 0
  full : ∀ x : ℂ, aeval x f = 0 → ∃ i, minpoly ℚ (r i) = minpoly ℚ x

theorem factors_image {ι : Type} [Fintype ι] {r : ι → ℂ} (hf : f.Monic)
    (hc : Cover f r) :
    Finset.univ.image (fun i => minpoly ℚ (r i)) =
      (normalizedFactors (f.map (Int.castRingHom ℚ))).toFinset := by
  ext p
  have hn := (hf.map (Int.castRingHom ℚ)).ne_zero
  rw [Finset.mem_image, Multiset.mem_toFinset, mem_normalizedFactors_iff' hn]
  constructor
  · rintro ⟨i, _, rfl⟩
    have hz := (change_base f (r i)).trans (hc.root i)
    have hi : IsIntegral ℚ (r i) := ⟨_, hf.map _, hz⟩
    exact ⟨minpoly.irreducible hi,
      (normalize_eq_self_iff_monic (minpoly.ne_zero hi)).mpr (minpoly.monic hi),
      minpoly.dvd _ _ hz⟩
  · rintro ⟨hirr, hnorm, hdvd⟩
    have hm := (normalize_eq_self_iff_monic hirr.ne_zero).mp hnorm
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p (degree_pos_of_irreducible hirr).ne'
    have hx' := aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hx
    obtain ⟨i, hi⟩ := hc.full x ((change_base f x).symm.trans hx')
    exact ⟨i, Finset.mem_univ _, hi.trans (minpoly.eq_of_irreducible_of_monic hirr hx hm).symm⟩

private theorem min_eq (hz : IsIntegral ℤ z) :
    minpoly ℚ z = (minpoly ℤ z).map (Int.castRingHom ℚ) :=
  minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz

private theorem same_kernel {x : ℂ} (hz : IsIntegral ℤ z)
    (hx : aeval x (minpoly ℤ z) = 0) (g : ℤ[X]) : aeval x g = 0 ↔ aeval z g = 0 := by
  have hq : IsIntegral ℚ z := ⟨_, (minpoly.monic hz).map (Int.castRingHom ℚ),
    (change_base _ _).trans (minpoly.aeval _ _)⟩
  have heq : minpoly ℚ z = minpoly ℚ x := by
    apply minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hq) _ (minpoly.monic hq)
    rw [min_eq hz, change_base, hx]
  rw [← change_base g x, ← change_base g z, ← minpoly.dvd_iff, ← minpoly.dvd_iff, heq]

private theorem prod_bound (m : Multiset ℂ) {B : ℝ} (hB : 1 ≤ B)
    (hm : ∀ a ∈ m, ‖a‖ ≤ B) : ‖m.prod‖ ≤ B^m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.prod_cons, norm_mul]
    exact mul_le_mul (hm a (by simp))
      (ih (fun b hb => hm b (Multiset.mem_cons_of_mem hb))) (norm_nonneg _) (by linarith)

/-- 用整系数结式给非零的代数整数取值一个下界。 -/
theorem separation (hf : f.Monic) (hz : aeval z f = 0) (g : ℤ[X]) {B : ℝ}
    (hB : 1 ≤ B) (hbound : ∀ x : ℂ, aeval x f = 0 → ‖aeval x g‖ ≤ B)
    (hne : aeval z g ≠ 0) : 1 ≤ ‖aeval z g‖ * B^f.natDegree := by
  classical
  have hi : IsIntegral ℤ z := ⟨f, hf, hz⟩
  let p := minpoly ℤ z
  have hp : p.Monic := minpoly.monic hi
  have hd : p ∣ f := minpoly.isIntegrallyClosed_dvd hi hz
  let P := p.map (algebraMap ℤ ℂ)
  let G := g.map (algebraMap ℤ ℂ)
  have hm : P.Monic := hp.map _
  have hdeg : P.natDegree = p.natDegree := hp.natDegree_map _
  have hroot : ∀ x : ℂ, x ∈ P.roots ↔ aeval x p = 0 := by
    intro x
    rw [mem_roots hm.ne_zero, IsRoot]
    unfold P
    rw [eval_map_algebraMap]
  let m := P.roots.map G.eval
  have ha : aeval z g ∈ m := by
    exact Multiset.mem_map.mpr ⟨z, (hroot z).mpr (minpoly.aeval _ _), eval_map_algebraMap ..⟩
  have hb : (0 : ℂ) ∉ m := by
    intro h
    obtain ⟨x, hx, hxg⟩ := Multiset.mem_map.mp h
    apply hne
    apply (same_kernel hi ((hroot x).mp hx) g).mp
    simpa only [G, eval_map_algebraMap] using hxg
  have hb' : ∀ a ∈ m, ‖a‖ ≤ B := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
    simpa only [G, eval_map_algebraMap] using
      hbound x (aeval_eq_zero_of_dvd_aeval_eq_zero hd ((hroot x).mp hx))
  let R : ℤ := resultant p g
  have he : (R : ℂ) = m.prod := by
    have hh := resultant_eq_prod_eval P G g.natDegree natDegree_map_le (IsAlgClosed.splits _)
    rw [hm.leadingCoeff, one_pow, one_mul, hdeg] at hh
    simpa only [P, G, resultant_map_map, R, m, algebraMap_int_eq, Int.coe_castRingHom] using hh
  have hr : R ≠ 0 := fun h => Multiset.prod_ne_zero hb (by rw [← he, h, Int.cast_zero])
  have h1 : 1 ≤ ‖m.prod‖ := by
    rw [← he, Complex.norm_intCast]
    have ha := abs_pos.mpr hr
    exact_mod_cast (show 1 ≤ |R| by omega)
  have hcard : m.card ≤ f.natDegree := by
    rw [show m = P.roots.map G.eval from rfl, Multiset.card_map]
    exact (card_roots' _).trans (hdeg.le.trans (natDegree_le_of_dvd hd hf.ne_zero))
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem ha
  rw [hs, Multiset.prod_cons, norm_mul] at h1
  rw [hs, Multiset.card_cons] at hcard
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (prod_bound s hB ?_).trans (pow_le_pow_right₀ hB (by omega : s.card ≤ f.natDegree))
  intro a ha
  exact hb' a (by rw [hs]; exact Multiset.mem_cons_of_mem ha)

noncomputable section

/-- 输入系数的绝对值之和。这个界同时控制根半径和 Mahler 测度。 -/
def radius (f : ℤ[X]) : ℝ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), ‖(f.coeff i : ℂ)‖

private theorem measure_bound (hf : f.Monic) :
    (f.map (algebraMap ℤ ℂ)).mahlerMeasure ≤ radius f := by
  refine (mahlerMeasure_le_sum_norm_coeff _).trans ?_
  rw [sum_over_range _ (by simp), hf.natDegree_map]
  simp [radius, coeff_map]

theorem radius_ge_one (hf : f.Monic) : 1 ≤ radius f :=
  le_trans (one_le_mahlerMeasure_of_one_le_norm_leadingCoeff
    (by rw [(hf.map (algebraMap ℤ ℂ)).leadingCoeff, norm_one])) (measure_bound hf)

theorem root_bound (hf : f.Monic) (hz : aeval z f = 0) : ‖z‖ ≤ radius f := by
  let F := f.map (algebraMap ℤ ℂ)
  have hm : F.Monic := hf.map _
  have hmem : z ∈ F.roots := (mem_roots hm.ne_zero).mpr ((eval_map_algebraMap f z).trans hz)
  refine le_trans ?_ (measure_bound hf)
  change ‖z‖ ≤ F.mahlerMeasure
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hm.leadingCoeff, norm_one, one_mul]
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hmem
  rw [hs, Multiset.map_cons, Multiset.prod_cons]
  exact (le_max_right _ _).trans (le_mul_of_one_le_right (by positivity)
    (Multiset.one_le_prod_map (fun _ _ => le_max_left _ _)))

def Small (g : ℤ[X]) (H : ℝ) : Prop := ∀ j, ‖(g.coeff j : ℂ)‖ ≤ H

theorem divisor_bound (hf : f.Monic) {g : ℤ[X]} (hg : g.Monic) (hd : g ∣ f) :
    Small g (2^f.natDegree * radius f) := by
  intro j
  have hdg := natDegree_le_of_dvd hd hf.ne_zero
  obtain ⟨u, hu⟩ := hd
  have hm := hg.of_mul_monic_left (hu ▸ hf : (g * u).Monic)
  let φ := algebraMap ℤ ℂ
  have hb : 1 ≤ (u.map φ).mahlerMeasure :=
    one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by rw [(hm.map φ).leadingCoeff, norm_one])
  have h := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure j (g.map φ) _ hb
  rw [← Polynomial.map_mul, ← hu, hg.natDegree_map, coeff_map] at h
  have hchoose : (g.natDegree.choose j : ℝ) ≤ 2^f.natDegree := by
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hdg)
  exact h.trans (mul_le_mul hchoose (measure_bound hf) (mahlerMeasure_nonneg _) (by positivity))

/-- a j 是放大 S 倍后取整的复数幂，实部和虚部可以分别存成整数。 -/
def Approx (n : ℕ) (z : ℂ) (a : ℕ → ℂ) (S : ℝ) : Prop :=
  ∀ j ≤ n, ‖(S : ℂ) * z^j - a j‖ ≤ 1

def sample (a : ℕ → ℂ) (g : ℤ[X]) : ℂ :=
  ∑ j ∈ Finset.range (g.natDegree + 1), (g.coeff j : ℂ) * a j

def width (n : ℕ) (H : ℝ) : ℝ := (n+1 : ℝ) * H

private theorem sample_bound {n : ℕ} {a : ℕ → ℂ} {g : ℤ[X]} {H A : ℝ}
    (hd : g.natDegree ≤ n) (hH : 0 ≤ H) (hg : Small g H) (hA : 0 ≤ A)
    (ha : ∀ j ≤ n, ‖a j‖ ≤ A) : ‖sample a g‖ ≤ width n H * A := by
  unfold sample
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range (g.natDegree + 1), H * A := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [norm_mul]
      exact mul_le_mul (hg j) (ha j (le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hd))
        (norm_nonneg _) hH
    _ ≤ width n H * A := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        width, mul_assoc]
      gcongr

private theorem exact_sample (z : ℂ) (g : ℤ[X]) : sample (z ^ ·) g = aeval z g := by
  rw [aeval_eq_sum_range]
  simp only [sample, zsmul_eq_mul]

theorem rounding_bound {n : ℕ} {a : ℕ → ℂ} {g : ℤ[X]} {H S : ℝ}
    (hd : g.natDegree ≤ n) (hH : 0 ≤ H) (hg : Small g H) (ha : Approx n z a S) :
    ‖(S : ℂ) * aeval z g - sample a g‖ ≤ width n H := by
  have he : (S : ℂ) * aeval z g - sample a g =
      sample (fun j => (S : ℂ) * z^j - a j) g := by
    rw [← exact_sample]
    unfold sample
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  simpa only [mul_one] using sample_bound (a := fun j => (S : ℂ) * z^j - a j)
    hd hH hg (show (0 : ℝ) ≤ 1 by norm_num) ha

def scaleBound (n : ℕ) (R H : ℝ) : ℝ :=
  (width n H + width n H) * (width n H * R^n)^n

private theorem eval_bound (hf : f.Monic) {g : ℤ[X]} {H : ℝ} (hH : 1 ≤ H)
    (hd : g.natDegree ≤ f.natDegree) (hg : Small g H) (x : ℂ) (hx : aeval x f = 0) :
    ‖aeval x g‖ ≤ width f.natDegree H * radius f ^ f.natDegree := by
  have hR := radius_ge_one hf
  rw [← exact_sample]
  refine sample_bound hd (by linarith) hg (by positivity) ?_
  intro j hj
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) (root_bound hf hx) _).trans
    (pow_le_pow_right₀ hR hj)

/-- 在这个精度下，有限精度的测试和精确的代数关系等价。 -/
theorem test_iff (hf : f.Monic) (hz : aeval z f = 0) {a : ℕ → ℂ} {g : ℤ[X]} {H S : ℝ}
    (hH : 1 ≤ H) (hS : scaleBound f.natDegree (radius f) H < S)
    (ha : Approx f.natDegree z a S) (hd : g.natDegree ≤ f.natDegree) (hg : Small g H) :
    ‖sample a g‖ ≤ width f.natDegree H ↔ aeval z g = 0 := by
  have he := rounding_bound hd (by linarith : 0 ≤ H) hg ha
  constructor
  · intro ht
    by_contra hn
    have hR := radius_ge_one hf
    let B := width f.natDegree H * radius f ^ f.natDegree
    have hB : 1 ≤ B :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (by simp) hH) (one_le_pow₀ hR)
    have hsep := separation hf hz g hB (eval_bound hf hH hd hg) hn
    have hpos : 0 < S := lt_of_le_of_lt (by unfold scaleBound width; positivity) hS
    have hnrm := (norm_le_norm_sub_add ((S : ℂ) * aeval z g) (sample a g)).trans
      (add_le_add he ht)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] at hnrm
    apply hS.not_ge
    calc
      S ≤ S * (‖aeval z g‖ * B^f.natDegree) := le_mul_of_one_le_right hpos.le hsep
      _ = S * ‖aeval z g‖ * B^f.natDegree := (mul_assoc ..).symm
      _ ≤ scaleBound f.natDegree (radius f) H :=
        mul_le_mul_of_nonneg_right hnrm (by positivity)
  · intro h
    simpa only [h, mul_zero, zero_sub, norm_neg] using he

/-- 允许在找短向量时放宽系数和残差的界。较低次数只需排除小界内的解。 -/
structure Search (n : ℕ) (a : ℕ → ℂ) (B H : ℝ) (g : ℤ[X]) : Prop where
  nz : g ≠ 0
  degree : g.natDegree ≤ n
  short : Small g H
  residual : ‖sample a g‖ ≤ width n H
  minimal : ∀ u : ℤ[X], u ≠ 0 → u.natDegree ≤ n → Small u B →
    ‖sample a u‖ ≤ width n B → g.natDegree ≤ u.natDegree

def label (g : ℤ[X]) : ℚ[X] := normalize (g.map (Int.castRingHom ℚ))

theorem recover (hf : f.Monic) (hz : aeval z f = 0) {a : ℕ → ℂ} {g : ℤ[X]} {H S : ℝ}
    (hH : 1 ≤ H) (hS : scaleBound f.natDegree (radius f) H < S)
    (ha : Approx f.natDegree z a S)
    (hs : Search f.natDegree a (2^f.natDegree * radius f) H g) :
    label g = minpoly ℚ z := by
  have hgz := (test_iff hf hz hH hS ha hs.degree hs.short).mp hs.residual
  have hi : IsIntegral ℤ z := ⟨f, hf, hz⟩
  have hp := minpoly.monic hi
  have hd := minpoly.isIntegrallyClosed_dvd hi hz
  have hdeg := natDegree_le_of_dvd hd hf.ne_zero
  have hb := divisor_bound hf hp hd
  have hr := radius_ge_one hf
  have he := rounding_bound hdeg (by positivity : 0 ≤ 2^f.natDegree * radius f) hb ha
  have hmin : g.natDegree ≤ (minpoly ℤ z).natDegree := by
    apply hs.minimal _ hp.ne_zero hdeg hb
    simpa [minpoly.aeval] using he
  let φ := Int.castRingHom ℚ
  have hiq : IsIntegral ℚ z := ⟨_, hf.map φ, (change_base f z).trans hz⟩
  have hdiv := minpoly.dvd ℚ z ((change_base g z).trans hgz)
  have hgq : g.map φ ≠ 0 := (Polynomial.map_ne_zero_iff
    (show Function.Injective φ from Int.cast_injective)).mpr hs.nz
  have hdegq : (g.map φ).natDegree ≤ (minpoly ℚ z).natDegree := by
    rw [min_eq hi, hp.natDegree_map]
    exact natDegree_map_le.trans hmin
  have hass := associated_of_dvd_of_natDegree_le hdiv hgq hdegq
  exact (normalize_eq_normalize_iff_associated.mpr hass.symm).trans
    ((normalize_eq_self_iff_monic (minpoly.ne_zero hiq)).mpr (minpoly.monic hiq))

private theorem block_length {l : List ℕ} {j : ℕ} (hj : j ∈ l) :
    (Nat.digits 2 (f.coeff j).natAbs).length ≤ (l.flatMap (fieldWord ∘ f.coeff)).length := by
  induction l with
  | nil => simp at hj
  | cons i l ih =>
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp hj with rfl | h
    · simp [Function.comp, fieldWord, bits]; omega
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem degree_length (f : ℤ[X]) : f.natDegree < (word f).length := by
  have h (l : List ℕ) : l.length ≤ (l.flatMap (fieldWord ∘ f.coeff)).length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.length_cons, List.flatMap_cons, List.length_append]
      have ha : 0 < ((fieldWord ∘ f.coeff) a).length := by simp [fieldWord]
      omega
  have h' := h (List.range (f.natDegree + 1))
  rw [List.length_range] at h'
  exact h'

theorem radius_length (f : ℤ[X]) : radius f ≤ 2^(2 * (word f).length) := by
  let N := (word f).length
  have hn : f.natDegree < N := degree_length f
  have hf : (f.natDegree : ℝ) + 1 ≤ 2^N := by
    exact_mod_cast (show f.natDegree+1 ≤ 2^N from Nat.le_trans hn (Nat.le_of_lt N.lt_two_pow_self))
  calc
    radius f ≤ ∑ _j ∈ Finset.range (f.natDegree + 1), (2:ℝ)^N := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hl : (Nat.digits 2 (f.coeff j).natAbs).length ≤ N :=
        block_length (f := f) (List.mem_range.mpr (Finset.mem_range.mp hj))
      have hnat := (Nat.lt_base_pow_length_digits (m := (f.coeff j).natAbs)
        (by decide : 1 < 2)).le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hl)
      rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hnat
    _ = (f.natDegree + 1 : ℝ) * 2^N := by simp
    _ ≤ (2:ℝ)^N * 2^N := mul_le_mul_of_nonneg_right hf (by positivity)
    _ = _ := by rw [← pow_add, two_mul]

/-- 所有对数界均以输入字长 N 为变量。 -/
def heightBits (N : ℕ) := 5*N+1

def precisionBits (N : ℕ) := 6*N+3 + (6*N+1 + 2*N*N)*N

def cap (N : ℕ) : ℝ := 2 ^ heightBits N

def scale (N : ℕ) : ℝ := 2 ^ precisionBits N

theorem cap_pos (N : ℕ) : 1 ≤ cap N := one_le_pow₀ (by norm_num)

private theorem dim_bound {n N : ℕ} (hn : n ≤ N) : (n:ℝ)+1 ≤ 2^N := by
  exact_mod_cast (show n + 1 ≤ 2^N from Nat.lt_of_le_of_lt hn N.lt_two_pow_self)

theorem scale_large (hf : f.Monic) :
    scaleBound f.natDegree (radius f) (cap (word f).length) < scale (word f).length := by
  let N := (word f).length
  let n := f.natDegree
  have hn : n ≤ N := (degree_length f).le
  have h1 := radius_ge_one hf
  have hw : width n (cap N) ≤ 2^(6*N+1) := by
    rw [show 6*N+1 = N + heightBits N by unfold heightBits; omega, pow_add]
    exact mul_le_mul_of_nonneg_right (dim_bound hn) (zero_le_one.trans (cap_pos N))
  have hR : radius f ^ n ≤ (2:ℝ)^(2*N*N) := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by linarith) (radius_length f) n).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hn)
  have hp : width n (cap N) * radius f ^ n ≤ 2^(6*N+1+2*N*N) := by
    rw [pow_add]
    exact mul_le_mul hw hR (by positivity) (by positivity)
  have hpos : 0 ≤ width n (cap N) := by unfold width cap; positivity
  have hsum : width n (cap N) + width n (cap N) ≤ 2^(6*N+2) := by
    rw [show 6*N+2 = (6*N+1)+1 by omega, pow_succ', ← two_mul]
    gcongr
  refine lt_of_le_of_lt (b := (2:ℝ)^(6*N+2+(6*N+1+2*N*N)*N)) ?_ ?_
  · rw [pow_add, pow_mul]
    exact mul_le_mul hsum ((pow_le_pow_left₀ (by positivity) hp n).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hn)) (by positivity) (by positivity)
  · apply pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2)
    change _ < precisionBits N
    unfold precisionBits
    omega

def energy (n : ℕ) (a : ℕ → ℂ) (g : ℤ[X]) : ℝ :=
  (∑ j ∈ Finset.range (n+1), ‖(g.coeff j : ℂ)‖ ^ 2) + ‖sample a g‖ ^ 2

private theorem energy_upper {n : ℕ} {a : ℕ → ℂ} {g : ℤ[X]} {B : ℝ}
    (hb : Small g B) (he : ‖sample a g‖ ≤ width n B) :
    energy n a g ≤ 2 * (width n B)^2 := by
  have hsum : (∑ j ∈ Finset.range (n+1), ‖(g.coeff j : ℂ)‖^2) ≤ width n B ^ 2 := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (n+1), B^2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hb j) _
      _ = (n+1:ℝ) * B^2 := by simp
      _ ≤ width n B ^ 2 := by
        unfold width
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  unfold energy
  rw [two_mul]
  exact add_le_add hsum (pow_le_pow_left₀ (norm_nonneg _) he _)

private theorem energy_lower {n : ℕ} {a : ℕ → ℂ} {g : ℤ[X]} {H : ℝ} (hH : 0 ≤ H)
    (hd : g.natDegree ≤ n) (he : energy n a g ≤ H^2) :
    Small g H ∧ ‖sample a g‖ ≤ width n H := by
  unfold energy at he
  constructor
  · intro j
    by_cases hj : j ≤ n
    · have h1 := Finset.single_le_sum (f := fun i => ‖(g.coeff i : ℂ)‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      exact le_of_sq_le_sq (by linarith [sq_nonneg ‖sample a g‖]) hH
    · simpa [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < j)] using hH
  · have hsum : 0 ≤ ∑ j ∈ Finset.range (n+1), ‖(g.coeff j : ℂ)‖^2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    exact (le_of_sq_le_sq (by linarith : ‖sample a g‖^2 ≤ H^2) hH).trans
      (le_mul_of_one_le_left hH (by simp))

theorem energy_cap (hf : f.Monic) :
    2^f.natDegree * (2 * width f.natDegree (2^f.natDegree * radius f)^2)
      ≤ cap (word f).length ^ 2 := by
  let N := (word f).length
  let n := f.natDegree
  have hn : n ≤ N := (degree_length f).le
  have h1 := radius_ge_one hf
  have h2 : (2:ℝ)^n ≤ 2^N := pow_le_pow_right₀ (by norm_num) hn
  have hw : width n (2^n * radius f) ≤ (2:ℝ)^(4*N) := by
    rw [show 4*N = N + (N + 2*N) by omega, pow_add, pow_add]
    exact mul_le_mul (dim_bound hn) (mul_le_mul h2 (radius_length f)
      (by linarith) (by positivity)) (by positivity) (by positivity)
  have h0 : 0 ≤ width n (2^n * radius f) := by unfold width; positivity
  refine le_trans (b := (2:ℝ)^N * (2 * ((2:ℝ)^(4*N))^2))
    (mul_le_mul h2 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hw 2)
      (by norm_num)) (by positivity) (by positivity)) ?_
  change _ ≤ cap N ^ 2
  unfold cap heightBits
  rw [← pow_mul, ← pow_succ', ← pow_add, ← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- 第 d 轮所用格由 (eⱼ, Re aⱼ, Im aⱼ) 生成，0 ≤ j ≤ d。
    energy 是格向量长度的平方。 -/
structure ShortVectors (n : ℕ) (a : ℕ → ℂ) (v : ℕ → ℤ[X]) : Prop where
  nz : ∀ d ≤ n, v d ≠ 0
  degree : ∀ d ≤ n, (v d).natDegree ≤ d
  estimate : ∀ d ≤ n, ∀ u : ℤ[X], u ≠ 0 → u.natDegree ≤ d →
    energy n a (v d) ≤ 2^d * energy n a u

def passed (n N : ℕ) (a : ℕ → ℂ) (v : ℕ → ℤ[X]) : Finset ℕ :=
  (Finset.range (n+1)).filter fun d => energy n a (v d) ≤ cap N ^ 2

variable {a : ℕ → ℂ} {v : ℕ → ℤ[X]}

private theorem pass_of_relation (hf : f.Monic) (hv : ShortVectors f.natDegree a v)
    {u : ℤ[X]} (hu : u ≠ 0) (hd : u.natDegree ≤ f.natDegree)
    (hb : Small u (2^f.natDegree * radius f))
    (he : ‖sample a u‖ ≤ width f.natDegree (2^f.natDegree * radius f)) :
    u.natDegree ∈ passed f.natDegree (word f).length a v := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hd), ?_⟩
  have hpos : 0 ≤ energy f.natDegree a u := by unfold energy; positivity
  exact (hv.estimate _ hd u hu le_rfl).trans ((mul_le_mul
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd)
    (energy_upper hb he) hpos (by positivity)).trans (energy_cap hf))

theorem passed_nonempty (hf : f.Monic) (hz : aeval z f = 0)
    (ha : Approx f.natDegree z a (scale (word f).length))
    (hv : ShortVectors f.natDegree a v) :
    (passed f.natDegree (word f).length a v).Nonempty := by
  have hb := divisor_bound hf hf (dvd_refl f)
  have hr := radius_ge_one hf
  refine ⟨f.natDegree, pass_of_relation hf hv hf.ne_zero le_rfl hb ?_⟩
  have he := rounding_bound le_rfl (by positivity : 0 ≤ 2^f.natDegree * radius f) hb ha
  simpa [hz] using he

theorem first_pass (hf : f.Monic) (hv : ShortVectors f.natDegree a v)
    (h : (passed f.natDegree (word f).length a v).Nonempty) :
    Search f.natDegree a (2^f.natDegree * radius f) (cap (word f).length)
      (v ((passed f.natDegree (word f).length a v).min' h)) := by
  let t := passed f.natDegree (word f).length a v
  obtain ⟨hm, he⟩ := Finset.mem_filter.mp (t.min'_mem h)
  have hd := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  have hdeg := hv.degree _ hd
  obtain ⟨hb, hr⟩ := energy_lower (zero_le_one.trans (cap_pos _)) (hdeg.trans hd) he
  refine ⟨hv.nz _ hd, hdeg.trans hd, hb, hr, ?_⟩
  intro u hu hdu hbu heu
  exact hdeg.trans (t.min'_le _ (pass_of_relation hf hv hu hdu hbu heu))

end

end Relations

namespace Grid

noncomputable section

open Relations

variable {p : ℂ[X]} {δ K : ℝ} {z c : ℂ}

def Detect (p : ℂ[X]) (δ : ℝ) : Prop :=
  ∃ j ∈ Finset.range (p.natDegree + 1),
    ‖p.coeff 0‖ ≤ (p.natDegree + 1 : ℝ) * (‖p.coeff (j+1)‖ * δ^(j+1))

theorem detect_of_root (hz : p.eval z = 0) (hr : ‖z‖ ≤ δ) : Detect p δ := by
  by_contra h
  unfold Detect at h
  push Not at h
  let n := p.natDegree + 1
  let v := fun j : ℕ => p.coeff (j+1) * z^(j+1)
  have hv : p.coeff 0 + (∑ j ∈ Finset.range n, v j) = 0 := by
    rw [eval_eq_sum_range' (show p.natDegree < n+1 by unfold n; omega),
      Finset.sum_range_succ', pow_zero, mul_one, add_comm] at hz
    exact hz
  have hle : ‖p.coeff 0‖ ≤ ∑ j ∈ Finset.range n, ‖v j‖ := by
    rw [eq_neg_of_add_eq_zero_left hv, norm_neg]
    exact norm_sum_le _ _
  have hlt : (n:ℝ) * (∑ j ∈ Finset.range n, ‖v j‖) < (n:ℝ) * ‖p.coeff 0‖ := by
    rw [Finset.mul_sum]
    conv_rhs => rw [← nsmul_eq_mul, ← Finset.card_range n, ← Finset.sum_const]
    apply Finset.sum_lt_sum_of_nonempty
      (show (Finset.range n).Nonempty from ⟨0, Finset.mem_range.mpr (by unfold n; omega)⟩)
    intro j hj
    refine lt_of_le_of_lt ?_ (h j hj)
    rw [show (n:ℝ) = (p.natDegree:ℝ)+1 by simp [n]]
    unfold v
    rw [norm_mul, norm_pow]
    gcongr
  exact hlt.not_ge (mul_le_mul_of_nonneg_left hle (by positivity))

private theorem coeff_far (hr : 0 ≤ δ) (hK : (p.natDegree:ℝ) ≤ K)
    (hfar : ∀ x : ℂ, p.eval x = 0 → K * δ < ‖x‖) :
    ∀ j : ℕ, K * (‖p.coeff (j+1)‖ * δ^(j+1)) ≤ p.natDegree * ‖p.coeff 0‖ := by
  induction hn : p.natDegree generalizing p with
  | zero =>
    intro j
    simp [coeff_eq_zero_of_natDegree_lt (show p.natDegree < j+1 by omega)]
  | succ n ih =>
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_root p
      (natDegree_pos_iff_degree_pos.mp (by omega : 0 < p.natDegree)).ne'
    have hb' := hfar b hb
    have hp : p ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < p.natDegree)
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hb
    have hq : q ≠ 0 := right_ne_zero_of_mul hp
    have hnq : q.natDegree = n := by
      rw [natDegree_mul (X_sub_C_ne_zero b) hq, natDegree_X_sub_C] at hn
      omega
    rw [hn, Nat.cast_succ] at hK
    have hqK : (q.natDegree:ℝ) ≤ K := by rw [hnq]; linarith
    have hK0 : 0 < K := by linarith [(Nat.cast_nonneg (α := ℝ) n)]
    have ihq := ih hqK (fun x hx => hfar x (by simp [hx])) hnq
    intro j
    have hsmall : ‖q.coeff j‖ * δ^j ≤ ‖q.coeff 0‖ := by
      cases j with
      | zero => simp
      | succ j =>
        apply le_of_mul_le_mul_left _ hK0
        exact (ihq j).trans (mul_le_mul_of_nonneg_right (by rw [← hnq]; exact hqK) (norm_nonneg _))
    have h0 : ‖((X - C b) * q).coeff 0‖ = ‖b‖ * ‖q.coeff 0‖ := by
      simp
    rw [h0, coeff_X_sub_C_mul, Nat.cast_succ]
    calc
      _ ≤ K * ((‖q.coeff j‖ + ‖b‖ * ‖q.coeff (j+1)‖) * δ^(j+1)) := by
        rw [← norm_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)) hK0.le
      _ = (K*δ) * (‖q.coeff j‖ * δ^j) +
          ‖b‖ * (K * (‖q.coeff (j+1)‖ * δ^(j+1))) := by rw [pow_succ]; ring
      _ ≤ ‖b‖ * ‖q.coeff 0‖ + ‖b‖ * (n * ‖q.coeff 0‖) := by
        exact add_le_add (mul_le_mul hb'.le hsmall (by positivity) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (ihq j) (norm_nonneg _))
      _ = _ := by ring

def spread (n : ℕ) := (n+1)^2

theorem root_of_detect (hr : 0 ≤ δ) (hd : Detect p δ) :
    ∃ x : ℂ, p.eval x = 0 ∧ ‖x‖ ≤ (spread p.natDegree : ℝ) * δ := by
  by_contra! h
  have h0 : p.coeff 0 ≠ 0 := by
    intro he
    have h' := h 0 (by rwa [← coeff_zero_eq_eval_zero])
    rw [norm_zero] at h'
    exact h'.not_ge (by positivity)
  have hK : (p.natDegree:ℝ) ≤ spread p.natDegree := by
    unfold spread; push_cast; nlinarith
  obtain ⟨j, _, hj⟩ := hd
  have h1 := coeff_far hr hK h j
  unfold spread at h1
  push_cast at h1
  have h2 := mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ (p.natDegree:ℝ) + 1)
  nlinarith [norm_pos_iff.mpr h0]

def Keep (p : ℂ[X]) (c : ℂ) (δ : ℝ) := Detect (taylor c p) δ

theorem keep (hz : p.eval z = 0) (h : ‖z-c‖ ≤ δ) : Keep p c δ :=
  detect_of_root ((taylor_eval_sub c p z).trans hz) h

theorem near (hr : 0 ≤ δ) (h : Keep p c δ) :
    ∃ z, p.eval z = 0 ∧ ‖z-c‖ ≤ (spread p.natDegree : ℝ) * δ := by
  obtain ⟨x, hx, hdist⟩ := root_of_detect hr h
  exact ⟨x+c, by rwa [taylor_eval] at hx, by simpa [natDegree_taylor] using hdist⟩

abbrev Index := ℤ × ℤ

def center (δ : ℝ) (b : Index) : ℂ := ⟨b.1 * δ, b.2 * δ⟩

def closest (δ : ℝ) (z : ℂ) : Index := (round (z.re/δ), round (z.im/δ))

private theorem rounded (hr : 0 < δ) (x : ℝ) :
    |x - round (x / δ) * δ| ≤ δ/2 := by
  rw [show x - round (x/δ) * δ = (x/δ - round (x/δ)) * δ by
    rw [sub_mul, div_mul_cancel₀ _ hr.ne'], abs_mul, abs_of_pos hr]
  linarith [mul_le_mul_of_nonneg_right (abs_sub_round (x/δ)) hr.le]

theorem closest_le (hr : 0 < δ) (z : ℂ) : ‖z - center δ (closest δ z)‖ ≤ δ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im, center, closest]
  linarith [rounded hr z.re, rounded hr z.im]

def box (b : Index) (m : ℕ) : Finset Index :=
  Finset.Icc (b.1 - (m:ℤ)) (b.1 + m) ×ˢ Finset.Icc (b.2 - (m:ℤ)) (b.2 + m)

theorem box_card (b : Index) (m : ℕ) : (box b m).card = (2*m+1)^2 := by
  simp only [box, Finset.card_product, Int.card_Icc, sq]
  congr 1 <;> omega

private theorem coord_bound {x y : ℤ} {m : ℕ} (hr : 0 < δ)
    (h : |(x:ℝ)*δ - y*δ| ≤ m * δ) : x ∈ Finset.Icc (y - (m:ℤ)) (y + m) := by
  rw [← sub_mul, abs_mul, abs_of_pos hr] at h
  have h' : |x-y| ≤ (m:ℤ) := by exact_mod_cast (le_of_mul_le_mul_right h hr)
  rw [Finset.mem_Icc]
  obtain ⟨_, _⟩ := abs_le.mp h'
  omega

theorem mem_box {b b' : Index} {m : ℕ} (hr : 0 < δ)
    (h : ‖center δ b' - center δ b‖ ≤ m * δ) : b' ∈ box b m := by
  apply Finset.mem_product.mpr
  exact ⟨coord_bound hr ((Complex.abs_re_le_norm _).trans h),
    coord_bound hr ((Complex.abs_im_le_norm _).trans h)⟩

theorem box_of_close {b b' : Index} {i j : ℕ} (hr : 0 < δ)
    (h : ‖z - center δ b'‖ ≤ i * δ) (h' : ‖z - center δ b‖ ≤ j * δ) :
    b' ∈ box b (i+j) := by
  apply mem_box hr
  rw [Nat.cast_add, add_mul]
  calc
    _ = ‖(z - center δ b) - (z - center δ b')‖ := by congr 1; abel
    _ ≤ _ := by
      rw [add_comm]
      exact (norm_sub_le _ _).trans (add_le_add h' h)

def children (b : Index) := box (b+b) 3

private theorem child_close {b : Index} (hr : 0 < δ) (hb : ‖z - center δ b‖ ≤ δ) :
    closest (δ/2) z ∈ children b := by
  have hr' : 0 < δ/2 := by positivity
  have he : center (δ/2) (b+b) = center δ b := by
    apply Complex.ext <;> simp [center] <;> ring
  refine box_of_close (b := b+b) (z := z) (i := 1) (j := 2) hr' ?_ ?_
  · simpa using closest_le hr' z
  · rw [he]; push_cast; linarith

open scoped Classical in
def prune (p : ℂ[X]) (δ : ℝ) (s : Finset Index) :=
  s.filter fun b => Keep p (center δ b) δ

def Mesh (p : ℂ[X]) (δ : ℝ) (s : Finset Index) : Prop :=
  (∀ z, p.eval z = 0 → ∃ b ∈ s, ‖z - center δ b‖ ≤ δ) ∧
  ∀ b ∈ s, Keep p (center δ b) δ

theorem prune_mesh {s : Finset Index}
    (hs : ∀ z, p.eval z = 0 → ∃ b ∈ s, ‖z - center δ b‖ ≤ δ) :
    Mesh p δ (prune p δ s) := by
  classical
  refine ⟨?_, fun _ hb => (Finset.mem_filter.mp hb).2⟩
  intro z hz
  obtain ⟨b, hb, h⟩ := hs z hz
  exact ⟨b, Finset.mem_filter.mpr ⟨hb, keep hz h⟩, h⟩

theorem refine_mesh {s : Finset Index} (hr : 0 < δ) (hs : Mesh p δ s) :
    Mesh p (δ/2) (prune p (δ/2) (s.biUnion children)) := by
  apply prune_mesh
  intro z hz
  obtain ⟨b, hb, h⟩ := hs.1 z hz
  exact ⟨_, Finset.mem_biUnion.mpr ⟨b, hb, child_close hr h⟩, closest_le (by positivity) z⟩

def maxCells (n : ℕ) := n * (2*(spread n+1)+1)^2

theorem mesh_card {s : Finset Index} (hp : p ≠ 0) (hr : 0 < δ) (hs : Mesh p δ s) :
    s.card ≤ maxCells p.natDegree := by
  classical
  let u := fun z : ℂ => box (closest δ z) (spread p.natDegree + 1)
  have hsub : s ⊆ p.roots.toFinset.biUnion u := by
    intro b hb
    obtain ⟨z, hz, hd⟩ := near hr.le (hs.2 b hb)
    refine Finset.mem_biUnion.mpr ⟨z, Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hz), ?_⟩
    exact box_of_close (i := spread p.natDegree) (j := 1) hr hd (by simpa using closest_le hr z)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_biUnion_le_card_mul _ u _ (fun z _ => (box_card _ _).le)).trans
      (Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans (card_roots' p))))

def stepSize (R : ℝ) (k : ℕ) := R / 2^k

theorem half (R : ℝ) (k : ℕ) : stepSize R (k+1) = stepSize R k / 2 := by
  rw [stepSize, stepSize, pow_succ, div_mul_eq_div_div]

def cells (p : ℂ[X]) (R : ℝ) : ℕ → Finset Index
  | 0 => prune p R {0}
  | k+1 => prune p (stepSize R (k+1)) ((cells p R k).biUnion children)

theorem cells_mesh {R : ℝ} (hr : 0 < R) (hp : ∀ z : ℂ, p.eval z = 0 → ‖z‖ ≤ R)
    (k : ℕ) : Mesh p (stepSize R k) (cells p R k) := by
  induction k with
  | zero =>
    rw [cells, show stepSize R 0 = R by simp [stepSize]]
    apply prune_mesh
    intro z hz
    have h0 : center R 0 = 0 := by apply Complex.ext <;> simp [center]
    exact ⟨0, by simp, by simpa [h0] using hp z hz⟩
  | succ k ih =>
    rw [cells, half]
    exact refine_mesh (by unfold stepSize; positivity) ih

private theorem powers_diff {L : ℝ} (hL : 2 ≤ L) (hz : ‖z‖ ≤ L)
    (hc : 2*‖c‖ ≤ L) (j : ℕ) :
    ‖z^j - c^j‖ ≤ L^j * ‖z-c‖ := by
  have h0 : 0 ≤ L := by linarith
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show z^(j+1)-c^(j+1) = z^j * (z-c) + (z^j-c^j) * c by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, norm_mul, norm_pow, pow_succ]
    have hv : ‖z‖^j ≤ L^j := pow_le_pow_left₀ (norm_nonneg _) hz _
    calc
      _ ≤ L^j * ‖z-c‖ + L^j * ‖z-c‖ * ‖c‖ := by gcongr
      _ = L^j * ‖z-c‖ * (1 + ‖c‖) := by ring
      _ ≤ L^j * ‖z-c‖ * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring

def initial (N : ℕ) : ℝ := 2^(2*N)
def rounds (N : ℕ) := precisionBits N + (2*N+2)*N + 2*N + 2*N
def meshWidth (N : ℕ) : ℝ := stepSize (initial N) (rounds N)

theorem width_pos (N : ℕ) : 0 < meshWidth N := by
  unfold meshWidth stepSize initial
  positivity

private theorem enough {n N : ℕ} (hn : n ≤ N) :
    scale N * (2^(2*N+2) : ℝ)^n * (spread n * meshWidth N) ≤ 1 := by
  have hdim : (n:ℝ)+1 ≤ 2^N := by
    exact_mod_cast (show n+1 ≤ 2^N from Nat.lt_of_le_of_lt hn N.lt_two_pow_self)
  have hd : (spread n : ℝ) ≤ 2^(2*N) := by
    rw [spread, mul_comm 2 N, pow_mul]
    push_cast
    gcongr
  have hA := pow_le_pow_right₀ (one_le_pow₀ (n := 2*N+2) (by norm_num : (1:ℝ) ≤ 2)) hn
  unfold scale meshWidth stepSize initial
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
  calc
    _ ≤ (2:ℝ)^precisionBits N * (2^(2*N+2))^N * (2^(2*N) * 2^(2*N)) := by gcongr
    _ = 2 ^ rounds N := by
      unfold rounds
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega

variable {f : ℤ[X]}

def locations (f : ℤ[X]) :=
  cells (f.map (algebraMap ℤ ℂ)) (initial (word f).length) (rounds (word f).length)

def powers (f : ℤ[X]) (b : Index) (j : ℕ) : ℂ :=
  (scale (word f).length : ℂ) * center (meshWidth (word f).length) b ^ j

theorem powers_ok (hf : f.Monic) (hz : aeval z f = 0) {b : Index}
    (h : ‖z - center (meshWidth (word f).length) b‖ ≤
      spread f.natDegree * meshWidth (word f).length) :
    Approx f.natDegree z (powers f b) (scale (word f).length) := by
  let N := (word f).length
  let L := (2:ℝ)^(2*N+2)
  let w := center (meshWidth N) b
  have hL : L = initial N * 4 := by unfold L initial; rw [pow_add]; norm_num
  have hI : 1 ≤ initial N := one_le_pow₀ (by norm_num)
  have hl : 2 ≤ L := by linarith
  have hs : 1 ≤ scale N := one_le_pow₀ (by norm_num)
  have ha := enough (degree_length f).le
  have hsize : 0 ≤ spread f.natDegree * meshWidth N :=
    mul_nonneg (by positivity) (width_pos _).le
  have hsmall : ‖z-w‖ ≤ 1 := by
    refine h.trans ((le_mul_of_one_le_left hsize ?_).trans ha)
    exact one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ (by change 1 ≤ L; linarith))
  have hz' : ‖z‖ ≤ initial N := (root_bound hf hz).trans (radius_length _)
  have hw : ‖w‖ ≤ 1 + initial N := by
    apply (norm_le_norm_sub_add w z).trans
    rw [norm_sub_rev]
    exact add_le_add hsmall hz'
  intro j hj
  change ‖(scale N : ℂ) * z^j - (scale N : ℂ) * w^j‖ ≤ 1
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  calc
    _ ≤ scale N * (L^j * ‖z-w‖) :=
      mul_le_mul_of_nonneg_left (powers_diff hl (by linarith) (by linarith) j) (by linarith)
    _ ≤ scale N * L^f.natDegree * (spread f.natDegree * meshWidth N) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ (by linarith) hj)
        h (norm_nonneg _) (by positivity)) (by linarith)
    _ ≤ 1 := ha

theorem locations_mesh (hf : f.Monic) :
    Mesh (f.map (algebraMap ℤ ℂ)) (meshWidth (word f).length) (locations f) := by
  apply cells_mesh (by unfold initial; positivity)
  intro z hz
  rw [eval_map_algebraMap] at hz
  exact (root_bound hf hz).trans (radius_length _)

theorem size (hf : f.Monic) : (locations f).card ≤ maxCells f.natDegree := by
  have h := mesh_card (hf.map (algebraMap ℤ ℂ)).ne_zero (width_pos _) (locations_mesh hf)
  rwa [hf.natDegree_map] at h

theorem samples_valid (hf : f.Monic) (b : Index) (hb : b ∈ locations f) :
    ∃ z : ℂ, aeval z f = 0 ∧ Approx f.natDegree z (powers f b) (scale (word f).length) := by
  obtain ⟨z, hz, h⟩ := near (width_pos _).le ((locations_mesh hf).2 b hb)
  rw [eval_map_algebraMap] at hz
  rw [hf.natDegree_map] at h
  exact ⟨z, hz, powers_ok hf hz h⟩

theorem samples_cover (hf : f.Monic) (hz : aeval z f = 0) :
    ∃ b ∈ locations f, Approx f.natDegree z (powers f b) (scale (word f).length) := by
  obtain ⟨b, hb, h⟩ := (locations_mesh hf).1 z ((eval_map_algebraMap f z).trans hz)
  refine ⟨b, hb, powers_ok hf hz (h.trans ?_)⟩
  exact le_mul_of_one_le_left (width_pos _).le (by unfold spread; push_cast; exact one_le_pow₀ (by simp))

def Stage (f : ℤ[X]) (v : Index → ℕ → ℤ[X]) : Prop :=
  ∀ b ∈ locations f, ShortVectors f.natDegree (powers f b) (v b)

def result (hf : f.Monic) {v : Index → ℕ → ℤ[X]} (hv : Stage f v)
    (b : ↥(locations f)) : ℤ[X] :=
  v b.val ((passed f.natDegree (word f).length (powers f b.val) (v b.val)).min' (by
    obtain ⟨z, hz, ha⟩ := samples_valid hf b.val b.property
    exact passed_nonempty hf hz ha (hv _ b.property)))

theorem result_eq (hf : f.Monic) {v : Index → ℕ → ℤ[X]} (hv : Stage f v)
    (b : ↥(locations f)) (hz : aeval z f = 0)
    (ha : Approx f.natDegree z (powers f b.val) (scale (word f).length)) :
    label (result hf hv b) = minpoly ℚ z := by
  unfold result
  exact recover hf hz (cap_pos _) (scale_large hf) ha (first_pass hf (hv _ b.property) _)

/-- 不必分离相邻根。若它们共享一个网格样本，恢复的最小多项式必相同。 -/
theorem grid_count (hf : f.Monic) {v : Index → ℕ → ℤ[X]} (hv : Stage f v) :
    (Finset.univ.image fun b : ↥(locations f) => label (result hf hv b)).card = factorCount f := by
  choose r hr ha using (fun b : ↥(locations f) => samples_valid hf b.val b.property)
  have hc : Cover f r := by
    refine ⟨hr, ?_⟩
    intro x hx
    obtain ⟨b, hb, hx'⟩ := samples_cover hf hx
    let i : ↥(locations f) := ⟨b, hb⟩
    exact ⟨i, (result_eq hf hv i (hr i) (ha i)).symm.trans (result_eq hf hv i hx hx')⟩
  have he : (fun b : ↥(locations f) => label (result hf hv b)) = fun b => minpoly ℚ (r b) :=
    funext fun b => result_eq hf hv b (hr b) (ha b)
  rw [he, factors_image hf hc]
  rfl

theorem all_levels (hf : f.Monic) (k : ℕ) :
    let p := f.map (algebraMap ℤ ℂ)
    let R := initial (word f).length
    (cells p R k).card ≤ maxCells f.natDegree ∧
      ((cells p R k).biUnion children).card ≤ maxCells f.natDegree * 49 := by
  intro p R
  have hR : 0 < R := by unfold R initial; positivity
  have hp : ∀ z, p.eval z = 0 → ‖z‖ ≤ R := by
    intro z hz
    rw [show p = f.map (algebraMap ℤ ℂ) from rfl, eval_map_algebraMap] at hz
    exact (root_bound hf hz).trans (radius_length _)
  have hh := mesh_card (hf.map (algebraMap ℤ ℂ)).ne_zero
    (by unfold stepSize; positivity : 0 < stepSize R k) (cells_mesh hR hp k)
  rw [hf.natDegree_map] at hh
  exact ⟨hh, (Finset.card_biUnion_le_card_mul _ children 49
    (fun b _ => (box_card (b+b) 3).le)).trans (Nat.mul_le_mul_right _ hh)⟩

end
end Grid

namespace Reduction

open Relations

noncomputable section

variable {n d : ℕ} {a : ℕ → ℂ}

abbrev Idx (d : ℕ) := Fin (d+1)
abbrev Coordinates (d : ℕ) := Idx d → ℤ

def combine (b : Idx d → ℤ[X]) (x : Coordinates d) : ℤ[X] := ∑ i, x i • b i

def component (μ : Idx d → Idx d → ℝ) (x : Coordinates d) (j : Idx d) : ℝ :=
  ∑ i, (x i : ℝ) * μ i j

/-- 用下三角分解表示系数格的二次型。D 是正交化后各行的长度平方。 -/
structure Frame (n d : ℕ) (a : ℕ → ℂ) where
  row : Idx d → ℤ[X]
  μ : Idx d → Idx d → ℝ
  D : Idx d → ℝ
  degree : ∀ i, (row i).natDegree ≤ d
  span : ∀ u : ℤ[X], u.natDegree ≤ d → ∃ x, combine row x = u
  diag : ∀ i, μ i i = 1
  triangular : ∀ i j, i < j → μ i j = 0
  pos : ∀ i, 0 < D i
  form : ∀ x : Coordinates d, energy n a (combine row x) = ∑ j, D j * (component μ x j)^2

namespace Frame

variable (F : Frame n d a)

theorem energy_first : energy n a (F.row 0) = F.D 0 := by
  let e : Coordinates d := fun i => if i = 0 then 1 else 0
  have hc : combine F.row e = F.row 0 := by simp [combine, e, ite_smul]
  have hm (j : Idx d) : component F.μ e j = if j = 0 then 1 else 0 := by
    simp only [component, e, apply_ite Int.cast, Int.cast_one, Int.cast_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    split
    · subst j; exact F.diag 0
    · exact F.triangular 0 j (Fin.pos_of_ne_zero (by assumption))
  have h := F.form e
  rw [hc] at h
  simpa [hm] using h

theorem first_ne_zero : F.row 0 ≠ 0 := by
  intro h
  have hh := F.energy_first
  rw [h] at hh
  have he : energy n a 0 = 0 := by simp [energy, sample]
  exact (F.pos 0).ne (he.symm.trans hh)

theorem lower (u : ℤ[X]) (hu : u ≠ 0) (hd : u.natDegree ≤ d) :
    ∃ i, F.D i ≤ energy n a u := by
  obtain ⟨x, hx⟩ := F.span u hd
  let s := Finset.univ.filter (fun i => x i ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    have he : ∀ i, x i = 0 := fun i => by
      by_contra hne
      exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
    exact hu (by rw [← hx]; simp [combine, he])
  let j := s.max' hs
  have hj : x j ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hc : component F.μ x j = (x j : ℝ) := by
    unfold component
    rw [Finset.sum_eq_single j]
    · rw [F.diag, mul_one]
    · intro i _ hij
      by_cases hi : x i = 0
      · simp [hi]
      · have hle : i ≤ j := s.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        rw [F.triangular _ _ (lt_of_le_of_ne hle hij), mul_zero]
    · simp
  have h1 : (1:ℝ) ≤ (x j : ℝ)^2 := by
    have habs := abs_pos.mpr hj
    rw [← sq_abs]
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ |x j| by omega))
  refine ⟨j, ?_⟩
  rw [← hx, F.form]
  refine le_trans (b := F.D j * component F.μ x j ^ 2) ?_ ?_
  · rw [hc]
    exact le_mul_of_one_le_right (F.pos _).le h1
  · exact Finset.single_le_sum (f := fun i => F.D i * (component F.μ x i)^2)
      (fun i _ => mul_nonneg (F.pos i).le (sq_nonneg _)) (Finset.mem_univ _)

def Reduced : Prop := ∀ i : Fin d, F.D i.castSucc ≤ 2 * F.D i.succ

theorem first_bound (h : F.Reduced) (i : Idx d) :
    F.D 0 ≤ 2^i.val * F.D i := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [Fin.val_succ, pow_succ, mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (h i) (by positivity))

theorem estimate (h : F.Reduced) (u : ℤ[X]) (hu : u ≠ 0) (hd : u.natDegree ≤ d) :
    energy n a (F.row 0) ≤ 2^d * energy n a u := by
  obtain ⟨i, hi⟩ := F.lower u hu hd
  rw [F.energy_first]
  exact (F.first_bound h i).trans (mul_le_mul
    (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ i.isLt)) hi (F.pos _).le (by positivity))

theorem toShortVectors (V : ∀ d, Frame n d a) (h : ∀ d ≤ n, (V d).Reduced) :
    ShortVectors n a (fun d => (V d).row 0) :=
  ⟨fun d _ => (V d).first_ne_zero, fun d _ => (V d).degree 0,
    fun d hd => (V d).estimate (h d hd)⟩

private theorem prod_pair {α : Type} [CommMonoid α] {i j : Idx d} (h : i ≠ j)
    (f : Idx d → α) :
    (∏ k, f k) = (∏ k ∈ (Finset.univ.erase i).erase j, f k) * (f i * f j) := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ _⟩
  rw [mul_comm (f i), ← mul_assoc, Finset.prod_erase_mul _ _ hj,
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

private theorem sum_pair {α : Type} [AddCommMonoid α] {i j : Idx d} (h : i ≠ j)
    (f g : Idx d → α) (he : ∀ k, k ≠ i → k ≠ j → f k = g k)
    (hp : f i + f j = g i + g j) : ∑ k, f k = ∑ k, g k := by
  have split (u : Idx d → α) :
      (∑ k, u k) = (∑ k ∈ (Finset.univ.erase i).erase j, u k) + (u i + u j) := by
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ _⟩
    rw [add_comm (u i), ← add_assoc, Finset.sum_erase_add _ _ hj,
      Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [split f, split g, hp]
  congr 1
  exact Finset.sum_congr rfl fun k hk =>
    he k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1

variable {i j : Idx d}

private def changeRows {M : Type} [AddCommGroup M] (i j : Idx d) (q : ℤ)
    (v : Idx d → M) (k : Idx d) : M :=
  if k = j then v j - q • v i else v k

private def pull (i j : Idx d) (q : ℤ) (x : Coordinates d) (k : Idx d) : ℤ :=
  if k = i then x i - q * x j else x k

private theorem pairing {M : Type} [AddCommGroup M] (h : i ≠ j) (q : ℤ)
    (v : Idx d → M) (x : Coordinates d) :
    (∑ k, x k • changeRows i j q v k) = ∑ k, pull i j q x k • v k := by
  refine sum_pair h _ _ (fun k hi hj => by simp [changeRows, pull, hi, hj]) ?_
  simp only [changeRows, pull, if_neg h, if_neg h.symm, if_true, smul_sub, sub_smul, smul_smul]
  rw [mul_comm (x j)]
  abel

def reduceRow (h : i < j) (q : ℤ) : Frame n d a where
  row := changeRows i j q F.row
  μ k l := changeRows i j q (fun s => F.μ s l) k
  D := F.D
  degree k := by
    unfold changeRows
    split
    · exact (natDegree_sub_le ..).trans
        (max_le (F.degree j) ((natDegree_smul_le ..).trans (F.degree i)))
    · exact F.degree k
  span u hu := by
    obtain ⟨x, hx⟩ := F.span u hu
    refine ⟨pull i j (-q) x, ?_⟩
    have hp : pull i j q (pull i j (-q) x) = x := by
      funext k
      by_cases hk : k = i
      · simp [pull, hk, h.ne']
      · simp [pull, hk]
    unfold combine
    rw [pairing h.ne, hp]
    exact hx
  diag k := by
    by_cases hk : k = j
    · subst k; simp [changeRows, F.diag, F.triangular _ _ h]
    · simp [changeRows, hk, F.diag]
  triangular k l hkl := by
    by_cases hk : k = j
    · subst k
      simp [changeRows, F.triangular _ _ hkl, F.triangular _ _ (h.trans hkl)]
    · simp [changeRows, hk, F.triangular _ _ hkl]
  pos := F.pos
  form x := by
    have e : combine (changeRows i j q F.row) x = combine F.row (pull i j q x) :=
      pairing h.ne q _ _
    rw [e, F.form]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have he := pairing h.ne q (fun k => F.μ k l) x
    simp only [zsmul_eq_mul] at he
    exact congrArg (fun y : ℝ => F.D l * y^2) he.symm

private def swapD (i j : Idx d) (k : Idx d) : ℝ :=
  let s := F.D j + (F.μ j i)^2 * F.D i
  if k = i then s else if k = j then F.D i * F.D j / s else F.D k

private def swapM (i j : Idx d) (k l : Idx d) : ℝ :=
  let t := F.μ j i
  let s := F.D j + t^2 * F.D i
  let u := F.μ (Equiv.swap i j k)
  if l = i then (t * F.D i * u i + F.D j * u j) / s
  else if l = j then u i - t * u j else u l

private theorem pivot_pos (i j : Idx d) : 0 < F.D j + (F.μ j i)^2 * F.D i :=
  add_pos_of_pos_of_nonneg (F.pos _) (mul_nonneg (sq_nonneg _) (F.pos _).le)

private theorem swap_sum (i j : Idx d) (x : Coordinates d) (u : Idx d → ℝ) :
    (∑ k, (x k : ℝ) * u (Equiv.swap i j k)) = ∑ k, (x (Equiv.swap i j k) : ℝ) * u k := by
  rw [← Equiv.sum_comp (Equiv.swap i j) (fun k => (x k : ℝ) * u (Equiv.swap i j k))]
  simp

private theorem swap_components (h : i ≠ j) (x : Coordinates d) :
    let y := component F.μ (x ∘ Equiv.swap i j)
    let t := F.μ j i
    let s := F.D j + t^2 * F.D i
    component (F.swapM i j) x i = (t * F.D i * y i + F.D j * y j) / s ∧
    component (F.swapM i j) x j = y i - t * y j := by
  dsimp only [component, Function.comp_apply]
  rw [← swap_sum i j x (fun k => F.μ k i), ← swap_sum i j x (fun k => F.μ k j)]
  constructor
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    simp only [swapM, if_true]
    ring
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [swapM, if_neg h.symm, if_true]
    ring

private theorem rotate (u v A B t : ℝ) (h : 0 < B + t^2*A) :
    (B + t^2*A) * ((t*A*u + B*v)/(B+t^2*A))^2 +
        (A*B/(B+t^2*A)) * (u-t*v)^2 = A*u^2 + B*v^2 := by
  field_simp
  ring

private theorem swapped_form (h : i ≠ j) (x : Coordinates d) :
    energy n a (combine (F.row ∘ Equiv.swap i j) x) =
      ∑ k, F.swapD i j k * (component (F.swapM i j) x k)^2 := by
  have e : combine (F.row ∘ Equiv.swap i j) x = combine F.row (x ∘ Equiv.swap i j) := by
    unfold combine
    rw [← Equiv.sum_comp (Equiv.swap i j) (fun k => x k • (F.row ∘ Equiv.swap i j) k)]
    simp
  rw [e, F.form]
  symm
  apply sum_pair h
  · intro k hi hj
    have heq : component (F.swapM i j) x k = component F.μ (x ∘ Equiv.swap i j) k := by
      simpa only [component, swapM, if_neg hi, if_neg hj, Function.comp_apply] using
        swap_sum i j x (fun l => F.μ l k)
    rw [heq]
    simp [swapD, hi, hj]
  · obtain ⟨e1, e2⟩ := F.swap_components h x
    rw [e1, e2]
    simp only [swapD, if_true, if_neg h.symm]
    exact rotate _ _ _ _ _ (F.pivot_pos i j)

def exchange (h : i.val + 1 = j.val) : Frame n d a where
  row := F.row ∘ Equiv.swap i j
  μ := F.swapM i j
  D := F.swapD i j
  degree k := F.degree _
  span u hu := by
    obtain ⟨x, hx⟩ := F.span u hu
    refine ⟨x ∘ Equiv.swap i j, ?_⟩
    exact (Equiv.sum_comp (Equiv.swap i j) (fun k => x k • F.row k)).trans hx
  diag k := by
    have hij : i < j := Fin.lt_def.mpr (by omega)
    by_cases hi : k = i
    · subst k
      simp only [swapM, if_true, Equiv.swap_apply_left, F.diag, mul_one]
      rw [div_eq_iff (F.pivot_pos i j).ne']
      ring
    by_cases hj : k = j
    · subst k
      simp [swapM, hi, F.diag, F.triangular _ _ hij]
    · simp [swapM, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj, F.diag]
  triangular k l hkl := by
    have hij : i < j := Fin.lt_def.mpr (by omega)
    by_cases hl : l = i
    · subst l
      have hkj := hkl.trans hij
      simp [swapM, Equiv.swap_apply_of_ne_of_ne hkl.ne hkj.ne,
        F.triangular _ _ hkl, F.triangular _ _ hkj]
    by_cases hl' : l = j
    · subst l
      by_cases hk : k = i
      · subst k; simp [swapM, hl, F.diag]
      · have hki : k < i := by
          change k.val < j.val at hkl
          have hne := mt Fin.ext hk
          exact Fin.lt_def.mpr (by omega)
        simp [swapM, hl, Equiv.swap_apply_of_ne_of_ne hk hkl.ne, F.triangular _ _ hki,
          F.triangular _ _ hkl]
    have hk : Equiv.swap i j k < l := by
      change k.val < l.val at hkl
      have hne := mt Fin.ext hl'
      rw [Equiv.swap_apply_def]
      split_ifs with hk hi
      · subst k; exact Fin.lt_def.mpr (by omega)
      · subst k; exact Fin.lt_def.mpr (by omega)
      · exact hkl
    simp [swapM, hl, hl', F.triangular _ _ hk]
  pos k := by
    simp only [swapD]
    split
    · exact F.pivot_pos i j
    split
    · exact div_pos (mul_pos (F.pos i) (F.pos j)) (F.pivot_pos i j)
    · exact F.pos k
  form := F.swapped_form (Fin.ne_of_val_ne (by omega))

def mass : ℝ := ∏ k, F.D k
def potential : ℝ := ∏ k, F.D k ^ (d-k.val)

theorem exchange_mass (h : i.val + 1 = j.val) : (F.exchange h).mass = F.mass := by
  have hij : i ≠ j := Fin.ne_of_val_ne (by omega)
  unfold mass
  rw [prod_pair hij, prod_pair hij F.D]
  congr 1
  · refine Finset.prod_congr rfl (fun k hk => ?_)
    obtain ⟨hj, hk⟩ := Finset.mem_erase.mp hk
    obtain ⟨hi, _⟩ := Finset.mem_erase.mp hk
    simp [exchange, swapD, hi, hj]
  · simp only [exchange, swapD, if_true, if_neg hij.symm]
    exact mul_div_cancel₀ _ (F.pivot_pos i j).ne'

theorem exchange_le (h : i.val + 1 = j.val) (hd : 2 * F.D j < F.D i)
    (ht : |F.μ j i| ≤ 1/2) :
    (F.exchange h).potential ≤ 3/4 * F.potential ∧
      ∀ B, (∀ k, F.D k ≤ B) → ∀ k, (F.exchange h).D k ≤ B := by
  have hij : i ≠ j := Fin.ne_of_val_ne (by omega)
  let G := F.exchange h
  have hg : G.D i ≤ 3/4 * F.D i := by
    have hm : F.μ j i ^ 2 ≤ 1/4 := by
      have he := pow_le_pow_left₀ (abs_nonneg _) ht 2
      rw [sq_abs] at he
      linarith
    simp only [G, exchange, swapD, if_true]
    linarith [mul_le_mul_of_nonneg_right hm (F.pos i).le]
  have hj : G.D i * G.D j = F.D i * F.D j := by
    simp only [G, exchange, swapD, if_true, if_neg hij.symm]
    exact mul_div_cancel₀ _ (F.pivot_pos i j).ne'
  have hu (k) (hki : k ≠ i) (hkj : k ≠ j) : G.D k = F.D k := by
    simp [G, exchange, swapD, hki, hkj]
  constructor
  · let s := (Finset.univ.erase i).erase j
    have hs : (∏ k ∈ s, G.D k ^ (d-k.val)) = ∏ k ∈ s, F.D k ^ (d-k.val) := by
      refine Finset.prod_congr rfl (fun k hk => ?_)
      rw [hu k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1]
    have hpair (V : Frame n d a) :
        V.D i ^ (d-i.val) * V.D j ^ (d-j.val) = V.D i * (V.D i * V.D j)^(d-j.val) := by
      rw [show d-i.val = d-j.val+1 by omega, pow_succ', mul_pow, mul_assoc]
    change G.potential ≤ 3/4 * F.potential
    unfold potential
    rw [prod_pair hij, prod_pair hij (fun k => F.D k ^ (d-k.val)),
      hs, hpair G, hpair F, hj, mul_left_comm (3/4:ℝ), ← mul_assoc (3/4:ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg
      (pow_nonneg (mul_pos (F.pos i) (F.pos j)).le _))
      (Finset.prod_nonneg fun k _ => pow_nonneg (F.pos k).le _)
  · intro B hB k
    change G.D k ≤ B
    by_cases hi : k = i
    · subst k; linarith [hB i, F.pos i]
    by_cases he : k = j
    · subst k
      refine le_trans ?_ (hB i)
      apply le_of_mul_le_mul_left _ (G.pos i)
      rw [hj, mul_comm (G.D i)]
      exact mul_le_mul_of_nonneg_left (by
        simp only [G, exchange, swapD, if_true]
        exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (F.pos _).le)) (F.pos i).le
    · exact (hu k hi he).le.trans (hB k)

/-- 按行从上往下，每行从右往左。每个坐标只处理一次。 -/
def position (j i : Idx d) := j.val * (d+1) + (d-i.val)

theorem earlier {l k : Idx d} (h : l < j) :
    position l k < position j i := by
  have hle := Nat.mul_le_mul_right (d+1) (show l.val + 1 ≤ j.val from h)
  rw [Nat.add_mul, one_mul] at hle
  unfold position
  omega

theorem within (j i : Idx d) : position j i < (d+1)^2 := by
  have hle := Nat.mul_le_mul_right (d+1) (show j.val + 1 ≤ d+1 from j.isLt)
  rw [Nat.add_mul, one_mul] at hle
  rw [sq]
  unfold position
  omega

def cleanAt (t : ℕ) : Frame n d a :=
  let j : Idx d := ⟨t / (d+1) % (d+1), Nat.mod_lt _ (by omega)⟩
  let i : Idx d := ⟨d - t % (d+1), by omega⟩
  if h : i < j then F.reduceRow h (round (F.μ j i)) else F

theorem cleanAt_eq (h : i < j) :
    F.cleanAt (position j i) = F.reduceRow h (round (F.μ j i)) := by
  have hr : d-i.val < d+1 := by omega
  have hj : position j i / (d+1) = j.val := by
    rw [position, add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
  have hi : position j i % (d+1) = d-i.val := by
    rw [position, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
  have h1 : (⟨position j i / (d+1) % (d+1), Nat.mod_lt _ (by omega)⟩ : Idx d) = j :=
    Fin.ext ((congrArg (· % (d+1)) hj).trans (Nat.mod_eq_of_lt j.isLt))
  have h2 : (⟨d - position j i % (d+1), by omega⟩ : Idx d) = i := by
    apply Fin.ext
    dsimp only
    rw [hi, Nat.sub_sub_self (Nat.le_of_lt_succ i.isLt)]
  simp only [cleanAt, h1, h2, dif_pos h]

theorem cleanAt_cases {t : ℕ} (ht : t < (d+1)^2) :
    F.cleanAt t = F ∨ ∃ i j : Idx d, ∃ h : i < j, t = position j i ∧
      F.cleanAt t = F.reduceRow h (round (F.μ j i)) := by
  let j : Idx d := ⟨t / (d+1) % (d+1), Nat.mod_lt _ (by omega)⟩
  let i : Idx d := ⟨d - t % (d+1), by omega⟩
  have hj : t / (d+1) < d+1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [← sq])
  by_cases h : i < j
  · right
    have he : t = position j i := by
      have hi := Nat.mod_lt t (show 0 < d+1 by omega)
      simp only [position, i, j, Nat.mod_eq_of_lt hj, Nat.sub_sub_self (by omega : t % (d+1) ≤ d)]
      rw [mul_comm, add_comm, Nat.mod_add_div]
    exact ⟨i, j, h, he, he.symm ▸ F.cleanAt_eq h⟩
  · left
    exact dif_neg h

def sweep : ℕ → Frame n d a
  | 0 => F
  | t+1 => (sweep t).cleanAt t

theorem sweep_D {t : ℕ} (ht : t ≤ (d+1)^2) : (F.sweep t).D = F.D := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sweep]
    rcases (F.sweep t).cleanAt_cases ht with he | ⟨i, j, h, _, he⟩ <;> rw [he] <;>
      exact ih (by omega)

def SmallBefore (t : ℕ) : Prop := ∀ j i : Idx d, i < j → position j i < t → |F.μ j i| ≤ 1/2

theorem sweep_small {t : ℕ} (ht : t ≤ (d+1)^2) : (F.sweep t).SmallBefore t := by
  induction t with
  | zero => exact fun _ _ _ h => (Nat.not_lt_zero _ h).elim
  | succ t ih =>
    intro j i hij hp
    rw [sweep]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hp) with he | he
    · rw [← he, cleanAt_eq _ hij]
      simpa [reduceRow, changeRows, diag, zsmul_eq_mul] using
        abs_sub_round ((F.sweep (position j i)).μ j i)
    have hs := ih (by omega) j i hij he
    rcases (F.sweep t).cleanAt_cases ht with hr | ⟨l, k, h, heq, hr⟩ <;> rw [hr]
    · exact hs
    by_cases hk : j = k
    · subst k
      have hli : l < i := by
        unfold position at he heq
        exact Fin.lt_def.mpr (by omega)
      simpa [reduceRow, changeRows, (F.sweep t).triangular _ _ hli] using hs
    · simpa [reduceRow, changeRows, hk] using hs

def clean : Frame n d a := F.sweep ((d+1)^2)

theorem clean_D : F.clean.D = F.D := F.sweep_D le_rfl

theorem clean_small (h : i < j) : |F.clean.μ j i| ≤ 1/2 :=
  F.sweep_small le_rfl j i h (within j i)

theorem small_row {t : ℕ} (hs : F.SmallBefore t)
    (hu : ∀ l : Idx d, position i l < t) (l : Idx d) : |F.μ i l| ≤ 1 := by
  rcases lt_trichotomy l i with h|h|h
  · exact (hs i l h (hu l)).trans (by norm_num)
  · subst l; simp [F.diag]
  · simp [F.triangular _ _ h]

theorem sweep_bound {B : ℝ} (hB : 1 ≤ B) (hu : ∀ k l, |F.μ k l| ≤ B)
    {t : ℕ} (ht : t ≤ (d+1)^2) (k l : Idx d) :
    |(F.sweep t).μ k l| ≤ 3^t * B := by
  induction t generalizing k l with
  | zero => simpa [sweep] using hu k l
  | succ t ih =>
    have ht' : t ≤ (d+1)^2 := by omega
    have hh := ih ht' k l
    have hb : 1 ≤ (3:ℝ)^t * B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hB
    rw [sweep, pow_succ', mul_assoc]
    rcases (F.sweep t).cleanAt_cases ht with he | ⟨i, j, hij, heq, he⟩ <;> rw [he]
    · linarith
    by_cases hk : k = j
    · subst k
      have hl := small_row _ (F.sweep_small ht') (i := i)
        (fun l => heq.symm ▸ earlier (i := i) (k := l) hij) l
      simp only [reduceRow, changeRows, if_true, zsmul_eq_mul]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have hq : |(round ((F.sweep t).μ j i) : ℝ)| ≤ 2 * (3^t * B) := by
        have hr := abs_sub_round ((F.sweep t).μ j i)
        have hji := ih ht' j i
        rw [abs_le] at hr hji ⊢
        constructor <;> linarith
      linarith [mul_le_mul hq hl (abs_nonneg _) (by linarith : 0 ≤ 2 * ((3:ℝ)^t * B))]
    · simp only [reduceRow, changeRows, if_neg hk]
      linarith

def improve (k : Fin d) : Frame n d a :=
  F.clean.exchange (i := k.castSucc) (j := k.succ) rfl

theorem improve_spec (k : Fin d) (h : 2 * F.D k.succ < F.D k.castSucc) :
    (F.improve k).mass = F.mass ∧ (F.improve k).potential ≤ 3/4 * F.potential ∧
    ∀ B, (∀ l, F.D l ≤ B) → ∀ l, (F.improve k).D l ≤ B := by
  have he : k.castSucc.val + 1 = k.succ.val := rfl
  have hd : 2 * F.clean.D k.succ < F.clean.D k.castSucc := by rw [F.clean_D]; exact h
  have hx := F.clean.exchange_le he hd (F.clean_small k.castSucc_lt_succ)
  have hm := F.clean.exchange_mass he
  unfold improve
  simp only [mass, potential, F.clean_D] at hx hm ⊢
  exact ⟨hm, hx⟩

def weightBits (d w : ℕ) := w*d*(d+1)
def limit (d w : ℕ) := 3 * (2*weightBits d w + 1)

theorem potential_pos : 0 < F.potential :=
  Finset.prod_pos fun k _ => pow_pos (F.pos k) _

theorem weight_bound {w : ℕ} (hB : ∀ k, F.D k ≤ 2^w) (e : Idx d → ℕ)
    (he : ∀ k, e k ≤ d) :
    (∏ k, F.D k ^ e k) ≤ 2^weightBits d w := by
  calc
    _ ≤ ∏ _k : Idx d, ((2:ℝ)^w)^d := by
      refine Finset.prod_le_prod (fun k _ => pow_nonneg (F.pos k).le _) (fun k _ => ?_)
      exact (pow_le_pow_left₀ (F.pos k).le (hB k) _).trans
        (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (he k))
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul, weightBits, mul_assoc]

theorem potential_lower {w : ℕ} (hB : ∀ k, F.D k ≤ 2^w) (hm : 1 ≤ F.mass) :
    1 ≤ F.potential * 2^weightBits d w := by
  have hu := F.weight_bound hB Fin.val (fun k => Nat.le_of_lt_succ k.isLt)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu F.potential_pos.le)
  calc
    1 ≤ F.mass^d := one_le_pow₀ hm
    _ = _ := by
      unfold mass potential
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro k _
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ k.isLt)]

def bad : Finset (Fin d) :=
  Finset.univ.filter fun k => 2 * F.D k.succ < F.D k.castSucc

def advance : Frame n d a :=
  if h : F.bad.Nonempty then F.improve (F.bad.min' h) else F

theorem advance_spec (hr : ¬ F.Reduced) :
    F.advance.mass = F.mass ∧ F.advance.potential ≤ 3/4 * F.potential ∧
    ∀ B, (∀ k, F.D k ≤ B) → ∀ k, F.advance.D k ≤ B := by
  have hb : F.bad.Nonempty := by
    unfold Reduced at hr
    push Not at hr
    obtain ⟨k, hk⟩ := hr
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  rw [advance, dif_pos hb]
  exact F.improve_spec _ (Finset.mem_filter.mp (F.bad.min'_mem hb)).2

theorem advance_fixed (hr : F.Reduced) : F.advance = F := by
  have hb : ¬ F.bad.Nonempty := by
    rintro ⟨k, hk⟩
    exact (hr k).not_gt (Finset.mem_filter.mp hk).2
  rw [advance, dif_neg hb]

private theorem run_bound {w : ℕ} (hB : ∀ k, F.D k ≤ 2^w) (t : ℕ)
    (hr : ¬ (advance^[t] F).Reduced) :
    (advance^[t] F).mass = F.mass ∧ (∀ k, (advance^[t] F).D k ≤ 2^w) ∧
      (advance^[t] F).potential ≤ (3/4)^t * F.potential := by
  induction t with
  | zero => simpa using hB
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at hr ⊢
    have hn : ¬ (advance^[t] F).Reduced := by
      intro h
      rw [advance_fixed _ h] at hr
      exact hr h
    obtain ⟨he, hb, hp⟩ := ih hn
    obtain ⟨hm, hdec, hu⟩ := advance_spec _ hn
    refine ⟨hm.trans he, hu _ hb, hdec.trans ?_⟩
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left hp (by norm_num)

private theorem decay (e : ℕ) :
    (3/4:ℝ)^(3*(2*e+1)) * 2^e * 2^e < 1 := by
  rw [mul_assoc, ← pow_add, ← two_mul, pow_mul]
  calc
    _ ≤ (2⁻¹ : ℝ)^(2*e+1) * 2^(2*e) := by gcongr; norm_num
    _ = 2⁻¹ := by rw [pow_succ', inv_pow, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    _ < 1 := by norm_num

theorem terminate {w : ℕ} (hB : ∀ k, F.D k ≤ 2^w) (hm : 1 ≤ F.mass) :
    (advance^[limit d w] F).Reduced := by
  by_contra hr
  obtain ⟨he, hb, hp⟩ := F.run_bound hB _ hr
  have hlow := potential_lower _ hb (he.symm ▸ hm)
  have hu := F.weight_bound hB (fun k => d-k.val) (fun _ => Nat.sub_le _ _)
  have hle : (advance^[limit d w] F).potential ≤ (3/4)^(limit d w) * 2^weightBits d w :=
    hp.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  exact (decay (weightBits d w)).not_ge
    (hlow.trans (mul_le_mul_of_nonneg_right hle (by positivity)))

end Frame
end
end Reduction
end OMA.S_mo_188253

namespace OMA.S_mo_188253.Reduction

open Polynomial Relations

noncomputable section

namespace Init

abbrev Form := ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ

def pivot (B : Form) (v : ℂ) : ℝ := 1 + B v v

def next (B : Form) (v : ℂ) : Form :=
  B - (pivot B v)⁻¹ • (B v).smulRight (B v)

theorem next_apply (B : Form) (v z w : ℂ) :
    next B v z w = B z w - (B v z * B v w) / pivot B v := by
  simp [next, div_eq_inv_mul]

private theorem square (B : Form) (hs : ∀ z w, B z w = B w z)
    (v z : ℂ) (hp : 0 < pivot B v) (t : ℝ) :
    t^2 + B (z + t • v) (z + t • v) =
      pivot B v * (t + B v z / pivot B v)^2 + next B v z z := by
  rw [next_apply]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hs z v]
  unfold pivot at *
  field_simp
  ring

def residual (a : ℕ → ℂ) : ℕ → Form
  | 0 => innerₗ ℂ
  | j+1 => next (residual a j) (a j)

variable (a : ℕ → ℂ)

theorem symm (j : ℕ) (z w : ℂ) : residual a j z w = residual a j w z := by
  induction j with
  | zero => simp only [residual, innerₗ_apply_apply]; exact real_inner_comm w z
  | succ j ih => rw [residual, next_apply, next_apply, ih, mul_comm]

theorem bounds (j : ℕ) (z : ℂ) : 0 ≤ residual a j z z ∧ residual a j z z ≤ ‖z‖^2 := by
  induction j generalizing z with
  | zero => simp [residual]
  | succ j ih =>
    have hp : 0 < pivot (residual a j) (a j) :=
      add_pos_of_pos_of_nonneg one_pos (ih _).1
    let t := -(residual a j (a j) z / pivot (residual a j) (a j))
    have h := square _ (symm a j) (a j) z hp t
    have hz : t + residual a j (a j) z / pivot (residual a j) (a j) = 0 :=
      neg_add_cancel _
    rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at h
    rw [residual]
    refine ⟨h ▸ add_nonneg (sq_nonneg t) (ih (z + t • a j)).1, ?_⟩
    rw [next_apply]
    exact (sub_le_self _ (div_nonneg (mul_self_nonneg _) hp.le)).trans (ih _).2

def D (j : ℕ) : ℝ := pivot (residual a j) (a j)

theorem D_ge (j : ℕ) : 1 ≤ D a j :=
  le_add_of_nonneg_right (bounds a j _).1

theorem D_le (j : ℕ) : D a j ≤ 1 + ‖a j‖^2 :=
  add_le_add le_rfl (bounds a j _).2

variable {d n : ℕ}

def mu (i j : Idx d) : ℝ :=
  (if i = j then 1 else 0) + if j < i then residual a j (a j) (a i) / D a j else 0

def tail (x : Coordinates d) (k : ℕ) : ℂ :=
  ∑ i, if k ≤ i.val then (x i : ℝ) • a i else 0

private theorem tail_step (x : Coordinates d) (j : Idx d) :
    tail a x j = tail a x (j.val+1) + (x j : ℝ) • a j := by
  have h (i : Idx d) : (if j.val ≤ i.val then (x i : ℝ) • a i else 0) =
      (if j.val+1 ≤ i.val then (x i : ℝ) • a i else 0) +
      (if i = j then (x i : ℝ) • a i else 0) := by
    by_cases he : i = j
    · subst i; simp
    have := mt Fin.ext he
    simp [he, show j.val ≤ i.val ↔ j.val+1 ≤ i.val by omega]
  unfold tail
  simp_rw [h, Finset.sum_add_distrib]
  simp

private theorem comp_eq (x : Coordinates d) (j : Idx d) :
    component (mu a) x j = x j + residual a j (a j) (tail a x (j.val+1)) / D a j := by
  unfold component mu tail
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, map_sum, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : j < i
  · simp only [if_pos h, if_pos (show j.val + 1 ≤ i.val from h), map_smul, smul_eq_mul, mul_div_assoc]
  · simp [h, show ¬j.val + 1 ≤ i.val from h]

def remEnergy (x : Coordinates d) (k : ℕ) : ℝ :=
  residual a k (tail a x k) (tail a x k)

private theorem telescoping (x : Coordinates d) :
    (∑ j, (x j : ℝ)^2) + ‖tail a x 0‖^2 =
      ∑ j : Idx d, D a j * (component (mu a) x j)^2 := by
  have h (j : Idx d) :
      D a j * (component (mu a) x j)^2 = (x j : ℝ)^2 +
        (remEnergy a x j - remEnergy a x (j.val+1)) := by
    rw [comp_eq]
    unfold remEnergy
    rw [← add_sub_assoc, tail_step, square _ (symm a j) _ _ (lt_of_lt_of_le one_pos (D_ge a j)), residual]
    unfold D
    ring
  simp_rw [h, Finset.sum_add_distrib]
  have ht : tail a x (d+1) = 0 := by
    exact Finset.sum_eq_zero fun i _ => if_neg (Nat.not_le_of_lt i.isLt)
  rw [Fin.sum_univ_eq_sum_range (fun k => remEnergy a x k - remEnergy a x (k+1)),
    Finset.sum_range_sub']
  simp [remEnergy, ht, residual]

def row (i : Idx d) : ℤ[X] := X ^ i.val

theorem span (u : ℤ[X]) (hu : u.natDegree ≤ d) : ∃ x : Coordinates d, combine row x = u := by
  refine ⟨fun i => u.coeff i.val, ?_⟩
  have h := (u.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hu)).symm
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa [combine, row, Polynomial.smul_eq_C_mul] using h

theorem coeff (x : Coordinates d) (j : Idx d) : (combine row x).coeff j.val = x j := by
  simp only [combine, row, finsetSum_coeff, coeff_smul, coeff_X_pow, Fin.val_inj]
  simp

theorem coeff_high (x : Coordinates d) {k : ℕ} (hk : d < k) :
    (combine row x).coeff k = 0 := by
  simp only [combine, row, finsetSum_coeff, coeff_smul, coeff_X_pow]
  exact Finset.sum_eq_zero fun i _ => by rw [if_neg (by omega : k ≠ i.val), smul_zero]

theorem sample_eq (x : Coordinates d) : sample a (combine row x) = tail a x 0 := by
  let u := combine row x
  have hd : u.natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.mpr (fun _ h => coeff_high x h)
  unfold sample
  rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hd))
    (fun j _ hj => by
      rw [coeff_eq_zero_of_natDegree_lt (show (combine row x).natDegree < j from
        Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hj)))]
      simp), ← Fin.sum_univ_eq_sum_range]
  simp [tail, coeff]

private theorem energy_eq (hd : d ≤ n) (x : Coordinates d) :
    energy n a (combine row x) = ∑ j : Idx d, D a j * (component (mu a) x j)^2 := by
  rw [← telescoping, energy, sample_eq]
  congr 1
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hd))
    (fun j _ hj => by
      rw [coeff_high x (Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hj)))]
      simp), ← Fin.sum_univ_eq_sum_range]
  simp [coeff]

def frame (hd : d ≤ n) : Frame n d a where
  row := row
  μ := mu a
  D i := D a i
  degree i := by simpa [row] using Nat.le_of_lt_succ i.isLt
  span := span
  diag i := by simp [mu]
  triangular i j hij := by simp [mu, hij.ne, hij.not_gt]
  pos i := lt_of_lt_of_le one_pos (D_ge a _)
  form := energy_eq a hd

theorem mass_ge (hd : d ≤ n) : 1 ≤ (frame a hd).mass :=
  Finset.one_le_prod (fun i _ => D_ge a i)

end Init
end
end OMA.S_mo_188253.Reduction

namespace OMA.S_mo_188253.Grid

open Polynomial Relations Reduction
noncomputable section

variable {f : ℤ[X]} {b : Index}

def sampleBits (N : ℕ) := precisionBits N + 2*N*N + 1
def diagonalBits (N : ℕ) := sampleBits N * 2 + 1

theorem powers_bound (hf : f.Monic) (hb : b ∈ locations f) {i : ℕ} (hi : i ≤ f.natDegree) :
    ‖powers f b i‖ ≤ 2^sampleBits (word f).length := by
  obtain ⟨z, hz, ha⟩ := samples_valid hf b hb
  let N := (word f).length
  have hz' : ‖z‖ ≤ 2^(2*N) := (root_bound hf hz).trans (radius_length _)
  have hi' : i ≤ N := hi.trans (degree_length f).le
  let A := (2:ℝ)^(precisionBits N + 2*N*N)
  have hA : 1 ≤ A := one_le_pow₀ (by norm_num)
  refine (norm_le_norm_sub_add _ ((scale N : ℂ) * z^i)).trans ?_
  rw [norm_sub_rev, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by unfold scale; positivity)]
  calc
    _ ≤ 1 + scale N * ((2:ℝ)^(2*N))^N := by
      refine add_le_add (ha i hi) (mul_le_mul_of_nonneg_left ?_ (by unfold scale; positivity))
      exact (pow_le_pow_left₀ (norm_nonneg _) hz' _).trans
        (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hi')
    _ = 1 + A := by rw [← pow_mul, scale, ← pow_add]
    _ ≤ A + A := add_le_add hA le_rfl
    _ = _ := by rw [← two_mul, sampleBits, pow_succ']

theorem diag_bound (hf : f.Monic) (hb : b ∈ locations f) {d : ℕ}
    (hd : d ≤ f.natDegree) (i : Idx d) :
    (Init.frame (powers f b) hd).D i ≤ 2^diagonalBits (word f).length := by
  have hp := powers_bound hf hb ((Nat.le_of_lt_succ i.isLt).trans hd)
  refine (Init.D_le _ _).trans ?_
  rw [diagonalBits, pow_succ' (2 : ℝ) (sampleBits (word f).length * 2), pow_mul, two_mul]
  exact add_le_add (one_le_pow₀ (one_le_pow₀ (by norm_num)))
    (pow_le_pow_left₀ (norm_nonneg _) hp 2)

def basis (f : ℤ[X]) (b : Index) (d : ℕ) (hd : d ≤ f.natDegree) :=
  Frame.advance^[Frame.limit d (diagonalBits (word f).length)] (Init.frame (powers f b) hd)

def vectors (f : ℤ[X]) (b : Index) (d : ℕ) : ℤ[X] :=
  if hd : d ≤ f.natDegree then (basis f b d hd).row 0 else 0

theorem stage (hf : f.Monic) : Stage f (vectors f) := by
  intro b hb
  have hr (d) (hd : d ≤ f.natDegree) : (basis f b d hd).Reduced :=
    Frame.terminate _ (diag_bound hf hb hd) (Init.mass_ge _ hd)
  constructor
  · intro d hd
    rw [vectors, dif_pos hd]
    exact Frame.first_ne_zero _
  · intro d hd
    rw [vectors, dif_pos hd]
    exact Frame.degree _ _
  · intro d hd
    rw [vectors, dif_pos hd]
    exact Frame.estimate _ (hr d hd)

def labels (f : ℤ[X]) (hf : f.Monic) : Finset ℚ[X] :=
  Finset.univ.image fun b : ↥(locations f) => label (result hf (stage hf) b)

theorem labels_card (hf : f.Monic) : (labels f hf).card = factorCount f :=
  grid_count hf (stage hf)

end
end OMA.S_mo_188253.Grid

namespace OMA.S_mo_188253.Reduction
open Polynomial Relations

noncomputable section
variable {n d : ℕ} {a : ℕ → ℂ}
namespace Frame

variable (F : Frame n d a)

def unit (i : Idx d) : Coordinates d := fun k => if k = i then 1 else 0

theorem combine_unit (i : Idx d) : combine F.row (unit i) = F.row i := by
  simp [combine, unit, ite_smul]

theorem component_unit (i j : Idx d) : component F.μ (unit i) j = F.μ i j := by
  simp [component, unit, ite_mul]

theorem row_energy (i : Idx d) :
    energy n a (F.row i) = ∑ j, F.D j * F.μ i j ^ 2 := by
  simpa only [F.combine_unit, F.component_unit] using F.form (unit i)

theorem energy_bound {A B : ℝ} (hB : ∀ j, F.D j ≤ B) (hu : ∀ k l, |F.μ k l| ≤ A)
    (i : Idx d) : energy n a (F.row i) ≤ (d+1 : ℝ) * (B * A^2) := by
  rw [F.row_energy]
  calc
    _ ≤ ∑ _j : Idx d, B * A^2 := by
      refine Finset.sum_le_sum fun j _ => mul_le_mul (hB j) ?_ (sq_nonneg _) ((F.pos j).le.trans (hB j))
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu i j) _
    _ = _ := by simp

def Stable (w : ℕ) : Prop :=
  1 ≤ F.mass ∧ (∀ j, F.D j ≤ 2^w) ∧
  ∀ i, energy n a (F.row i) ≤ (d+1 : ℝ) * 2^w

theorem stable_advance {w : ℕ} (hs : F.Stable w) : F.advance.Stable w := by
  by_cases hr : F.Reduced
  · rwa [F.advance_fixed hr]
  obtain ⟨hm, _, hu⟩ := F.advance_spec hr
  refine ⟨hm.symm ▸ hs.1, hu _ hs.2.1, ?_⟩
  intro i
  have hb : ∀ j, F.clean.D j ≤ 2^w := by rw [F.clean_D]; exact hs.2.1
  have hc : ∀ k l, |F.clean.μ k l| ≤ 1 := fun k l =>
    small_row _ (F.sweep_small le_rfl) (within k) l
  unfold advance
  split
  · simpa only [improve, exchange, Function.comp_apply, one_pow, mul_one] using
      F.clean.energy_bound hb hc
        (Equiv.swap (F.bad.min' (by assumption)).castSucc (F.bad.min' (by assumption)).succ i)
  · exact hs.2.2 i

theorem stable_iter {w : ℕ} (hs : F.Stable w) (t : ℕ) :
    (advance^[t] F).Stable w := by
  induction t with
  | zero => exact hs
  | succ t ih => rw [Function.iterate_succ_apply']; exact stable_advance _ ih

theorem stable_lower {w : ℕ} (hs : F.Stable w) (i : Idx d) : 1 ≤ F.D i * 2^(w*d) := by
  have hu : (∏ j ∈ Finset.univ.erase i, F.D j) ≤ (2:ℝ)^(w*d) := by
    calc
      _ ≤ ∏ _j ∈ Finset.univ.erase i, (2:ℝ)^w :=
        Finset.prod_le_prod (fun j _ => (F.pos j).le) (fun j _ => hs.2.1 j)
      _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, pow_mul]
  refine le_trans hs.1 ?_
  unfold mass
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact mul_le_mul_of_nonneg_left hu (F.pos i).le

def muBits (d w : ℕ) := w*d + (d+w)
def sweepBits (d w : ℕ) := 2*(d+1)^2 + muBits d w

theorem stable_mu {w : ℕ} (hs : F.Stable w) (i j : Idx d) :
    |F.μ i j| ≤ 2^muBits d w := by
  have hd : (d:ℝ)+1 ≤ 2^d := by exact_mod_cast d.lt_two_pow_self
  have hu : F.D j * F.μ i j ^ 2 ≤ 2^d * 2^w := by
    have h := hs.2.2 i
    rw [F.row_energy] at h
    exact (Finset.single_le_sum (f := fun l => F.D l * F.μ i l ^ 2)
      (fun l _ => mul_nonneg (F.pos l).le (sq_nonneg _)) (Finset.mem_univ j)).trans
        (h.trans (mul_le_mul_of_nonneg_right hd (by positivity)))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs]
  calc
    _ ≤ (F.D j * 2^(w*d)) * F.μ i j ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (F.stable_lower hs j)
    _ = 2^(w*d) * (F.D j * F.μ i j ^ 2) := by ring
    _ ≤ 2^(w*d) * (2^d * 2^w) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = (2:ℝ)^muBits d w := by rw [muBits, pow_add, pow_add (2:ℝ) d w]
    _ ≤ _ := le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)

theorem stable_sweep {w : ℕ} (hs : F.Stable w) {t : ℕ} (ht : t ≤ (d+1)^2) (i j : Idx d) :
    |(F.sweep t).μ i j| ≤ 2^sweepBits d w := by
  refine (F.sweep_bound (one_le_pow₀ (by norm_num)) (F.stable_mu hs) ht i j).trans ?_
  rw [sweepBits, pow_add, pow_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (3:ℝ) ≤ 2^2) t).trans
    (pow_le_pow_right₀ (by norm_num) ht)

end Frame

theorem Init.energy_row (a : ℕ → ℂ) (hd : d ≤ n) (i : Idx d) :
    energy n a ((Init.frame a hd).row i) = 1 + ‖a i‖^2 := by
  have he := Init.energy_eq a hd (Frame.unit i)
  have ht := Init.telescoping a (Frame.unit i)
  have hc : combine Init.row (Frame.unit i) = Init.row i :=
    Frame.combine_unit (Init.frame a hd) i
  rw [hc, ← ht] at he
  change energy n a (Init.row i) = _
  rw [he]
  simp [Init.tail, Frame.unit, ite_pow, ite_smul]

end
end OMA.S_mo_188253.Reduction

namespace OMA.S_mo_188253.Reduction.Frame
open Polynomial Relations

noncomputable section
variable {n d : ℕ} {a : ℕ → ℂ} (F : Frame n d a)

abbrev ZR := (⊥ : Subring ℝ)

/-- 将二次型乘以 L 后取整数值。极化时再乘 2，避免除法。 -/
def IntegralEnergy (n d : ℕ) (a : ℕ → ℂ) (L : ℝ) : Prop :=
  ∀ u : ℤ[X], u.natDegree ≤ d → L * energy n a u ∈ ZR

def gram (M : ℝ) (i j : Idx d) : ℝ :=
  ∑ k, F.μ i k * (M * F.D k) * F.μ j k

theorem gram_int {L : ℝ} (h : IntegralEnergy n d a L) (i j : Idx d) :
    F.gram (2*L) i j ∈ ZR := by
  let x : Coordinates d := unit i + unit j
  have he : combine F.row x = F.row i + F.row j := by
    simp only [x, combine, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (F.combine_unit i) (F.combine_unit j)
  have hc (k : Idx d) : component F.μ x k = F.μ i k + F.μ j k := by
    simp only [x, component, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (F.component_unit i k) (F.component_unit j k)
  have eq : F.gram (2*L) i j =
      L * energy n a (combine F.row x) - L * energy n a (F.row i) - L * energy n a (F.row j) := by
    rw [F.form, F.row_energy, F.row_energy, gram]
    simp only [hc, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [eq, he]
  exact ZR.sub_mem (ZR.sub_mem (h _ ((natDegree_add_le ..).trans
    (max_le (F.degree _) (F.degree _)))) (h _ (F.degree i))) (h _ (F.degree j))

def volume (M : ℝ) (s : Finset (Idx d)) := ∏ k ∈ s, (M * F.D k)

private theorem minor_int {M : ℝ} (h : ∀ i j, F.gram M i j ∈ ZR)
    (s : Finset (Idx d)) (hs : ∀ j ∈ s, ∀ k, k ≤ j → k ∈ s)
    (r : Idx d → Idx d) (hr : ∀ i ∈ s, ∀ j ∈ s, i < j → F.μ (r i) j = 0) :
    (∏ i ∈ s, F.μ (r i) i) * F.volume M s ∈ ZR := by
  let A : Matrix s s ℝ := Matrix.of fun i j => F.μ (r i.val) j.val
  let B : Matrix s s ℝ := Matrix.of fun i j => F.μ i.val j.val
  let C : Matrix s s ℝ := Matrix.diagonal fun k => M * F.D k.val
  have ha : A.IsLowerTriangular := by
    intro i j hij
    exact hr _ i.property _ j.property hij
  have hb : B.IsLowerTriangular := by
    intro i j hij
    exact F.triangular _ _ hij
  have hentry (i j : s) : (A * C * B.transpose) i j ∈ ZR := by
    have eq : (A * C * B.transpose) i j = F.gram M (r i.val) j.val := by
      rw [Matrix.mul_apply]
      simp only [A, B, C, Matrix.mul_diagonal,
        Matrix.transpose_apply, Matrix.of_apply, gram]
      rw [Finset.sum_coe_sort s (fun k => F.μ (r i.val) k * (M * F.D k) * F.μ j.val k)]
      refine Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => ?_)
      have hjk : j.val < k := lt_of_not_ge (fun hle => hk (hs _ j.property k hle))
      rw [F.triangular _ _ hjk, mul_zero]
    rw [eq]
    exact h _ _
  have hd : (A * C * B.transpose).det ∈ ZR := by
    rw [Matrix.det_apply']
    exact ZR.sum_mem fun σ _ => ZR.mul_mem (intCast_mem ZR _) (ZR.prod_mem fun i _ => hentry _ _)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_of_isLowerTriangular A ha,
    Matrix.det_of_isLowerTriangular B hb] at hd
  unfold C at hd
  rw [Matrix.det_diagonal] at hd
  simp only [A, B, Matrix.of_apply, F.diag, Finset.prod_const_one, mul_one] at hd
  rw [Finset.prod_coe_sort s (fun k => F.μ (r k) k), Finset.prod_coe_sort s (fun k => M * F.D k)] at hd
  exact hd

theorem vol_int {M : ℝ} (h : ∀ i j, F.gram M i j ∈ ZR)
    (s : Finset (Idx d)) (hs : ∀ j ∈ s, ∀ k, k ≤ j → k ∈ s) :
    F.volume M s ∈ ZR := by
  simpa [F.diag] using F.minor_int h s hs id (fun i _ j _ hij => F.triangular i j hij)

theorem mu_int {M : ℝ} (h : ∀ i j, F.gram M i j ∈ ZR) (i j : Idx d) :
    F.μ i j * F.volume M (Finset.Iic j) ∈ ZR := by
  let r : Idx d → Idx d := fun k => if k = j then i else k
  have hr : ∀ k ∈ Finset.Iic j, ∀ l ∈ Finset.Iic j, k < l → F.μ (r k) l = 0 := by
    intro k _ l hl hkl
    rw [show r k = k from if_neg (hkl.trans_le (Finset.mem_Iic.mp hl)).ne]
    exact F.triangular _ _ hkl
  have hp : (∏ k ∈ Finset.Iic j, F.μ (r k) k) = F.μ i j := by
    rw [Finset.prod_eq_single j]
    · simp [r]
    · intro k _ hk; simp [r, hk, F.diag]
    · simp
  rw [← hp]
  exact F.minor_int h _ (fun k hk l hl => Finset.mem_Iic.mpr (hl.trans (Finset.mem_Iic.mp hk))) r hr

def Ratio (b : ℕ) (x : ℝ) : Prop :=
  ∃ p q : ℤ, 0 < q ∧ |p| ≤ 2^b ∧ q ≤ 2^b ∧ x = (p:ℝ) / q

theorem ratio_of_den {b e : ℕ} {x y : ℝ} (hx : |x| ≤ 2^e)
    (hy : 0 < y) (hb : y ≤ 2^b) (hi : y ∈ ZR) (hc : x * y ∈ ZR) : Ratio (e+b) x := by
  obtain ⟨p, hp⟩ := Subring.mem_bot.mp hc
  obtain ⟨q, rfl⟩ := Subring.mem_bot.mp hi
  refine ⟨p, q, by exact_mod_cast hy, ?_, by
    have hq : (q:ℝ) ≤ 2^(e+b) := hb.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    exact_mod_cast hq, (eq_div_iff hy.ne').mpr hp.symm⟩
  have h : |(p:ℝ)| ≤ 2^(e+b) := by
    rw [hp, abs_mul, abs_of_pos hy, pow_add]
    exact mul_le_mul hx hb hy.le (by positivity)
  exact_mod_cast h

def volBits (d w v : ℕ) := (v+w)*(d+1)

theorem vol_bound {w v : ℕ} (hB : ∀ j, F.D j ≤ 2^w) (s : Finset (Idx d)) :
    0 < F.volume (2^v) s ∧ F.volume (2^v) s ≤ 2^volBits d w v := by
  have h (i : Idx d) : 0 < (2:ℝ)^v * F.D i := mul_pos (by positivity) (F.pos i)
  refine ⟨Finset.prod_pos (fun i _ => h i), ?_⟩
  calc
    _ ≤ ∏ _i ∈ s, (2:ℝ)^(v+w) := by
      refine Finset.prod_le_prod (fun i _ => (h i).le) (fun i _ => ?_)
      rw [pow_add]; exact mul_le_mul_of_nonneg_left (hB i) (by positivity)
    _ ≤ _ := by
      rw [Finset.prod_const, volBits, pow_mul]
      exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num))
        (by simpa using Finset.card_le_univ s)

theorem mu_ratio {v w e : ℕ} (hB : ∀ j, F.D j ≤ 2^w)
    (h : ∀ i j, F.gram (2^v) i j ∈ ZR) (i j : Idx d) (he : |F.μ i j| ≤ 2^e) :
    Ratio (e + volBits d w v) (F.μ i j) := by
  have hv := F.vol_bound (v := v) hB (Finset.Iic j)
  exact ratio_of_den he hv.1 hv.2
    (F.vol_int h _ (fun k hk _ hl => Finset.mem_Iic.mpr (hl.trans (Finset.mem_Iic.mp hk))))
    (F.mu_int h i j)

theorem D_ratio {v w : ℕ} (hB : ∀ j, F.D j ≤ 2^w)
    (h : ∀ i j, F.gram (2^v) i j ∈ ZR) (j : Idx d) :
    Ratio (w + (v + volBits d w v)) (F.D j) := by
  have hv := F.vol_bound (v := v) hB (Finset.Iio j)
  have h1 := F.vol_int h (Finset.Iio j) (fun k hk _ hl =>
    Finset.mem_Iio.mpr (lt_of_le_of_lt hl (Finset.mem_Iio.mp hk)))
  have h2 := F.vol_int h (Finset.Iic j) (fun k hk _ hl =>
    Finset.mem_Iic.mpr (hl.trans (Finset.mem_Iic.mp hk)))
  refine ratio_of_den (y := 2^v * F.volume (2^v) (Finset.Iio j))
    ((abs_of_pos (F.pos j)).le.trans (hB j)) (mul_pos (by positivity) hv.1) ?_
    (ZR.mul_mem (ZR.pow_mem (by simp) v) h1) ?_
  · rw [pow_add]
    exact mul_le_mul_of_nonneg_left hv.2 (by positivity)
  · rw [← mul_assoc, mul_comm (F.D j)]
    rwa [volume, ← Finset.Iio_insert, Finset.prod_insert (by simp)] at h2

end
end OMA.S_mo_188253.Reduction.Frame

namespace OMA.S_mo_188253.Grid
open Polynomial Relations Reduction Reduction.Frame
noncomputable section

def gaussian : Subring ℂ where
  carrier := {z | z.re ∈ ZR ∧ z.im ∈ ZR}
  zero_mem' := ⟨ZR.zero_mem, ZR.zero_mem⟩
  one_mem' := ⟨ZR.one_mem, ZR.zero_mem⟩
  add_mem' := fun ha hb => ⟨ZR.add_mem ha.1 hb.1, ZR.add_mem ha.2 hb.2⟩
  neg_mem' := fun ha => ⟨ZR.neg_mem ha.1, ZR.neg_mem ha.2⟩
  mul_mem' := fun ha hb => ⟨ZR.sub_mem (ZR.mul_mem ha.1 hb.1) (ZR.mul_mem ha.2 hb.2),
    ZR.add_mem (ZR.mul_mem ha.1 hb.2) (ZR.mul_mem ha.2 hb.1)⟩

theorem gaussian_sq {z : ℂ} (hz : z ∈ gaussian) : ‖z‖^2 ∈ ZR := by
  change z.re ∈ ZR ∧ z.im ∈ ZR at hz
  rw [Complex.sq_norm, Complex.normSq_apply]
  exact ZR.add_mem (ZR.mul_mem hz.1 hz.1) (ZR.mul_mem hz.2 hz.2)

private theorem gauss_two : (2:ℂ) ∈ gaussian := by
  simp

theorem scaled_point (N : ℕ) (b : Index) :
    (2:ℂ)^rounds N * center (meshWidth N) b ∈ gaussian := by
  have h : (2:ℝ)^rounds N * meshWidth N = initial N := by
    unfold meshWidth stepSize
    field_simp
  have hi : initial N ∈ ZR := ZR.pow_mem (by simp) _
  have hc : (2:ℂ)^rounds N * center (meshWidth N) b = center (initial N) b := by
    rw [show (2:ℂ)^rounds N = ↑((2:ℝ)^rounds N) by push_cast; rfl]
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, center, ← h] <;> ring
  rw [hc]
  exact ⟨ZR.mul_mem (intCast_mem ZR b.1) hi, ZR.mul_mem (intCast_mem ZR b.2) hi⟩

variable {f : ℤ[X]} {b : Index} {d : ℕ}

def denBits (N : ℕ) := rounds N * N

theorem scaled_power (b : Index) (hi : d ≤ f.natDegree) :
    (2:ℂ)^denBits (word f).length * powers f b d ∈ gaussian := by
  let N := (word f).length
  have hd : d ≤ N := hi.trans (degree_length f).le
  have hs : (scale N : ℂ) ∈ gaussian := by
    unfold scale
    push_cast
    exact gaussian.pow_mem gauss_two _
  have he : denBits N = rounds N * (N-d) + rounds N*d := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hd]; rfl
  change (2:ℂ)^denBits N * ((scale N : ℂ) * center (meshWidth N) b ^ d) ∈ gaussian
  rw [he, pow_add, pow_mul (2:ℂ) (rounds N) d, mul_assoc, mul_left_comm (((2:ℂ)^rounds N)^d), ← mul_pow]
  exact gaussian.mul_mem (gaussian.pow_mem gauss_two _)
    (gaussian.mul_mem hs (gaussian.pow_mem (scaled_point N b) d))

theorem integral_energy (b : Index) (hd : d ≤ f.natDegree) :
    IntegralEnergy f.natDegree d (powers f b) (2^(denBits (word f).length * 2)) := by
  intro u hu
  let N := (word f).length
  have h : (2:ℂ)^denBits N * sample (powers f b) u ∈ gaussian := by
    rw [sample, Finset.mul_sum]
    apply gaussian.sum_mem
    intro j hj
    rw [mul_left_comm]
    exact gaussian.mul_mem (intCast_mem _ _) (scaled_power b
      (((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hu).trans hd))
  have hh := gaussian_sq h
  rw [norm_mul, norm_pow, Complex.norm_ofNat, mul_pow, ← pow_mul] at hh
  rw [energy, mul_add]
  refine ZR.add_mem (ZR.mul_mem (ZR.pow_mem (by simp) _) (ZR.sum_mem fun j _ => ?_)) hh
  exact gaussian_sq (intCast_mem _ _)

theorem initial_stable (hf : f.Monic) (hb : b ∈ locations f) (hd : d ≤ f.natDegree) :
    (Init.frame (powers f b) hd).Stable (diagonalBits (word f).length) := by
  refine ⟨Init.mass_ge _ _, diag_bound hf hb hd, fun i => ?_⟩
  rw [Init.energy_row]
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by simp))
  have hp := powers_bound hf hb ((Nat.le_of_lt_succ i.isLt).trans hd)
  rw [diagonalBits, pow_succ' (2 : ℝ) (sampleBits (word f).length * 2), pow_mul, two_mul]
  exact add_le_add (one_le_pow₀ (one_le_pow₀ (by norm_num)))
    (pow_le_pow_left₀ (norm_nonneg _) hp 2)

def gramBits (N : ℕ) := denBits N * 2 + 1

theorem gram_integral (hd : d ≤ f.natDegree)
    (F : Frame f.natDegree d (powers f b)) (i j : Idx d) :
    F.gram (2^gramBits (word f).length) i j ∈ ZR := by
  rw [gramBits, pow_succ']
  exact F.gram_int (integral_energy b hd) i j

end
end OMA.S_mo_188253.Grid

namespace OMA.S_mo_188253.Grid
open Polynomial Relations Reduction Reduction.Frame
noncomputable section
variable {f : ℤ[X]} {b : Index} {d : ℕ}

def rowBits (d w : ℕ) := d + (w + sweepBits d w * 2)

theorem coeff_bound {w : ℕ} {n : ℕ} {a : ℕ → ℂ} (F : Frame n d a)
    (hd : d ≤ n) (hs : F.Stable w) {t : ℕ} (ht : t ≤ (d+1)^2) (i : Idx d) (k : ℕ) :
    |((F.sweep t).row i).coeff k| ≤ (2:ℤ)^rowBits d w := by
  have hb : ∀ j, (F.sweep t).D j ≤ 2^w := by rw [F.sweep_D ht]; exact hs.2.1
  have hu := (F.sweep t).energy_bound hb (F.stable_sweep hs ht) i
  have hd' : (d:ℝ)+1 ≤ 2^d := by exact_mod_cast d.lt_two_pow_self
  have he : energy n a ((F.sweep t).row i) ≤ ((2:ℝ)^rowBits d w)^2 := by
    refine hu.trans (le_trans (mul_le_mul_of_nonneg_right hd' (by positivity)) ?_)
    refine le_trans ?_ (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))
    rw [rowBits, pow_add, pow_add (2:ℝ) w, pow_mul]
  have hr := (Relations.energy_lower (by positivity : (0:ℝ) ≤ 2^rowBits d w)
    (((F.sweep t).degree i).trans hd) he).1 k
  rw [Complex.norm_intCast] at hr
  exact_mod_cast hr

theorem frame_sizes (hf : f.Monic) (hb : b ∈ locations f) (hd : d ≤ f.natDegree)
    (r t : ℕ) (ht : t ≤ (d+1)^2) :
    let N := (word f).length
    let w := diagonalBits N
    let v := gramBits N
    let F := (advance^[r] (Init.frame (powers f b) hd)).sweep t
    (∀ i j, Ratio (sweepBits d w + volBits d w v) (F.μ i j)) ∧
    (∀ i, Ratio (w + (v + volBits d w v)) (F.D i)) ∧
    ∀ i k, |(F.row i).coeff k| ≤ (2:ℤ)^rowBits d w := by
  intro N w v F
  have hs := Frame.stable_iter _ (initial_stable hf hb hd) r
  have hu : ∀ j, F.D j ≤ 2^w := by
    unfold F
    rw [Frame.sweep_D _ ht]
    exact hs.2.1
  exact ⟨fun i j => F.mu_ratio hu (gram_integral hd F) i j
    (Frame.stable_sweep _ hs ht i j), F.D_ratio hu (gram_integral hd F),
    coeff_bound _ hd hs ht⟩

end
end OMA.S_mo_188253.Grid

namespace OMA.S_mo_188253.Grid
open Polynomial Relations Reduction Reduction.Frame
noncomputable section

variable {f : ℤ[X]}

/-- 在分母为 2^k 的网格上，统一清除 Taylor 系数的分母。 -/
def scaledTaylor (f : ℤ[X]) (k : ℕ) (b : Index) (i : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (f.natDegree+1),
    (j.choose i : ℂ) * f.coeff j * center 1 b ^ (j-i) *
    ((2:ℂ)^(2*(word f).length))^j * ((2:ℂ)^k)^(f.natDegree-j)

theorem scaledTaylor_int (f : ℤ[X]) (k : ℕ) (b : Index) (i : ℕ) :
    scaledTaylor f k b i ∈ gaussian := by
  have hc : center 1 b ∈ gaussian :=
    ⟨ZR.mul_mem (intCast_mem ZR b.1) ZR.one_mem, ZR.mul_mem (intCast_mem ZR b.2) ZR.one_mem⟩
  refine gaussian.sum_mem (fun j _ => gaussian.mul_mem (gaussian.mul_mem
    (gaussian.mul_mem (gaussian.mul_mem (natCast_mem _ _) (intCast_mem _ _))
      (gaussian.pow_mem hc _)) (gaussian.pow_mem (gaussian.pow_mem gauss_two _) _))
    (gaussian.pow_mem (gaussian.pow_mem gauss_two _) _))

private theorem clear_term (x y z v : ℂ) (hy : y ≠ 0) {i j n : ℕ} (h : i ≤ j) (hj : j ≤ n) :
    y^n * (x/y)^i * (v * (z * (x/y))^(j-i)) = v * z^(j-i) * x^j * y^(n-j) := by
  rw [mul_pow]
  calc
    _ = v * z^(j-i) * ((x/y)^(j-i) * (x/y)^i) * y^n := by ring
    _ = _ := by
      rw [← pow_add, Nat.sub_add_cancel h, div_pow]
      nth_rw 1 [show y^n = y^(n-j) * y^j by rw [← pow_add, Nat.sub_add_cancel hj]]
      field_simp

theorem scaledTaylor_eq (hf : f.Monic) (k : ℕ) (b : Index) (i : ℕ) :
    let δ := stepSize (initial (word f).length) k
    scaledTaylor f k b i = ((2:ℂ)^k)^f.natDegree * (δ:ℂ)^i *
      (taylor (center δ b) (f.map (algebraMap ℤ ℂ))).coeff i := by
  intro δ
  have hc : center δ b = center 1 b * (δ:ℂ) := by apply Complex.ext <;> simp [center]
  rw [taylor_coeff, hasseDeriv_apply, eval_sum, sum_over_range _ (by simp),
    hf.natDegree_map, Finset.mul_sum, scaledTaylor]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [eval_monomial, coeff_map, hc]
  by_cases hi : i ≤ j
  · unfold δ stepSize initial
    push_cast
    simpa using (clear_term ((2:ℂ)^(2*(word f).length)) ((2:ℂ)^k) (center 1 b)
      ((j.choose i:ℂ) * (f.coeff j:ℂ)) (pow_ne_zero _ (by norm_num)) hi
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).symm
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp hi)]

def test (f : ℤ[X]) (k : ℕ) (b : Index) : Prop :=
  ∃ j ∈ Finset.range (f.natDegree+1),
    Complex.normSq (scaledTaylor f k b 0) ≤
      (f.natDegree+1:ℝ)^2 * Complex.normSq (scaledTaylor f k b (j+1))

theorem test_iff_keep (hf : f.Monic) (k : ℕ) (b : Index) :
    test f k b ↔ Keep (f.map (algebraMap ℤ ℂ)) (center (stepSize (initial (word f).length) k) b)
      (stepSize (initial (word f).length) k) := by
  let δ := stepSize (initial (word f).length) k
  let p := taylor (center δ b) (f.map (algebraMap ℤ ℂ))
  have hδ : 0 < δ := by unfold δ stepSize initial; positivity
  have hn : p.natDegree = f.natDegree := by rw [show p = _ from rfl, natDegree_taylor, hf.natDegree_map]
  change test f k b ↔ Detect p δ
  rw [test, Detect, hn]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  rw [← Complex.sq_norm, ← Complex.sq_norm, ← mul_pow,
    sq_le_sq₀ (norm_nonneg _) (by positivity)]
  have hh (i : ℕ) : ‖scaledTaylor f k b i‖ =
      ((2:ℝ)^k)^f.natDegree * (‖p.coeff i‖ * δ^i) := by
    rw [scaledTaylor_eq hf]
    change ‖((2:ℂ)^k)^f.natDegree * (δ:ℂ)^i * p.coeff i‖ = _
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_two, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    ring
  rw [hh, hh, pow_zero, mul_one, mul_left_comm (f.natDegree+1:ℝ),
    mul_le_mul_iff_right₀ (by positivity)]

end
end OMA.S_mo_188253.Grid

namespace OMA.S_mo_188253.Grid
open Polynomial Relations
noncomputable section
open scoped Classical

def integerCells (f : ℤ[X]) : ℕ → Finset Index
  | 0 => ({0} : Finset Index).filter (test f 0)
  | k+1 => ((integerCells f k).biUnion children).filter (test f (k+1))

variable {f : ℤ[X]}

theorem integerCells_eq (hf : f.Monic) (k : ℕ) :
    integerCells f k = cells (f.map (algebraMap ℤ ℂ)) (initial (word f).length) k := by
  induction k with
  | zero =>
    rw [integerCells, cells, prune]
    refine Finset.filter_congr (fun b _ => ?_)
    simpa only [stepSize, pow_zero, div_one] using test_iff_keep hf 0 b
  | succ k ih =>
    rw [integerCells, cells, prune, ih]
    exact Finset.filter_congr fun b _ => test_iff_keep hf _ _

theorem index_bound (f : ℤ[X]) (k : ℕ) (b : Index) (hb : b ∈ integerCells f k) :
    |b.1| + 3 ≤ (3:ℤ) * 2^k ∧ |b.2| + 3 ≤ (3:ℤ) * 2^k := by
  induction k generalizing b with
  | zero =>
    rw [integerCells] at hb
    have := Finset.mem_singleton.mp (Finset.mem_filter.mp hb).1
    subst b; simp
  | succ k ih =>
    rw [integerCells] at hb
    obtain ⟨c, hc, h⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hb).1
    simp only [children, box, Finset.mem_product, Finset.mem_Icc, Prod.fst_add,
      Prod.snd_add, Nat.cast_ofNat] at h
    have hh := ih c hc
    rw [pow_succ]
    simp only [abs_eq_max_neg] at hh ⊢
    constructor <;> omega

end
end OMA.S_mo_188253.Grid

namespace OMA.S_mo_188253.Editor
open Polynomial

abbrev Word := List (Fin 4)

/-- 一次编辑可以覆盖并右移，也可以在当前位置插入、删除后回到开头。 -/
inductive Op (σ : Type)
  | write (s : σ) (b : Fin 4)
  | insert (s : σ) (b : Fin 4)
  | erase (s : σ)
  | reset (s : σ)
  | done

inductive State (σ : Type)
  | read (s : σ)
  | carry (s : σ) (b : Fin 4)
  | drop (s : σ)
  | fetch (s : σ)
  | put (s : σ) (b : Fin 4)
  | back (s : σ)
  | halt
  deriving Fintype

variable {σ : Type} {q : ℕ}

def tape (w : Word) (j : ℤ) : Fin 4 :=
  if j < 0 then 3 else w[j.toNat]?.getD 3

theorem at_cut (l r : Word) : tape (l ++ r) l.length = r.headD 3 := by
  unfold tape
  rw [if_neg (by omega), Int.toNat_natCast, List.getElem?_append_right le_rfl, Nat.sub_self]
  cases r <;> rfl

theorem trailing (l : Word) : tape (l ++ [3]) = tape l := by
  funext j
  unfold tape
  by_cases h : j.toNat < l.length
  · rw [List.getElem?_append_left h]
  rw [List.getElem?_append_right (not_lt.mp h), List.getElem?_eq_none (not_lt.mp h)]
  cases j.toNat - l.length <;> simp

theorem replace (l r : Word) (a b : Fin 4) :
    Function.update (tape (l ++ a :: r)) (l.length : ℤ) b = tape (l ++ b :: r) := by
  funext j
  by_cases h : j = (l.length : ℤ)
  · subst j; rw [Function.update_self, at_cut]; rfl
  rw [Function.update_of_ne h]
  unfold tape
  split
  · rfl
  by_cases hj : j.toNat < l.length
  · rw [List.getElem?_append_left hj, List.getElem?_append_left hj]
  rw [List.getElem?_append_right (not_lt.mp hj), List.getElem?_append_right (not_lt.mp hj)]
  obtain ⟨k, hk⟩ : ∃ k, j.toNat - l.length = k+1 := ⟨j.toNat-l.length-1, by omega⟩
  rw [hk]
  rfl

theorem extend (l : Word) (b : Fin 4) :
    Function.update (tape l) (l.length : ℤ) b = tape (l ++ [b]) := by
  simpa only [trailing] using replace l [] 3 b

theorem written (l r : Word) : Output.Written (tape (l ++ r)) l.length r := by
  induction r generalizing l with
  | nil => exact at_cut l []
  | cons a r ih =>
    refine ⟨at_cut l (a :: r), ?_⟩
    simpa using ih (l ++ [a])

open State

variable (P : σ → Fin 4 → Op σ) (e : State σ ≃ Fin q)

def push (s : σ) (b a : Fin 4) : Fin q × Fin 4 × Bool :=
  if a = 3 then (e (back s), b, false) else (e (carry s a), b, true)

def table : Table q := fun x a =>
  match e.symm x with
  | State.read s => some (match P s a with
    | .write t b => (e (read t), b, true)
    | .insert t b => push e t b a
    | .erase t => (e (fetch t), a, true)
    | .reset t => (e (back t), a, false)
    | .done => (e halt, a, false))
  | carry s b => some (push e s b a)
  | drop s => some (e (fetch s), a, true)
  | fetch s => some (e (State.put s a), a, false)
  | State.put s b => some (if b = 3 then (e (back s), b, false) else (e (drop s), b, true))
  | back s => some (if a = 3 then (e (read s), a, true) else (e (back s), a, false))
  | halt => none

def cfg (s : State σ) (x : ℤ) (w : Word) : Config q := ⟨e s, x, tape w⟩

def run (k : ℕ) := (step (table P e))^[k]

theorem keep_tape {u : ℤ → Fin 4} {x : ℤ} {a : Fin 4} (h : u x = a) :
    Function.update u x a = u := by rw [← h, Function.update_eq_self]

theorem rewind (s : σ) (l r : Word) (hl : 3 ∉ l) :
    run P e (l.length+1) (cfg e (back s) (l.length-1 : ℤ) (l++r)) =
      cfg e (read s) 0 (l++r) := by
  induction l using List.reverseRecOn generalizing r with
  | nil =>
    have h : tape r (-1) = 3 := rfl
    simp [run, cfg, step, table, h]
  | append_singleton l a ih =>
    simp only [List.mem_append, List.mem_singleton, not_or] at hl
    have ha : tape (l ++ a :: r) l.length = a := at_cut l (a :: r)
    have h : step (table P e) (cfg e (back s) l.length (l ++ a :: r)) =
        cfg e (back s) (l.length-1 : ℤ) (l ++ a :: r) := by
      simp only [cfg, step, table, Equiv.symm_apply_apply, ha, if_neg (Ne.symm hl.2),
        Bool.false_eq_true, if_false, keep_tape ha, sub_eq_add_neg]
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_right, List.append_assoc, List.singleton_append]
    unfold run
    rw [Function.iterate_succ_apply, h]
    exact ih _ hl.1

theorem shift_right (s : σ) (l r : Word) (b : Fin 4) (hr : 3 ∉ r) :
    run P e (r.length+1) (cfg e (carry s b) l.length (l++r)) =
      cfg e (back s) ((l.length:ℤ) + r.length - 1) (l ++ b :: r) := by
  induction r generalizing l b with
  | nil =>
    have hx : tape l l.length = 3 := by simpa using at_cut l []
    simp [run, cfg, step, table, push, hx, extend, sub_eq_add_neg]
  | cons a r ih =>
    have ha : a ≠ 3 := fun h => hr (by simp [h])
    have hx : tape (l ++ a :: r) l.length = a := at_cut l (a :: r)
    have h : step (table P e) (cfg e (carry s b) l.length (l++a::r)) =
        cfg e (carry s a) (l.length + 1 : ℤ) (l++b::r) := by
      simp [cfg, step, table, push, hx, ha, replace]
    unfold run
    rw [Function.iterate_succ_apply, h]
    have hh := ih (l ++ [b]) a (fun h => hr (List.mem_cons_of_mem _ h))
    simpa only [run, List.length_append, List.length_cons, List.length_nil,
      List.append_assoc, List.singleton_append, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
      zero_add, add_assoc, add_comm (1:ℤ) (r.length : ℤ)] using hh

theorem shift_left (s : σ) (l r : Word) (a : Fin 4) (hr : 3 ∉ r) :
    run P e (3*(r.length+1)) (cfg e (drop s) l.length (l++a::r)) =
      cfg e (back s) ((l.length:ℤ) + r.length - 1) (l ++ r) := by
  induction r generalizing l a with
  | nil =>
    have hx : tape (l ++ [a]) (l.length+1) = 3 := by simpa using at_cut (l++[a]) []
    rw [show 3*(([] : Word).length+1) = 3 by rfl]
    simp only [run, Function.iterate_succ_apply, Function.iterate_zero_apply, cfg, step,
      table, Equiv.symm_apply_apply, Function.update_eq_self, hx, keep_tape hx, add_neg_cancel_right,
      if_true, Bool.false_eq_true, if_false, replace, trailing, List.append_nil, List.length_nil,
      Nat.cast_zero, add_zero, sub_eq_add_neg]
  | cons b r ih =>
    have hb : b ≠ 3 := fun h => hr (by simp [h])
    have hx : tape (l ++ a :: b :: r) (l.length + 1) = b := by
      simpa using at_cut (l++[a]) (b :: r)
    have h : run P e 3 (cfg e (drop s) l.length (l++a::b::r)) =
        cfg e (drop s) (l.length+1) (l++b::b::r) := by
      simp only [run, Function.iterate_succ_apply, Function.iterate_zero_apply, cfg, step,
        table, Equiv.symm_apply_apply, Function.update_eq_self, hx, keep_tape hx, add_neg_cancel_right,
        if_true, Bool.false_eq_true, if_false, if_neg hb, replace]
    rw [List.length_cons, Nat.mul_add 3 (r.length+1), mul_one]
    unfold run at h ⊢
    rw [Function.iterate_add_apply, h]
    have hh := ih (l ++ [b]) b (fun h => hr (List.mem_cons_of_mem _ h))
    simpa only [run, List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append, Nat.cast_add, Nat.cast_one, add_assoc,
      add_comm (1:ℤ) (r.length : ℤ)] using hh

inductive Move (P : σ → Fin 4 → Op σ) : σ → Word → Word → σ → Word → Word → Prop
  | write {s t l r a b} (h : P s a = .write t b) (hb : b ≠ 3) :
      Move P s l (a :: r) t (l++[b]) r
  | insert {s t l r b} (h : P s (r.headD 3) = .insert t b) (hb : b ≠ 3) :
      Move P s l r t [] (l++b::r)
  | erase {s t l r a} (h : P s a = .erase t) :
      Move P s l (a :: r) t [] (l++r)
  | reset {s t l r} (h : P s (r.headD 3) = .reset t) :
      Move P s l r t [] (l++r)

theorem move_bounds {s t : σ} {l r x y : Word} (h : Move P s l r t x y)
    (hn : 3 ∉ l++r) :
    3 ∉ x++y ∧ x.length + y.length ≤ l.length + r.length + 1 := by
  cases h <;> simp_all [ne_comm] <;> omega

theorem scan_insert (s t : σ) (l r : Word) (b : Fin 4)
    (hp : P s (r.headD 3) = .insert t b) :
    step (table P e) (cfg e (State.read s) l.length (l++r)) =
    step (table P e) (cfg e (carry t b) l.length (l++r)) := by
  simp only [step, cfg, table, Equiv.symm_apply_apply, at_cut, hp]

theorem scan_erase (s t : σ) (l r : Word) (a : Fin 4)
    (hp : P s a = .erase t) :
    step (table P e) (cfg e (State.read s) l.length (l++a::r)) =
    step (table P e) (cfg e (drop t) l.length (l++a::r)) := by
  have ha : tape (l++a::r) l.length = a := at_cut l (a::r)
  simp [step, cfg, table, ha, hp]

theorem move_sim {s t : σ} {l r x y : Word} (h : Move P s l r t x y)
    (hn : 3 ∉ l++r) :
    ∃ k ≤ 4*(l.length+r.length+1), run P e k
      (cfg e (State.read s) l.length (l++r)) = cfg e (State.read t) x.length (x++y) := by
  simp only [List.mem_append, not_or] at hn
  cases h with
  | @write t l r a b h hb =>
    have ha : tape (l++a::y) l.length = a := at_cut l (a::y)
    refine ⟨1, by omega, ?_⟩
    simp [run, step, cfg, table, ha, h, replace]
  | @insert t l r b hp hb =>
    have h1 := shift_right P e t l r b hn.2
    refine ⟨(l.length+r.length+1)+(r.length+1), by omega, ?_⟩
    unfold run at h1 ⊢
    rw [Function.iterate_succ_apply] at h1
    rw [Function.iterate_add_apply, Function.iterate_succ_apply _ r.length, scan_insert P e s t l r b hp, h1]
    have he : ∃ u v : Word, u ++ v = l++b::r ∧ u.length = l.length+r.length := by
      refine ⟨(l++b::r).take (l.length+r.length), (l++b::r).drop (l.length+r.length),
        List.take_append_drop .., ?_⟩
      simp
    obtain ⟨u,v,heq,hlen⟩ := he
    have hu : 3 ∉ u ++ v := by rw [heq]; simp [hn.1, hn.2, Ne.symm hb]
    have hv := rewind P e t u v (fun h => hu (List.mem_append.mpr (Or.inl h)))
    rw [heq,hlen] at hv
    simpa only [run, List.length_nil, List.nil_append, Nat.cast_zero, Nat.cast_add] using hv
  | @erase t l r a hp =>
    let z := l.length+r.length
    have h1 := shift_left P e t l r a (fun h => hn.2 (List.mem_cons_of_mem _ h))
    have h2 := rewind P e t (l++r) [] (by simp [hn.1, show 3 ∉ r from
      fun h => hn.2 (List.mem_cons_of_mem _ h)])
    refine ⟨z+1 + 3*(r.length+1), by simp only [List.length_cons]; unfold z; omega, ?_⟩
    unfold run at h1 ⊢
    rw [show 3*(r.length+1) = 3*r.length+2+1 by omega, Function.iterate_succ_apply] at h1
    rw [Function.iterate_add_apply, show 3*(r.length+1) = 3*r.length+2+1 by omega,
      Function.iterate_succ_apply _ (3*r.length+2), scan_erase P e s t l r a hp, h1]
    simpa [z, run] using h2
  | @reset t l r hp =>
    have h : step (table P e) (cfg e (State.read s) l.length (l++r)) =
        cfg e (back t) (l.length-1:ℤ) (l++r) := by
      simp only [cfg, step, table, Equiv.symm_apply_apply, at_cut, hp, Bool.false_eq_true, if_false,
        keep_tape (at_cut l r), sub_eq_add_neg]
    refine ⟨l.length+1+1, by omega, ?_⟩
    unfold run
    rw [Function.iterate_succ_apply, h]
    simpa [run] using rewind P e t l r hn.1

inductive Exec (P : σ → Fin 4 → Op σ) : σ → Word → Word → Word → ℕ → Prop
  | done {s r} (hp : P s (r.headD 3) = .done) : Exec P s [] r r 0
  | step {s t l r x y z k} (h : Move P s l r t x y) (hr : Exec P t x y z k) :
      Exec P s l r z (k+1)

theorem exec_sim {s : σ} {l r z : Word} {m : ℕ} (h : Exec P s l r z m)
    (hn : 3 ∉ l++r) :
    3 ∉ z ∧ ∃ k ≤ 4*m*(l.length+r.length+m+1)+1, run P e k
      (cfg e (State.read s) l.length (l++r)) = cfg e halt (-1) z := by
  induction h with
  | @done s r hp =>
    refine ⟨by simpa using hn, 1, by simp, ?_⟩
    have ht : tape r 0 = r.headD 3 := at_cut [] r
    simp only [run, Function.iterate_one, List.length_nil, List.nil_append, Nat.cast_zero,
      cfg, step, table, Equiv.symm_apply_apply, ht, hp, Bool.false_eq_true, if_false,
      keep_tape ht, zero_add]
  | @step s t l r x y z m h hr ih =>
    obtain ⟨hn', hlen⟩ := move_bounds P h hn
    obtain ⟨hz, k, hk, he⟩ := ih hn'
    obtain ⟨u, hu, hh⟩ := move_sim P e h hn
    refine ⟨hz, k+u, ?_, ?_⟩
    · have hm := Nat.mul_le_mul_left (4*m) (show x.length+y.length+m+1 ≤
        l.length+r.length+(m+1)+1 by omega)
      nlinarith
    · unfold run at *
      rw [Function.iterate_add_apply, hh, he]

def Solves (s : σ) (P : σ → Fin 4 → Op σ) (C k : ℕ) : Prop :=
  ∀ f : ℤ[X], f.Monic → f.coeff 0 = 1 →
    ∃ z m, m ≤ C*((word f).length+1)^k ∧ Exec P s [] (word f) z m ∧ z.count 2 = factorCount f

private theorem sim_time {n m k C : ℕ} (hm : m ≤ C*(n+1)^k) :
    4*m*(n+m+1)+1 ≤ 5*(C+1)^2 * (n+1)^((k+1)*2) := by
  let B := (C+1)*(n+1)^(k+1)
  have hn : n+1 ≤ (n+1)^(k+1) := Nat.le_self_pow (by omega) _
  have hu : C*(n+1)^k ≤ C*(n+1)^(k+1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hl : n+m+1 ≤ B := by unfold B; rw [Nat.add_mul, one_mul]; omega
  rw [pow_mul, mul_assoc 5, ← mul_pow]
  change _ ≤ 5 * B^2
  have h := Nat.mul_le_mul (show m ≤ B by omega) hl
  have := Nat.mul_le_mul (show 1 ≤ B by omega) (show 1 ≤ B by omega)
  nlinarith

theorem of_editor [Fintype σ] {s : σ} {C k : ℕ} (h : Solves s P C k) :
    type_of% @OMA.S_mo_188253.main := by
  let E := Fintype.equivFin (State σ)
  refine ⟨Output.of_marks (s := E (State.read s)) (T := table P E)
    (C := 5*(C+1)^2) (k := (k+1)*2) ?_, rankFormula_proof⟩
  intro f hf h0
  obtain ⟨z, m, hm, hr, hc⟩ := h f hf h0
  obtain ⟨hz, u, hu, he⟩ := exec_sim P E hr (by simpa using word_no_blank f)
  simp only [List.length_nil, zero_add] at hu
  refine ⟨u, hu.trans (sim_time hm), ?_⟩
  change (step (table P E))^[u] (start (E (State.read s)) (word f)) = cfg E halt (-1) z at he
  rw [he]
  exact ⟨by simp [cfg, table], rfl, z, hz, written [] z, hc⟩

end OMA.S_mo_188253.Editor

namespace OMA.S_mo_188253.Stack
open Editor

abbrev Bits := List Bool
abbrev Store := List Bits

def bit (b : Bool) : Fin 4 := if b then 1 else 0
def record (w : Bits) : Word := w.map bit ++ [2]
def pack (x : Store) : Word := x.flatMap record

theorem bit_small (b : Bool) : bit b ≠ 2 ∧ bit b ≠ 3 := by cases b <;> decide

theorem pack_ok (x : Store) : 3 ∉ pack x ∧ (pack x).count 2 = x.length := by
  have h (w : Bits) : 3 ∉ record w ∧ (record w).count 2 = 1 := by
    induction w with
    | nil => simp [record]
    | cons a w ih => cases a <;> simp_all [record,bit]
  induction x with
  | nil => simp [pack]
  | cons a x ih =>
    change 3 ∉ record a ++ pack x ∧ (record a ++ pack x).count 2 = _
    simp [List.count_append, (h a).1, (h a).2, ih.1, ih.2, add_comm]

theorem pack_append (x y : Store) : pack (x++y) = pack x ++ pack y := List.flatMap_append

/-- 有限控制流的出口可以接到另一个程序的入口。 -/
structure Proc where
  Q : Type
  [fin : Fintype Q]
  first : Q
  code : ∀ {σ : Type}, (Q → σ) → σ → Q → Fin 4 → Op σ

instance (p : Proc) : Fintype p.Q := p.fin

variable {σ : Type} {p : Proc} {P : σ → Fin 4 → Op σ} {f : p.Q → σ} {z : σ}

def Link (p : Proc) (P : σ → Fin 4 → Op σ) (f : p.Q → σ) (z : σ) : Prop :=
  ∀ i a, P (f i) a = p.code f z i a

def Runs (p : Proc) (x y : Store) (n : ℕ) : Prop :=
  ∀ ⦃σ : Type⦄ (P : σ → Fin 4 → Op σ) (f : p.Q → σ) (z : σ), Link p P f z →
    ∀ {o k}, Exec P z [] (pack y) o k → ∃ t ≤ n, Exec P (f p.first) [] (pack x) o (k+t)

def seq (p q : Proc) : Proc where
  Q := p.Q ⊕ q.Q
  first := .inl p.first
  code f z i := match i with
    | .inl j => p.code (f ∘ Sum.inl) (f (.inr q.first)) j
    | .inr j => q.code (f ∘ Sum.inr) z j

theorem Runs.seq {q : Proc} {x y w : Store} {m n : ℕ}
    (h : Runs p x y m) (g : Runs q y w n) : Runs (seq p q) x w (m+n) := by
  intro σ P f z hl o k he
  have hp : Link p P (f ∘ Sum.inl) (f (.inr q.first)) := fun i a => hl (.inl i) a
  have hq : Link q P (f ∘ Sum.inr) z := fun i a => hl (.inr i) a
  obtain ⟨v, hv, ha⟩ := g _ _ _ hq he
  obtain ⟨u, hu, hb⟩ := h _ _ _ hp ha
  exact ⟨v+u, by omega, by rwa [← add_assoc]⟩

theorem Runs.mono {x y : Store} {m n : ℕ} (h : Runs p x y m) (hle : m ≤ n) :
    Runs p x y n := by
  intro σ P f z hl o k he
  obtain ⟨t, ht, hr⟩ := h _ _ _ hl he
  exact ⟨t, ht.trans hle, hr⟩

def prev {d : ℕ} (i : Fin (d+1)) : Fin (d+1) := ⟨i.val-1, by omega⟩

def scan {d : ℕ} (go : Fin (d+1) → σ) (branch : Fin 4 → Op σ)
    (i : Fin (d+1)) (a : Fin 4) : Op σ :=
  if i.val = 0 then branch a
  else .write (go (if a = 2 then prev i else i)) a

private theorem cross {d : ℕ} {go : Fin (d+1) → σ} {branch : Fin 4 → Op σ}
    (h : ∀ i a, P (go i) a = scan go branch i a) {o k} (l r : Word)
    (i : Fin (d+1)) (hi : 0 < i.val) (w : Bits)
    (he : Exec P (go (prev i)) (l ++ record w) r o k) :
    Exec P (go i) l (record w ++ r) o (k+(record w).length) := by
  induction w generalizing l with
  | nil =>
    have hh : P (go i) 2 = .write (go (prev i)) 2 := by simp [h, scan, hi.ne']
    exact Exec.step (Move.write hh (by decide)) he
  | cons b w ih =>
    have hh : P (go i) (bit b) = .write (go i) (bit b) := by
      simp [h, scan, hi.ne', (bit_small b).1]
    have hu : l ++ record (b::w) = l ++ [bit b] ++ record w := by simp [record]
    rw [hu] at he
    have hr := Exec.step (Move.write hh (bit_small b).2) (ih _ he)
    change Exec P (go i) l (bit b :: (record w ++ r)) o (k+((record w).length+1))
    rwa [← add_assoc]

theorem seek {d : ℕ} {go : Fin (d+1) → σ} {branch : Fin 4 → Op σ}
    (h : ∀ i a, P (go i) a = scan go branch i a) {o k} (l r : Word)
    (i : Fin (d+1)) (u : Store) (hi : u.length = i.val)
    (he : Exec P (go 0) (l ++ pack u) r o k) :
    Exec P (go i) l (pack u ++ r) o (k+(pack u).length) := by
  induction u generalizing i l with
  | nil =>
    have : i = 0 := Fin.ext hi.symm
    subst i; simpa [pack] using he
  | cons w u ih =>
    have hp : 0 < i.val := by simp at hi; omega
    change Exec P _ (l ++ (record w ++ pack u)) _ _ _ at he
    rw [← List.append_assoc] at he
    have hu : u.length = (prev i).val := by simp [prev]; simp at hi; omega
    have hh := cross h l (pack u ++ r) i hp w (ih _ _ hu he)
    change Exec P _ _ ((record w ++ pack u) ++ r) _ (k+(record w ++ pack u).length)
    rw [List.append_assoc, List.length_append, add_comm (record w).length, ← add_assoc]
    exact hh

def act (d : ℕ) (a : Option (Fin 4)) : Proc where
  Q := Fin (d+1)
  first := Fin.last d
  code f z := scan f fun _ => match a with
    | none => .erase z
    | some b => .insert z b

theorem insert_run {d : ℕ} (u v w : Store) (hd : u.length = d) (a : Fin 4)
    (ha : a ≠ 3) (hw : pack w = a :: pack v) :
    Runs (act d (some a)) (u++v) (u++w) ((pack u).length+1) := by
  intro σ P f z hl o k he
  have hh : ∀ i b, P (f i) b = scan (d := d) f (fun _ => .insert z a) i b := hl
  have hm : P (f (0 : Fin (d+1))) ((pack v).headD 3) = .insert z a := hh (0 : Fin (d+1)) _
  rw [pack_append, hw] at he
  have hr := Exec.step (Move.insert hm ha) he
  rw [← List.nil_append (pack u)] at hr
  have hx := seek hh [] _ (Fin.last d) u hd hr
  refine ⟨(pack u).length+1, le_rfl, ?_⟩
  rw [pack_append, add_comm (pack u).length, ← add_assoc]
  exact hx

theorem erase_run {d : ℕ} (u v w : Store) (hd : u.length = d) (a : Fin 4)
    (hw : pack w = a :: pack v) :
    Runs (act d none) (u++w) (u++v) ((pack u).length+1) := by
  intro σ P f z hl o k he
  have hh : ∀ i b, P (f i) b = scan (d := d) f (fun _ => .erase z) i b := hl
  have hm : P (f (0 : Fin (d+1))) a = .erase z := hh (0 : Fin (d+1)) _
  rw [pack_append] at he
  have hr := Exec.step (Move.erase hm) he
  rw [← List.nil_append (pack u)] at hr
  have hx := seek hh [] _ (Fin.last d) u hd hr
  refine ⟨(pack u).length+1, le_rfl, ?_⟩
  rw [pack_append, hw, add_comm (pack u).length, ← add_assoc]
  exact hx

def push (d : ℕ) (b : Bool) := act d (some (bit b))
def empty (d : ℕ) := act d (some 2)
def pop (d : ℕ) := act d none

theorem push_run (u v : Store) (w : Bits) (b : Bool) :
    Runs (push u.length b) (u++w::v) (u++(b::w)::v) ((pack u).length+1) :=
  insert_run u _ _ rfl (bit b) (bit_small b).2 rfl

theorem empty_run (u v : Store) :
    Runs (empty u.length) (u++v) (u++[]::v) ((pack u).length+1) :=
  insert_run u _ _ rfl 2 (by decide) rfl

theorem pop_run (u v : Store) (w : Bits) (b : Bool) :
    Runs (pop u.length) (u++(b::w)::v) (u++w::v) ((pack u).length+1) :=
  erase_run u _ _ rfl (bit b) rfl

theorem delete_run (u v : Store) :
    Runs (pop u.length) (u++[]::v) (u++v) ((pack u).length+1) :=
  erase_run u _ _ rfl 2 rfl

def branch (d : ℕ) (g : Fin 4 → Proc) : Proc where
  Q := Fin (d+1) ⊕ (Σ a, (g a).Q)
  first := .inl (Fin.last d)
  code f z q := match q with
    | .inl i => scan (f ∘ Sum.inl) (fun a => .reset (f (.inr ⟨a,(g a).first⟩))) i
    | .inr ⟨a,x⟩ => (g a).code (fun y => f (.inr ⟨a,y⟩)) z x

theorem branch_run {g : Fin 4 → Proc} (u v : Store) {w : Store} {n : ℕ}
    (h : Runs (g ((pack v).headD 3)) (u++v) w n) :
    Runs (branch u.length g) (u++v) w (n+1+(pack u).length) := by
  intro σ P f z hl o k he
  let a := (pack v).headD 3
  let i : Fin (u.length+1) → σ := f ∘ Sum.inl
  let j (a) (x : (g a).Q) := f (.inr ⟨a,x⟩)
  have hh : ∀ l b, P (i l) b = scan i (fun c => .reset (j c (g c).first)) l b :=
    fun l b => hl (.inl l) b
  have hb : Link (g a) P (j a) z := fun x b => hl (.inr ⟨a,x⟩) b
  obtain ⟨t, ht, hr⟩ := h _ _ _ hb he
  rw [pack_append] at hr
  have hm : P (i 0) ((pack v).headD 3) = .reset (j a (g a).first) := by rw [hh]; rfl
  have hx := Exec.step (Move.reset hm) hr
  have hy := seek hh [] _ (Fin.last _) u rfl hx
  refine ⟨t+1+(pack u).length, by omega, ?_⟩
  rw [pack_append, ← add_assoc, ← add_assoc]
  exact hy

def loop (d : ℕ) (test : Fin 4 → Bool) (body : Proc) : Proc where
  Q := Fin (d+1) ⊕ body.Q
  first := .inl (Fin.last d)
  code f z q := match q with
    | .inl i => scan (f ∘ Sum.inl) (fun a => .reset (if test a then f (.inr body.first) else z)) i
    | .inr j => body.code (f ∘ Sum.inr) (f (.inl (Fin.last d))) j

theorem loop_run {test : Fin 4 → Bool} {body : Proc} (u v : Store)
    {w : Store} {n : ℕ}
    (h : if test ((pack v).headD 3) then
      ∃ y r t, r+t ≤ n ∧ Runs body (u++v) y r ∧ Runs (loop u.length test body) y w t
      else w = u++v) :
    Runs (loop u.length test body) (u++v) w (n+1+(pack u).length) := by
  intro σ P f z hl o k he
  let i : Fin (u.length+1) → σ := f ∘ Sum.inl
  let j : body.Q → σ := f ∘ Sum.inr
  let dst (a : Fin 4) := if test a then j body.first else z
  have hh : ∀ l b, P (i l) b = scan i (fun c => .reset (dst c)) l b :=
    fun l b => hl (.inl l) b
  have hg : ∃ t ≤ n, Exec P (dst ((pack v).headD 3)) [] (pack (u++v)) o (k+t) := by
    split at h
    · rename_i ht
      obtain ⟨y,r,t,hn,hb,hr⟩ := h
      have hb' : Link body P j (i (Fin.last _)) := fun x b => hl (.inr x) b
      obtain ⟨t', ht', hu⟩ := hr _ _ _ hl he
      obtain ⟨r', hr', hv⟩ := hb _ _ _ hb' hu
      refine ⟨t'+r', by omega, ?_⟩
      simp only [dst, if_pos ht, ← add_assoc]
      exact hv
    · rename_i ht
      refine ⟨0, Nat.zero_le _, ?_⟩
      simp only [dst, if_neg ht, ← h, add_zero]
      exact he
  obtain ⟨t, ht, hr⟩ := hg
  have hm : P (i 0) ((pack v).headD 3) = .reset (dst ((pack v).headD 3)) := by rw [hh]; rfl
  rw [pack_append] at hr
  have hx := Exec.step (Move.reset hm) hr
  have hy := seek hh [] _ (Fin.last _) u rfl hx
  refine ⟨t+1+(pack u).length, by omega, ?_⟩
  rw [pack_append, ← add_assoc, ← add_assoc]
  exact hy
def close (p : Proc) : Option p.Q → Fin 4 → Op (Option p.Q)
  | none => fun _ => .done
  | some i => p.code some none i

theorem exec_of_runs {x y : Store} {n : ℕ} (h : Runs p x y n) :
    ∃ t ≤ n, Exec (close p) (some p.first) [] (pack x) (pack y) t := by
  have hl : Link p (close p) some none := fun _ _ => rfl
  simpa only [zero_add] using h _ _ _ hl (Exec.done (r := pack y) rfl)

open Polynomial

def binary (z : ℤ) : Bits := decide (z < 0) :: (Nat.digits 2 z.natAbs).map (· == 1)

def input (f : ℤ[X]) := (List.range (f.natDegree+1)).map (binary ∘ f.coeff)

theorem pack_input (f : ℤ[X]) : pack (input f) = word f := by
  rw [input, pack, List.flatMap_map, word]
  apply List.flatMap_congr
  intro i _
  simp only [Function.comp_apply, record, binary, List.map_cons, List.map_map, bit,
    decide_eq_true_eq, List.cons_append, List.nil_append, List.cons.injEq, true_and]
  congr 1
  apply List.map_congr_left
  intro b hb
  have h := Nat.digits_lt_base (by decide : 1 < 2) hb
  interval_cases b <;> rfl

variable {α β : Type}

def Small (N x : α → ℕ) : Prop := ∃ k : ℕ, ∀ a, x a ≤ (N a+2)^k

/-- 对每个固定的栈前缀深度，用同一段程序处理所有参数，并保留前后文。
时间界依赖输入规模和前缀的编码长度。 -/
def Fast (N : α → ℕ) (x y : α → Store) : Prop :=
  ∀ d : ℕ, ∃ (p : Proc) (k : ℕ), ∀ (a : α) (l r : Store), l.length = d →
    Runs p (l ++ (x a ++ r)) (l ++ (y a ++ r)) ((N a + (pack l).length + 2)^k)

variable {N : α → ℕ} {x y z : α → Store}

theorem Small.refl (N : α → ℕ) : Small N N := ⟨1,fun _ => by simp⟩

theorem Small.const (N : α → ℕ) (k : ℕ) : Small N (fun _ => k) :=
  ⟨k,fun _ => k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)⟩

theorem pow_pair {n i j : ℕ} (hn : 2 ≤ n) : n^i + n^j ≤ n^(i+j+1) := by
  have h₁ := Nat.pow_le_pow_right (show 0 < n by omega) (show i ≤ i+j by omega)
  have h₂ := Nat.pow_le_pow_right (show 0 < n by omega) (show j ≤ i+j by omega)
  rw [pow_succ]
  exact le_trans (show n^i + n^j ≤ n^(i+j)*2 by omega) (Nat.mul_le_mul_left _ hn)

theorem Small.add {u v : α → ℕ} (hu : Small N u) (hv : Small N v) :
    Small N (fun a => u a + v a) := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  exact ⟨i+j+1,fun a => (Nat.add_le_add (hi a) (hj a)).trans (pow_pair (by omega))⟩

theorem Small.mul {u v : α → ℕ} (hu : Small N u) (hv : Small N v) :
    Small N (fun a => u a * v a) := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  exact ⟨i+j,fun a => by rw [pow_add]; exact Nat.mul_le_mul (hi a) (hj a)⟩

theorem Small.mono {u v : α → ℕ} (hu : Small N u) (hv : ∀ a, v a ≤ u a) : Small N v := by
  obtain ⟨k,h⟩ := hu
  exact ⟨k,fun a => (hv a).trans (h a)⟩

theorem Fast.seq (h : Fast N x y) (g : Fast N y z) : Fast N x z := by
  intro d
  obtain ⟨p,i,hp⟩ := h d
  obtain ⟨q,j,hq⟩ := g d
  exact ⟨Stack.seq p q, i+j+1, fun a l r hl =>
    ((hp a l r hl).seq (hq a l r hl)).mono (pow_pair (by omega))⟩

theorem Fast.subst {M : β → ℕ} {u v : β → Store} (h : Fast M u v)
    (g : α → β) (hg : Small N (fun a => M (g a))) :
    Fast N (fun a => u (g a)) (fun a => v (g a)) := by
  intro d
  obtain ⟨p,i,hp⟩ := h d
  obtain ⟨j,hj⟩ := hg
  refine ⟨p,(j+2)*i,fun a l r hl => (hp (g a) l r hl).mono ?_⟩
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  let B := N a + (pack l).length + 2
  have hu : M (g a) ≤ B^j := (hj a).trans (Nat.pow_le_pow_left (by unfold B; omega) _)
  exact le_trans (show M (g a)+(pack l).length+2 ≤ B^j + B^1 by rw [pow_one]; unfold B at *; omega)
    (pow_pair (by unfold B; omega))

theorem Fast.tail (h : Fast N x y) (z : α → Store) :
    Fast N (fun a => x a ++ z a) (fun a => y a ++ z a) := by
  intro d
  obtain ⟨p,i,hp⟩ := h d
  exact ⟨p,i,fun a l r hl => by simpa only [List.append_assoc] using hp a l (z a ++ r) hl⟩

theorem Fast.under (h : Fast N x y) {b : α → Bits} (hb : Small N (fun a => (b a).length)) :
    Fast N (fun a => b a :: x a) (fun a => b a :: y a) := by
  intro d
  obtain ⟨p,i,hp⟩ := h (d+1)
  obtain ⟨j,hj⟩ := hb
  refine ⟨p,(j+3)*i,fun a l r hl => ?_⟩
  have hx := hp a (l++[b a]) r (by simp [hl])
  rw [List.append_assoc, List.append_assoc, pack_append, List.length_append] at hx
  refine hx.mono ?_
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  let B := N a + (pack l).length + 2
  have hu : (b a).length ≤ B^j := (hj a).trans (Nat.pow_le_pow_left (by unfold B; omega) _)
  have he : (pack [b a]).length = (b a).length + 1 := by simp [pack,record]
  rw [he]
  refine le_trans (b := B^j + B^2) ?_ (pow_pair (by unfold B; omega))
  have hB : 2 ≤ B := by unfold B; omega
  have h2 : 2 * B ≤ B^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hB
  unfold B at *
  omega

theorem Fast.loop {m : α → ℕ} (hm : Small N m) (test : Fin 4 → Bool)
    (u : α → ℕ → Store)
    (guard : ∀ a i, i ≤ m a → ∀ r, test ((pack (u a i ++ r)).headD 3) = true ↔ i < m a)
    (h : Fast (fun s : Σ a, Fin (m a) => N s.1)
      (fun s => u s.1 s.2) (fun s => u s.1 (s.2.val+1))) :
    Fast N (fun a => u a 0) (fun a => u a (m a)) := by
  intro d
  obtain ⟨p,i,hp⟩ := h d
  obtain ⟨j,hj⟩ := hm
  refine ⟨Stack.loop d test p,(j+1)+(i+2),fun a l r hl => ?_⟩
  subst d
  let B := N a + (pack l).length + 2
  have hB : 2 ≤ B := by unfold B; omega
  have hC : B^i + ((pack l).length+1) ≤ B^(i+2) := by
    refine le_trans (b := B^i+B^1) ?_ (pow_pair hB)
    rw [pow_one]; unfold B; omega
  have ha (t : ℕ) (ht : t ≤ m a) :
      Runs (Stack.loop l.length test p) (l ++ (u a t ++ r)) (l ++ (u a (m a) ++ r))
        ((m a-t+1)*B^(i+2)) := by
    induction ht using Nat.decreasingInduction with
    | self =>
      have he := loop_run (test := test) (body := p) l (u a (m a) ++ r)
        (w := l ++ (u a (m a) ++ r)) (n := 0) (by rw [if_neg (by rw [guard _ _ le_rfl]; omega)])
      exact he.mono (by rw [Nat.sub_self, zero_add, one_mul]; omega)
    | of_succ t ht ih =>
      have he := hp ⟨a,⟨t,ht⟩⟩ l r rfl
      have hu : test ((pack (u a t ++ r)).headD 3) = true := (guard a t (by omega) r).mpr ht
      refine Runs.mono (loop_run (test := test) (body := p) l (u a t ++ r)
        (n := B^i + (m a-(t+1)+1)*B^(i+2)) ?_) ?_
      · rw [if_pos hu]; exact ⟨_,_,_,le_rfl,he,ih⟩
      · rw [show m a-t+1 = m a-(t+1)+1+1 by omega,
          Nat.add_mul (m a-(t+1)+1) 1, one_mul]
        omega
  refine Runs.mono (ha 0 (Nat.zero_le _)) ?_
  rw [Nat.sub_zero, pow_add _ (j+1) (i+2)]
  apply Nat.mul_le_mul_right
  have hu : m a ≤ B^j := (hj a).trans (Nat.pow_le_pow_left (by unfold B; omega) _)
  have hx := pow_pair (i := j) (j := 0) hB
  rw [pow_zero] at hx
  exact (Nat.add_le_add_right hu 1).trans hx

theorem Fast.branch {b : α → Fin 4}
    (h : ∀ a r, (pack (x a ++ r)).headD 3 = b a)
    (hb : ∀ c, Fast (fun a : {a // b a = c} => N a.val) (fun a => x a.val) (fun a => y a.val)) :
    Fast N x y := by
  intro d
  choose g k hg using (fun c => hb c d)
  let K := ∑ c, k c
  refine ⟨Stack.branch d g, K+2,fun a l r hl => ?_⟩
  subst d
  let B := N a + (pack l).length + 2
  have hu := hg (b a) ⟨a,rfl⟩ l r rfl
  have hr : Runs (g ((pack (x a ++ r)).headD 3)) (l ++ (x a ++ r)) (l ++ (y a ++ r)) (B^(k (b a))) :=
    by rw [h]; exact hu
  refine Runs.mono (branch_run l _ hr) ?_
  have hk : k (b a) ≤ K := Finset.single_le_sum (f := k) (by intros; omega) (Finset.mem_univ _)
  have he := Nat.pow_le_pow_right (show 0 < B by unfold B; omega) hk
  refine le_trans (b := B^K + B^1) ?_ (pow_pair (by unfold B; omega))
  rw [pow_one]
  unfold B at *
  omega

theorem Fast.put (N : α → ℕ) (x : α → Store) : Fast N x (fun a => [] :: x a) := by
  intro d
  refine ⟨empty d, 1,fun a l r hl => ?_⟩
  subst d
  exact Runs.mono (empty_run l _) (by rw [pow_one]; omega)

theorem Fast.delete (N : α → ℕ) (x : α → Store) : Fast N (fun a => [] :: x a) x := by
  intro d
  refine ⟨pop d, 1,fun a l r hl => ?_⟩
  subst d
  exact Runs.mono (delete_run l _) (by rw [pow_one]; omega)

theorem Fast.id (N : α → ℕ) (x : α → Store) : Fast N x x :=
  (Fast.put N x).seq (Fast.delete N x)

theorem Fast.push (N : α → ℕ) (b : Bool) (w : α → Bits) (x : α → Store) :
    Fast N (fun a => w a :: x a) (fun a => (b :: w a) :: x a) := by
  intro d
  refine ⟨Stack.push d b,1,fun a l r hl => ?_⟩
  subst d
  exact Runs.mono (push_run l _ _ _) (by rw [pow_one]; omega)

theorem Fast.pop (N : α → ℕ) (b : α → Bool) (w : α → Bits) (x : α → Store) :
    Fast N (fun a => (b a :: w a) :: x a) (fun a => w a :: x a) := by
  intro d
  refine ⟨Stack.pop d,1,fun a l r hl => ?_⟩
  subst d
  exact Runs.mono (pop_run l _ _ _) (by rw [pow_one]; omega)

theorem Fast.head {b : α → Bool} {w : α → Bits}
    (h : ∀ c, Fast (fun a : {a // b a = c} => N a.val)
      (fun a => w a.val :: x a.val) (fun a => y a.val)) :
    Fast N (fun a => (b a :: w a) :: x a) y := by
  refine Fast.branch (b := fun a => bit (b a)) (fun a r => rfl) (fun c => ?_)
  let S := {a // bit (b a) = c}
  let j : S → {a // b a = decide (c = 1)} := fun a =>
    ⟨a.val, by
      have he : ∀ v : Bool, bit v = c → v = decide (c = 1) := by
        rintro v rfl; cases v <;> rfl
      exact he _ a.property⟩
  exact (Fast.pop _ _ _ _).seq ((h _).subst j (Small.refl _))

theorem Fast.eq {u v : α → Store} (h : Fast N x y) (hu : ∀ a, u a = x a)
    (hv : ∀ a, v a = y a) : Fast N u v := by
  rw [funext hu, funext hv]; exact h

theorem Small.pull {u : α → ℕ} (h : Small N u) (g : β → α) :
    Small (fun b => N (g b)) (fun b => u (g b)) := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,fun b => h _⟩

abbrev Positions (b : α → Bits) := Σ a, Fin (b a).length

def atBit {b : α → Bits} (s : Positions b) := (b s.1)[s.2.val]'s.2.isLt

theorem Fast.fold {b : α → Bits} (hb : Small N (fun a => (b a).length))
    (acc : α → ℕ → Store)
    (h : ∀ c, Fast (fun a : {s : Positions b // atBit s = c} => N a.val.1)
      (fun a => acc a.val.1 a.val.2) (fun a => acc a.val.1 (a.val.2.val+1))) :
    Fast N (fun a => b a :: acc a 0) (fun a => acc a (b a).length) := by
  let S (a : α) (t : ℕ) := (b a).drop t :: acc a t
  have hl : Fast N (fun a => S a 0) (fun a => S a (b a).length) := by
    refine Fast.loop hb (fun i => i != 2) S ?_ ?_
    · intro a i hi r
      by_cases hj : i < (b a).length
      · simp only [S, List.drop_eq_getElem_cons hj]
        change (bit ((b a)[i]) != 2) = true ↔ _
        simp [hj, (bit_small _).1]
      · simp only [S, List.drop_eq_nil_of_le (not_lt.mp hj)]
        change ((2 : Fin 4) != 2) = true ↔ _
        simp [hj]
    · let rest (s : Positions b) := (b s.1).drop (s.2.val+1)
      have hr : Small (fun s : Positions b => N s.1) (fun s => (rest s).length) :=
        (hb.pull Sigma.fst).mono (fun a => by simp [rest])
      refine Fast.eq (Fast.head (b := @atBit _ b) (w := rest)
        (x := fun s => acc s.1 s.2.val) (y := fun s => S s.1 (s.2.val+1))
        (fun c => (h c).under (hr.pull Subtype.val))) ?_ (fun _ => rfl)
      intro s
      simp only [S, atBit, rest, List.drop_eq_getElem_cons s.2.isLt]
  exact (hl.eq (fun a => by simp [S]) (show ∀ a, [] :: acc a (b a).length = S a (b a).length
    from fun a => by simp [S])).seq (Fast.delete _ _)

theorem Fast.reverseAppend {b w : α → Bits} (hb : Small N (fun a => (b a).length)) (x : α → Store) :
    Fast N (fun a => b a :: w a :: x a) (fun a => ((b a).reverse ++ w a) :: x a) := by
  let acc (a : α) (i : ℕ) := (((b a).take i).reverse ++ w a) :: x a
  refine Fast.eq (Fast.fold hb acc ?_) (fun a => by simp [acc]) (fun a => by simp [acc])
  intro c
  refine Fast.eq (Fast.push _ c (fun s : {s : Positions b // atBit s = c} =>
    ((b s.val.1).take s.val.2.val).reverse ++ w s.val.1) (fun s => x s.val.1))
    (fun _ => rfl) ?_
  intro s
  have h := s.property
  unfold atBit at h
  simp [acc, List.take_succ_eq_append_getElem s.val.2.isLt, h]

variable {b w : α → Bits}

abbrev Short (N : α → ℕ) (w : α → Bits) := Small N (fun a => (w a).length)

theorem short_rev (h : Short N b) : Short N (fun a => (b a).reverse) :=
  h.mono fun a => by simp

theorem Fast.discard (hb : Short N b) (x : α → Store) :
    Fast N (fun a => b a :: x a) x :=
  Fast.fold hb (fun a _ => x a) (fun _ => Fast.id _ _)

theorem Fast.reverse (hb : Short N b) (x : α → Store) :
    Fast N (fun a => b a :: x a) (fun a => (b a).reverse :: x a) :=
  ((Fast.put N x).under hb).seq ((Fast.reverseAppend (w := fun _ => []) hb x).eq
    (fun _ => rfl) (fun _ => by simp))

theorem Fast.append (hb : Short N b) (w : α → Bits) (x : α → Store) :
    Fast N (fun a => b a :: w a :: x a) (fun a => (b a ++ w a) :: x a) :=
  (Fast.reverse hb _).seq ((Fast.reverseAppend (w := w) (short_rev hb) x).eq
    (fun _ => rfl) (fun _ => by simp))

theorem Fast.duplicate (hb : Short N b) (x : α → Store) :
    Fast N (fun a => b a :: x a) (fun a => b a :: b a :: x a) := by
  let w (a : α) (i : ℕ) := ((b a).take i).reverse
  let acc (a : α) (i : ℕ) := w a i :: w a i :: x a
  have h : Fast N (fun a => b a :: [] :: [] :: x a)
      (fun a => (b a).reverse :: (b a).reverse :: x a) := by
    refine Fast.eq (Fast.fold hb acc ?_) (fun a => by simp [acc,w]) (fun a => by simp [acc,w])
    intro c
    let S := {s : Positions b // atBit s = c}
    let v (s : S) := w s.val.1 s.val.2.val
    let y (s : S) := x s.val.1
    let M (s : S) := N s.val.1
    have hv : Short M v := (hb.pull (fun s : S => s.val.1)).mono (fun s => by simp [v,w])
    have hg := ((Fast.push M c v y).under hv).seq (Fast.push M c v _)
    refine hg.eq (fun _ => rfl) (fun s => ?_)
    have he := s.property
    unfold atBit at he
    simp [acc, v, w, List.take_succ_eq_append_getElem s.val.2.isLt, he, y]
  exact (((Fast.put N x).seq (Fast.put N _)).under hb).seq
    (h.seq ((((Fast.reverse (short_rev hb) x).under (short_rev hb)).seq
      (Fast.reverse (short_rev hb) _)).eq (fun _ => rfl) (fun _ => by simp)))

theorem Fast.swap (hb : Short N b) (hw : Short N w) (x : α → Store) :
    Fast N (fun a => b a :: w a :: x a) (fun a => w a :: b a :: x a) := by
  let acc (a : α) (i : ℕ) := w a :: ((b a).take i).reverse :: x a
  have h : Fast N (fun a => b a :: w a :: [] :: x a)
      (fun a => w a :: (b a).reverse :: x a) := by
    refine Fast.eq (Fast.fold hb acc ?_) (fun a => by simp [acc]) (fun a => by simp [acc])
    intro c
    let S := {s : Positions b // atBit s = c}
    have hg := (Fast.push (fun s : S => N s.val.1) c
      (fun s => ((b s.val.1).take s.val.2.val).reverse)
      (fun s => x s.val.1)).under (b := fun s => w s.val.1) (hw.pull fun s : S => s.val.1)
    refine hg.eq (fun _ => rfl) (fun s => ?_)
    have he := s.property
    unfold atBit at he
    simp [acc, List.take_succ_eq_append_getElem s.val.2.isLt, he]
  exact (((Fast.put N x).under hw).under hb).seq
    (h.seq (((Fast.reverse (short_rev hb) x).under hw).eq (fun _ => rfl) (fun _ => by simp)))

def quote (b : Bits) : Bits := b.flatMap (fun a => [true,a])
def pair (b w : Bits) := quote b ++ false :: w

theorem quote_length (b : Bits) : (quote b).length = 2*b.length := by
  induction b with
  | nil => rfl
  | cons b l ih => simp [quote] at *; omega

theorem pair_short (hb : Short N b) (hw : Short N w) :
    Short N (fun a => pair (b a) (w a)) :=
  (((Small.const N 2).mul hb).add (hw.add (Small.const N 1))).mono
    (fun a => by simp [pair, quote_length])

theorem Fast.pairing (hb : Short N b) (w : α → Bits) (x : α → Store) :
    Fast N (fun a => b a :: w a :: x a) (fun a => pair (b a) (w a) :: x a) := by
  let u (a : α) := (b a).reverse
  let acc (a : α) (i : ℕ) := pair ((u a).take i).reverse (w a) :: x a
  refine (Fast.reverse hb _).seq (((Fast.push N false w x).under (short_rev hb)).seq ?_)
  refine Fast.eq (Fast.fold (short_rev hb) acc ?_) (fun a => by simp [acc, pair, quote])
    (fun a => by simp only [acc, u, List.take_length, List.reverse_reverse])
  intro c
  let S := {s : Positions u // atBit s = c}
  let y (s : S) := pair ((u s.val.1).take s.val.2.val).reverse (w s.val.1)
  have hg := (Fast.push (fun s : S => N s.val.1) c y (fun s => x s.val.1)).seq
    (Fast.push _ true _ _)
  refine hg.eq (fun _ => rfl) (fun s => ?_)
  have he := s.property
  change (u s.val.1)[s.val.2.val] = c at he
  simp [acc, y, List.take_succ_eq_append_getElem s.val.2.isLt, he, pair, quote]

theorem Fast.unpair (hb : Short N b) (hw : Short N w) (x : α → Store) :
    Fast N (fun a => pair (b a) (w a) :: x a) (fun a => b a :: w a :: x a) := by
  let u (a : α) (i : ℕ) := pair ((b a).drop i) (w a) :: ((b a).take i).reverse :: x a
  have hr : Fast N (fun a => pair (b a) (w a) :: [] :: x a)
      (fun a => (false :: w a) :: (b a).reverse :: x a) := by
    refine Fast.eq (Fast.loop hb (fun v => v == 1) u ?_ ?_)
      (fun _ => by simp [u]) (fun a => by simp [u,pair,quote])
    · intro a i hi r
      by_cases h : i < (b a).length
      · simp only [u, List.drop_eq_getElem_cons h]
        exact iff_of_true rfl h
      · simp only [u, List.drop_eq_nil_of_le (not_lt.mp h)]
        exact iff_of_false (by change ¬ ((0:Fin 4) == 1) = true; decide) h
    · let z (s : Positions b) := pair ((b s.1).drop (s.2.val+1)) (w s.1)
      let t (s : Positions b) := ((b s.1).take s.2.val).reverse
      let m (s : Positions b) := N s.1
      have hz : Short m z := pair_short
        ((hb.pull Sigma.fst).mono (fun s => by simp)) (hw.pull Sigma.fst)
      refine (Fast.eq (Fast.pop m (fun _ => true) (fun s => atBit s :: z s)
        (fun s => t s :: x s.1)) ?_ (fun _ => rfl)).seq ?_
      · intro s
        simp only [u, List.drop_eq_getElem_cons s.2.isLt]
        rfl
      · apply Fast.head
        intro c
        let S := {s : Positions b // atBit s = c}
        have hh := (Fast.push (fun s : S => m s.val) c (fun s => t s.val)
          (fun s => x s.val.1)).under (b := fun s => z s.val) (hz.pull Subtype.val)
        refine hh.eq (fun _ => rfl) (fun s => ?_)
        have he := s.property
        unfold atBit at he
        simp [u, z, t, List.take_succ_eq_append_getElem s.val.2.isLt, he]
  refine ((Fast.put N x).under (pair_short hb hw)).seq (hr.seq ?_)
  refine (Fast.pop N (fun _ => false) w (fun a => (b a).reverse :: x a)).seq ?_
  exact (((Fast.reverse (short_rev hb) x).under hw).eq (fun _ => rfl)
    (show ∀ a, w a :: b a :: x a = _ from fun _ => by simp)).seq (Fast.swap hw hb x)

abbrev Domain := {f : ℤ[X] // f.Monic ∧ f.coeff 0 = 1}

def inputSize (f : Domain) := (word f.val).length

end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack
open Editor

def gather (w : Bits) (u : Store) : Bits := u.foldl (fun y b => pair b y) w

private theorem pack_cons (w : Bits) (u : Store) :
    (pack (w::u)).length = w.length + 1 + (pack u).length := by simp [pack,record]; omega

theorem gather_bound (w : Bits) (u : Store) :
    (gather w u).length ≤ w.length + 2*(pack u).length := by
  induction u generalizing w with
  | nil => simp [gather,pack]
  | cons b u ih =>
    have h := ih (pair b w)
    change (gather (pair b w) u).length ≤ _
    rw [pack_cons]
    have : (pair b w).length = 2*b.length+(w.length+1) := by simp [pair,quote_length]
    omega

theorem gather_step :
    ∃ p k, ∀ (w b : Bits) (u : Store),
      Runs p (w :: b :: u) (pair b w :: u) ((w.length+b.length+2)^k) := by
  let N (a : Bits × Bits) := a.1.length+a.2.length
  have hw : Short N Prod.fst := ⟨1, fun a => by simp [N]; omega⟩
  have hb : Short N Prod.snd := ⟨1, fun a => by simp [N]; omega⟩
  obtain ⟨p,k,h⟩ := ((Fast.swap hw hb (fun _ => [])).seq
    (Fast.pairing hb Prod.fst _)) 0
  refine ⟨p,k,fun w b u => ?_⟩
  simpa only [N, List.nil_append, List.cons_append, show pack [] = [] from rfl,
    List.length_nil, add_zero] using h (w,b) [] u rfl

def gatherLoop (p : Proc) := loop 1 (fun a => a != 3) p

theorem gather_runs {p : Proc} {k : ℕ}
    (hp : ∀ (w b : Bits) (u : Store),
      Runs p (w :: b :: u) (pair b w :: u) ((w.length+b.length+2)^k))
    (w : Bits) (u : Store) (B : ℕ) (hB : w.length+2*(pack u).length+2 ≤ B) :
    Runs (gatherLoop p) (w::u) [gather w u] ((u.length+1)*(B^k+B)) := by
  induction u generalizing w with
  | nil =>
    have h := loop_run (body := p) (test := fun a => a != 3) [w] [] (n := 0)
      (w := [w]) (by rw [if_neg (by change ¬ ((3 : Fin 4) != 3) = true; decide)]; rfl)
    refine Runs.mono h ?_
    simp only [List.length_nil, zero_add, one_mul, pack_cons, show pack [] = [] from rfl, add_zero]
    omega
  | cons b u ih =>
    rw [pack_cons] at hB
    have hc : (pair b w).length = 2*b.length + (w.length+1) := by simp [pair, quote_length]
    have h := ih (pair b w) (by omega)
    have ht : ((pack (b::u)).headD 3 != 3) = true := by
      cases b with
      | nil => rfl
      | cons a b => exact bne_iff_ne.mpr (bit_small a).2
    refine Runs.mono (loop_run (body := p) (test := fun a => a != 3)
      [w] (b::u) (w := [gather (pair b w) u])
      (n := B^k+(u.length+1)*(B^k+B)) ?_) ?_
    · rw [if_pos ht]
      exact ⟨_, B^k, _,le_rfl,(hp w b u).mono (Nat.pow_le_pow_left (by omega) _),h⟩
    · rw [List.length_cons, Nat.add_mul (u.length+1) 1, one_mul, pack_cons]
      simp only [show pack [] = [] from rfl, List.length_nil]
      omega

theorem serialize :
    ∃ p k, ∀ u : Store, Runs p u [gather [] u] (((pack u).length+2)^k) := by
  obtain ⟨p,k,hp⟩ := gather_step
  refine ⟨seq (empty 0) (gatherLoop p), 1+(2*k+2+1)+2,fun u => ?_⟩
  let A := (pack u).length+2
  have ha : 2 ≤ A := by unfold A; omega
  have hb : ([] : Bits).length+2*(pack u).length+2 ≤ A^2 := by
    have h := Nat.mul_le_mul_left A ha
    rw [sq]; simp only [List.length_nil]; unfold A at *; omega
  have hc : u.length+1 ≤ A := by
    have := List.count_le_length (l := pack u) (a := (2:Fin 4))
    rw [(pack_ok u).2] at this
    unfold A; omega
  have h := gather_runs hp [] u (A^2) hb
  refine Runs.mono ((empty_run [] u).seq h) ?_
  change 1+(u.length+1)*((A^2)^k+A^2) ≤ A^(1+(2*k+2+1)+2)
  have hu : (u.length+1)*((A^2)^k+A^2) ≤ A^(1+(2*k+2+1)) := by
    rw [pow_add A 1, pow_one, ← pow_mul]
    exact Nat.mul_le_mul hc (pow_pair ha)
  have hx := pow_pair (i := 1+(2*k+2+1)) (j := 1) ha
  rw [pow_one] at hx
  exact le_trans (by omega) hx

end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack

def unary (n : ℕ) : Bits := List.replicate n true

variable {α : Type} {N n : α → ℕ}

theorem expand (h : Small N n) :
    Fast N (fun a => [unary (n a)]) (fun a => List.replicate (n a) []) := by
  have hb : Short N (fun a => unary (n a)) := h.mono (fun a => by simp [unary])
  refine Fast.eq (Fast.fold hb (fun _ i => List.replicate i []) ?_)
    (fun _ => rfl) (by simp [unary])
  intro c
  exact (Fast.put _ _).eq (fun _ => rfl) (fun s => by rw [List.replicate_succ])

def data (a : Domain) := gather [] (input a.val)

theorem data_short : Short inputSize data := by
  refine ((Small.const _ 2).mul (Small.refl inputSize)).mono (fun a => ?_)
  simpa only [List.length_nil, zero_add, pack_input, inputSize, data] using
    gather_bound [] (input a.val)

theorem compile {n : Domain → ℕ} (hn : Small inputSize n)
    (h : Fast inputSize (fun a => [data a]) (fun a => [unary (n a)])) :
    ∃ p k, ∀ a : Domain, Runs p (input a.val) (List.replicate (n a) []) ((inputSize a+2)^k) := by
  obtain ⟨p,k,hp⟩ := serialize
  obtain ⟨q,j,hq⟩ := (h.seq (expand hn)) 0
  refine ⟨seq p q,k+j+1,fun a => ?_⟩
  have he := hp (input a.val)
  rw [pack_input] at he
  have hh : Runs q [data a] (List.replicate (n a) []) ((inputSize a+2)^j) := by
    simpa only [List.nil_append, List.append_nil, show pack [] = [] from rfl,
      List.length_nil, add_zero] using hq a [] [] rfl
  exact (he.seq hh).mono (pow_pair (by omega))

end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack

noncomputable def answer (a : Domain) := (Grid.labels a.val a.property.1).card

theorem main_of_algorithm
    (h : Fast inputSize (fun a => [data a]) (fun a => [unary (answer a)])) :
    type_of% @OMA.S_mo_188253.main := by
  have hn : Small inputSize answer := by
    refine (Small.refl inputSize).mono (fun a => ?_)
    rw [answer, Grid.labels_card]
    exact (factorCount_lt_length _ a.property.1).le
  obtain ⟨p,k,hp⟩ := compile hn h
  refine Editor.of_editor (close p) (s := some p.first) (C := 2^k) (k := k) ?_
  intro f hf h0
  let a : Domain := ⟨f,hf,h0⟩
  obtain ⟨t,ht,he⟩ := exec_of_runs (hp a)
  rw [pack_input] at he
  refine ⟨_,t,?_,he,(pack_ok _).2.trans ((List.length_replicate).trans (Grid.labels_card hf))⟩
  rw [← Nat.mul_pow]
  exact ht.trans (Nat.pow_le_pow_left (by change (word f).length+2 ≤ _; omega) _)

end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack
open Editor

variable {α β : Type}

private theorem exec_length {σ : Type} {P : σ → Fin 4 → Op σ} {s l r z m}
    (h : Exec P s l r z m) (hn : 3 ∉ l++r) : z.length ≤ l.length+r.length+m := by
  induction h with
  | done _ => simp
  | step h _ ih =>
    obtain ⟨hn', hlen⟩ := move_bounds _ h hn
    exact (ih hn').trans (by omega)

structure Env (α : Type) where
  N : α → ℕ
  src : α → Bits
  short : Short N src

variable {E : Env α} {u v w : α → Bits}

/-- 从环境编码出发，能在多项式时间内取得指定的位串。 -/
def Get (E : Env α) (u : α → Bits) : Prop := Fast E.N (fun a => [E.src a]) (fun a => [u a])

def Env.reindex (E : Env α) (g : β → α) : Env β :=
  ⟨fun b => E.N (g b), fun b => E.src (g b), E.short.pull g⟩

theorem Env.source (E : Env α) : Get E E.src := Fast.id _ _

namespace Get

theorem small (h : Get E u) : Short E.N u := by
  obtain ⟨p,k,hp⟩ := h 0
  have hb : Small E.N (fun a => (E.N a+2)^k) := ⟨k,fun _ => le_rfl⟩
  refine (E.short.add hb).mono (fun a => ?_)
  have hr : Runs p [E.src a] [u a] ((E.N a+2)^k) := by
    simpa only [List.nil_append, List.append_nil, show pack [] = [] from rfl, List.length_nil,
      add_zero] using hp a [] [] rfl
  obtain ⟨t,ht,he⟩ := exec_of_runs hr
  have hl := exec_length he (pack_ok _).1
  rw [pack_cons, pack_cons, List.length_nil] at hl
  omega

theorem eq (h : Get E u) (hv : ∀ a, v a = u a) : Get E v := by rw [funext hv]; exact h

theorem pull (h : Get E u) (g : β → α) : Get (E.reindex g) (fun b => u (g b)) :=
  Fast.subst h g (Small.refl _)

theorem after (h : Get E u) (g : Fast E.N (fun a => [u a]) (fun a => [v a])) : Get E v :=
  Fast.seq h g

theorem const (E : Env α) (b : Bits) : Get E (fun _ => b) := by
  induction b with
  | nil => exact (Fast.discard E.short (fun _ => [])).seq (Fast.put _ _)
  | cons b l ih => exact ih.after (Fast.push _ _ _ _)

theorem both (h : Get E u) (g : Get E v) :
    Fast E.N (fun a => [E.src a]) (fun a => [u a,v a]) := by
  have hu := Fast.tail h (fun a => [v a])
  have hv := Fast.under g E.short
  exact (Fast.duplicate E.short (fun _ => [])).seq (hv.seq hu)

theorem pairing (h : Get E u) (g : Get E v) : Get E (fun a => pair (u a) (v a)) :=
  (h.both g).seq (Fast.pairing h.small v _)

theorem append (h : Get E u) (g : Get E v) : Get E (fun a => u a ++ v a) :=
  (h.both g).seq (Fast.append h.small v _)

theorem reverse (h : Get E u) : Get E (fun a => (u a).reverse) :=
  h.after (Fast.reverse h.small _)

theorem cons (h : Get E u) (b : Bool) : Get E (fun a => b :: u a) :=
  h.after (Fast.push E.N b u _)

theorem unpair (h : Get E (fun a => pair (u a) (v a))) :
    Get E u ∧ Get E v := by
  have hu : Short E.N u := h.small.mono fun a => by simp [pair,quote_length]; omega
  have hv : Short E.N v := h.small.mono fun a => by simp [pair,quote_length]; omega
  have ha := Fast.seq h (Fast.unpair hu hv (fun _ => []))
  exact ⟨ha.seq ((Fast.discard hv (fun _ => [])).under hu), ha.seq (Fast.discard hu _)⟩

end Get
end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack

variable {α β : Type} {E : Env α} {b u v : α → Bits}

def Env.extend (E : Env α) (hu : Short E.N u) : Env α :=
  ⟨E.N,fun a => pair (u a) (E.src a), pair_short hu E.short⟩

theorem Env.bound (E : Env α) (hu : Short E.N u) : Get (E.extend hu) u :=
  (Get.unpair (u := u) (v := E.src) (E.extend hu).source).1

theorem Get.lift (h : Get E v) (hu : Short E.N u) : Get (E.extend hu) v :=
  (Get.unpair (u := u) (v := E.src) (E.extend hu).source).2.after h

theorem Get.bind (h : Get E u) (g : Get (E.extend h.small) v) : Get E v :=
  (h.pairing E.source).after g

abbrev Each (b : α → Bits) (c : Bool) := {s : Positions b // atBit s = c}

def Env.iter (E : Env α) (b : α → Bits) (c : Bool) :=
  E.reindex (fun s : Each b c => s.val.1)

/-- 用已读位数作索引。循环里允许复用整个输入，累加器必须有统一的长度界。 -/
theorem Get.fold (h : Get E b) (u : α → ℕ → Bits)
    (h0 : Get E (fun a => u a 0))
    (hs : ∀ c, Short (E.iter b c).N (fun s => u s.val.1 s.val.2.val))
    (hstep : ∀ c, Get ((E.iter b c).extend (hs c))
      (fun s => u s.val.1 (s.val.2.val+1))) :
    Get E (fun a => u a (b a).length) := by
  let acc (a : α) (i : ℕ) := [pair (u a i) (E.src a)]
  have hr := h.both (h0.pairing E.source)
  have hf : Fast E.N (fun a => b a :: acc a 0)
      (fun a => acc a (b a).length) := by
    apply Fast.fold h.small
    intro c
    exact (hstep c).pairing ((E.iter b c).source.lift (hs c))
  have hv : Get E (fun a => pair (u a (b a).length) (E.src a)) := hr.seq hf
  exact hv.unpair.1

def firstBit : Bits → Fin 4
  | [] => 2
  | c :: _ => bit c

theorem Get.by_first (h : Get E b)
    (hc : ∀ c, Get (E.reindex (fun s : {a // firstBit (b a) = c} => s.val))
      (fun s => u s.val)) : Get E u := by
  refine Fast.seq (h.both E.source) (Fast.branch (b := fun a => firstBit (b a)) ?_ ?_)
  · intro a r
    cases b a <;> rfl
  · intro c
    let S := {a // firstBit (b a) = c}
    exact (Fast.discard (b := fun s : S => b s.val) (h.small.pull Subtype.val)
      (fun s => [E.src s.val])).seq (hc c)

theorem Get.tail (h : Get E b) : Get E (fun a => (b a).tail) := by
  have aux (d : ℕ) : ∃ g : Fin 4 → Proc, ∀ (c : Fin 4) (a : α), firstBit (b a) = c →
      ∀ (l r : Store), l.length = d → Runs (g c) (l++b a::r) (l++(b a).tail::r)
        ((pack l).length+1+((pack l).length+1)) := by
    refine ⟨fun c => if c = 2 then seq (empty d) (pop d) else pop d,?_⟩
    intro c a hc l r hl
    subst c d
    cases b a with
    | nil =>
      simp only [firstBit, if_true]
      exact (empty_run l _).seq (delete_run l _)
    | cons t w =>
      cases t <;> exact Runs.mono (pop_run l r w _) (by omega)
  apply h.after
  intro d
  obtain ⟨g,hg⟩ := aux d
  refine ⟨branch d g,3,fun a l r hl => ?_⟩
  have he : (pack (b a :: r)).headD 3 = firstBit (b a) := by cases b a <;> rfl
  subst d
  refine Runs.mono (branch_run l (b a::r) (hg _ a he.symm l r rfl)) ?_
  have hB : 2 ≤ E.N a + (pack l).length + 2 := by omega
  have hh := Nat.mul_le_mul (Nat.mul_le_mul hB hB) (le_refl (E.N a+(pack l).length+2))
  rw [pow_succ, sq]
  omega

end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack

abbrev Num {α : Type} (E : Env α) (n : α → ℕ) := Get E (fun a => unary (n a))

variable {α β : Type} {E : Env α} {m n : α → ℕ} {u v : α → Bits}

theorem unary_len (n : ℕ) : (unary n).length = n := List.length_replicate

theorem Num.bound (h : Num E n) : Small E.N n :=
  h.small.mono (fun _ => (unary_len _).ge)

theorem Num.const (E : Env α) (n : ℕ) : Num E (fun _ => n) := Get.const E _

theorem Num.add (h : Num E m) (g : Num E n) : Num E (fun a => m a+n a) :=
  (h.append g).eq (fun a => by simp only [unary,List.replicate_add])

theorem Num.sub_one (h : Num E n) : Num E (fun a => n a-1) :=
  h.tail.eq (fun a => by change unary (n a - 1) = (unary (n a)).tail; cases n a <;> simp [unary,List.replicate_succ])

theorem Num.pull (h : Num E n) (g : β → α) : Num (E.reindex g) (fun s => n (g s)) :=
  Get.pull h g

theorem Num.lift (h : Num E n) (hu : Short E.N u) : Num (E.extend hu) n := Get.lift h hu

abbrev Steps (n : α → ℕ) := {p : α × ℕ // p.2 < n p.1}

def Env.step (E : Env α) (n : α → ℕ) := E.reindex (fun s : Steps n => s.val.1)

theorem Num.iterate (h : Num E n) (f : α → ℕ → Bits)
    (h0 : Get E (fun a => f a 0))
    (hs : Short (E.step n).N (fun s => f s.val.1 s.val.2))
    (hg : Get ((E.step n).extend hs) (fun s => f s.val.1 (s.val.2+1))) :
    Get E (fun a => f a (n a)) := by
  let b (a : α) := unary (n a)
  let g (c : Bool) (s : Each b c) : Steps n :=
    ⟨(s.val.1,s.val.2.val),by simpa only [b,unary_len] using s.val.2.isLt⟩
  exact (Get.fold h f h0 (fun c => hs.pull (g c)) (fun c => hg.pull (g c))).eq
    (fun a => by rw [unary_len])

end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack
variable {α : Type} {E : Env α} {m n : α → ℕ} {u v : α → Bits}

theorem Num.iterateNum (h : Num E n) (f : α → ℕ → ℕ)
    (h0 : Num E (fun a => f a 0))
    (hs : Small (E.step n).N (fun s => f s.val.1 s.val.2))
    (hg : ∀ (M : Env (Steps n)), (∀ {w : Steps n → Bits}, Get (E.step n) w → Get M w) →
      Num M (fun s => f s.val.1 s.val.2) → Num M (fun s => f s.val.1 (s.val.2+1))) :
    Num E (fun a => f a (n a)) := by
  have hv : Short (E.step n).N (fun s => unary (f s.val.1 s.val.2)) :=
    hs.mono fun _ => (unary_len _).le
  exact h.iterate (fun a i => unary (f a i)) h0 hv
    (hg _ (fun {_} t => t.lift hv) ((E.step n).bound hv))

theorem Num.mul (h : Num E m) (g : Num E n) : Num E (fun a => m a*n a) := by
  refine g.iterateNum (fun a i => m a*i) (by simpa using Num.const E 0) ?_ ?_
  · refine ((h.bound.mul g.bound).pull (fun s : Steps n => s.val.1)).mono
      (fun s => Nat.mul_le_mul_left _ s.property.le)
  · intro M lift h₁
    have hm : Num M (fun s => m s.val.1) := lift (h.pull (fun s : Steps n => s.val.1))
    simp only [Nat.mul_succ]
    exact h₁.add hm

theorem Num.sub (h : Num E m) (g : Num E n) : Num E (fun a => m a-n a) := by
  refine g.iterateNum (fun a i => m a-i) (by simpa using h) ?_ ?_
  · exact (h.bound.pull (fun s : Steps n => s.val.1)).mono (fun _ => Nat.sub_le ..)
  · intro M _ h₁
    simp only [← Nat.sub_sub]
    exact h₁.sub_one

theorem Num.pow (h : Num E n) (e : ℕ) : Num E (fun a => n a ^ e) := by
  induction e with
  | zero => simpa using Num.const E 1
  | succ e ih => simpa only [pow_succ] using ih.mul h

theorem Get.len (h : Get E u) : Num E (fun a => (u a).length) := by
  refine h.fold (fun _ i => unary i) (Num.const E 0) ?_ ?_
  · intro c
    refine (h.small.pull (fun s : Each u c => s.val.1)).mono (fun s => ?_)
    rw [unary_len]; exact s.val.2.isLt.le
  · intro c
    exact (((E.iter u c).bound _).cons true).eq (fun _ => by rw [unary, List.replicate_succ]; rfl)

theorem Get.drop (h : Get E u) (hn : Num E n) :
    Get E (fun a => (u a).drop (n a)) := by
  refine hn.iterate (fun a i => (u a).drop i) (by simpa using h) ?_ ?_
  · exact (h.small.pull (fun s : Steps n => s.val.1)).mono (fun _ => by simp)
  · exact ((E.step n).bound _).tail.eq fun s => by simp

end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack
variable {α β : Type} {E : Env α} {m n : α → ℕ} {u v : α → Bits}

def Test (E : Env α) (p : α → Prop) : Prop :=
  ∃ b c, Get E b ∧ ∀ a, p a ↔ firstBit (b a) = c

variable {p q : α → Prop}

theorem Test.pull (h : Test E p) (g : β → α) : Test (E.reindex g) (fun a => p (g a)) := by
  obtain ⟨b,c,hb,hh⟩ := h
  exact ⟨_,c,hb.pull g,fun a => hh _⟩

theorem Test.lift (h : Test E p) (hu : Short E.N u) : Test (E.extend hu) p := by
  obtain ⟨b,c,hb,hh⟩ := h
  exact ⟨_,c,hb.lift hu,hh⟩

theorem Test.split (h : Test E p)
    (ht : Get (E.reindex (fun a : {a // p a} => a.val)) (fun a => u a.val))
    (hf : Get (E.reindex (fun a : {a // ¬p a} => a.val)) (fun a => u a.val)) :
    Get E u := by
  obtain ⟨b,c,hb,hh⟩ := h
  refine hb.by_first (fun i => ?_)
  let S := {a // firstBit (b a) = i}
  by_cases hi : i = c
  · exact ht.pull (fun a : S => ⟨a.val,(hh _).mpr (a.property.trans hi)⟩)
  · exact hf.pull (fun a : S => ⟨a.val,fun t => hi (a.property.symm.trans ((hh _).mp t))⟩)

theorem Test.ite [∀ a, Decidable (p a)] (h : Test E p) (hu : Get E u) (hv : Get E v) :
    Get E (fun a => if p a then u a else v a) :=
  h.split ((hu.pull _).eq (fun a => if_pos a.property))
    ((hv.pull _).eq (fun a => if_neg a.property))

theorem Test.truth [∀ a, Decidable (p a)] (h : Test E p) :
    Get E (fun a => [decide (p a)]) :=
  (h.ite (Get.const _ [true]) (Get.const _ [false])).eq
    (fun a => by by_cases ha : p a <;> simp [ha])

theorem Test.of_truth [∀ a, Decidable (p a)] (h : Get E (fun a => [decide (p a)])) :
    Test E p := by
  refine ⟨_,1,h,fun a => ?_⟩
  by_cases ha : p a <;> simp [ha,firstBit,bit]

theorem Test.not (h : Test E p) : Test E (fun a => ¬p a) := by
  classical
  apply Test.of_truth
  exact (h.ite (Get.const _ [false]) (Get.const _ [true])).eq
    (fun a => by by_cases ha : p a <;> simp [ha])

theorem Test.and (h : Test E p) (g : Test E q) : Test E (fun a => p a ∧ q a) := by
  classical
  apply Test.of_truth
  exact (h.ite g.truth (Get.const _ [false])).eq
    (fun a => by by_cases ha : p a <;> simp [ha])

theorem Test.congr (h : Test E p) (hp : ∀ a, q a ↔ p a) : Test E q := by
  rw [funext (fun a => propext (hp a))]; exact h

theorem Test.or (h : Test E p) (g : Test E q) : Test E (fun a => p a ∨ q a) :=
  (h.not.and g.not).not.congr fun _ => by tauto

theorem Get.nil (h : Get E u) : Test E (fun a => u a = []) := by
  refine ⟨_,2,h,fun a => ?_⟩
  change u a = [] ↔ firstBit (u a) = 2
  cases u a with
  | nil => simp [firstBit]
  | cons c l => simp [firstBit, (bit_small c).1]

theorem Num.le (h : Num E m) (g : Num E n) : Test E (fun a => m a ≤ n a) :=
  (h.sub g).nil.congr fun a => by simp [unary, Nat.sub_eq_zero_iff_le]

theorem Num.lt (h : Num E m) (g : Num E n) : Test E (fun a => m a < n a) :=
  (g.le h).not.congr fun _ => by simp

theorem Num.equal (h : Num E m) (g : Num E n) : Test E (fun a => m a = n a) :=
  ((h.le g).and (g.le h)).congr fun _ => le_antisymm_iff

end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack
variable {α β : Type} {E : Env α} {M : Env β}
    {m n : α → ℕ} {u : α → Bits} {p : α → Prop}

def Extends (E : Env α) (M : Env β) (f : β → α) : Prop :=
  ∀ ⦃w⦄, Get E w → Get M (fun b => w (f b))

variable {f : β → α}

theorem Extends.num (e : Extends E M f) (h : Num E n) : Num M (fun b => n (f b)) := e h

theorem Extends.test (e : Extends E M f) (h : Test E p) : Test M (fun b => p (f b)) := by
  obtain ⟨u,c,hu,hh⟩ := h
  exact ⟨_,c,e hu,fun _ => hh _⟩

theorem Extends.trans {γ : Type} {F : Env γ} {g : γ → β}
    (e : Extends E M f) (e' : Extends M F g) : Extends E F (fun x => f (g x)) :=
  fun {_} h => e' (e h)

def idx {n : α → ℕ} (s : Steps n) := s.val.2
def arg {n : α → ℕ} (s : Steps n) := s.val.1

theorem Num.idx_small (h : Num E n) : Small (E.step n).N (@idx _ n) :=
  (h.bound.pull arg).mono fun s => s.property.le

theorem Num.indexed (h : Num E n) (v : α → ℕ → Bits)
    (h0 : Get E (fun a => v a 0))
    (hs : Short (E.step n).N (fun s => v (arg s) (idx s)))
    (step : ∀ M : Env (Steps n), Extends E M arg → Num M idx →
      Get M (fun s => v (arg s) (idx s)) →
      Get M (fun s => v (arg s) (idx s+1))) :
    Get E (fun a => v a (n a)) := by
  have hi : Short (E.step n).N (fun s => unary (idx s)) :=
    h.idx_small.mono fun _ => (unary_len _).le
  have hr := pair_short hi hs
  let M := (E.step n).extend hr
  have e : Extends E M arg := fun {_} hw => (hw.pull arg).lift hr
  obtain ⟨hx,hy⟩ := Get.unpair ((E.step n).bound hr)
  have hu := (hx.cons true).eq
    (v := fun s => unary (idx s+1)) (fun s => by rw [unary,List.replicate_succ]; rfl)
  have hz := h.iterate (fun a i => pair (unary i) (v a i))
    ((Num.const E 0).pairing h0) hr (hu.pairing (step M e hx hy))
  exact hz.unpair.2

theorem Test.from_bits (h : Get E u) (hu : ∀ a, p a ↔ u a = [true])
    (hb : ∀ a, u a = [true] ∨ u a = [false]) : Test E p := by
  refine ⟨_,1,h,fun a => ?_⟩
  rw [hu]
  rcases hb a with he | he <;> simp [he,firstBit,bit]

theorem Num.some (h : Num E n) (P : α → ℕ → Prop)
    (g : ∀ M : Env (Steps n), Extends E M arg → Num M idx →
      Test M (fun s => P (arg s) (idx s))) :
    Test E (fun a => ∃ i < n a, P a i) := by
  classical
  let Q (a : α) (j : ℕ) := ∃ i < j, P a i
  let u (a : α) (j : ℕ) := [decide (Q a j)]
  apply Test.of_truth
  refine h.indexed u ((Get.const E [false]).eq (fun _ => by simp [u,Q]))
    ((Small.const _ 1).mono (fun _ => le_rfl)) ?_
  intro M e hi hx
  have ht : Test M (fun s => Q (arg s) (idx s)) := Test.of_truth hx
  refine (ht.or (g M e hi)).truth.eq (fun s => ?_)
  have hh (a : α) (j : ℕ) : Q a (j+1) ↔ Q a j ∨ P a j := by
    unfold Q
    constructor
    · rintro ⟨i,hi,hp⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|he
      · exact Or.inr (he ▸ hp)
      · exact Or.inl ⟨_,he,hp⟩
    · rintro (⟨i,hi,hp⟩|hp)
      · exact ⟨i,by omega,hp⟩
      · exact ⟨j,by omega,hp⟩
  simp only [u,hh]

theorem Num.all (h : Num E n) (P : α → ℕ → Prop)
    (g : ∀ M : Env (Steps n), Extends E M arg → Num M idx →
      Test M (fun s => P (arg s) (idx s))) :
    Test E (fun a => ∀ i < n a, P a i) :=
  (h.some (fun a i => ¬P a i) (fun M e hi => (g M e hi).not)).not.congr
    (fun _ => by simp)

end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack

def digits (x : ℕ) : Bits := (Nat.digits 2 x).map (· == 1)

theorem digits_len (x i : ℕ) : (digits x).length ≤ i ↔ x < 2^i := by
  rw [digits,List.length_map,Nat.digits_length_le_iff (by decide : 1 < 2)]

theorem digits_lt (x : ℕ) : x < 2^(digits x).length := (digits_len _ _).mp le_rfl

theorem digits_drop (x i : ℕ) : (digits x).drop i = digits (x/2^i) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    by_cases h : x = 0
    · simp [h,digits]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ← ih, digits,
      Nat.digits_eq_cons_digits_div (by decide : 1 < 2) h]; rfl

theorem digits_pos {x : ℕ} (h : x ≠ 0) :
    digits x = decide (x%2=1) :: digits (x/2) := by
  rw [digits, Nat.digits_eq_cons_digits_div (by decide : 1 < 2) h, List.map_cons]
  simp [digits]
  rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [h] <;> rfl

abbrev Bin {α : Type} (E : Env α) (x : α → ℕ) := Get E (fun a => digits (x a))

variable {α β : Type} {E : Env α} {M : Env β} {g : β → α}
  {x y n i : α → ℕ} {u : α → Bits} {p : α → Prop}

theorem Bin.size (h : Bin E x) : Num E (fun a => (digits (x a)).length) := h.len

theorem Extends.bin (e : Extends E M g) (h : Bin E x) : Bin M (fun b => x (g b)) := e h

theorem Bin.const (E : Env α) (n : ℕ) : Bin E (fun _ => n) := Get.const _ _

theorem Bin.zero (h : Bin E x) : Test E (fun a => x a = 0) := by
  refine h.nil.congr (fun a => ?_)
  simp [digits,Nat.digits_eq_nil_iff_eq_zero]

theorem Bin.shr (h : Bin E x) (hi : Num E i) : Bin E (fun a => x a/2^i a) :=
  (h.drop hi).eq (fun _ => (digits_drop _ _).symm)

theorem Bin.low (h : Bin E x) : Test E (fun a => x a%2 = 1) := by
  refine ⟨_,1,h,fun a => ?_⟩
  change x a % 2 = 1 ↔ firstBit (digits (x a)) = 1
  by_cases hz : x a = 0
  · rw [hz]; decide
  rw [digits_pos hz]
  by_cases ht : x a % 2 = 1 <;> simp [ht, firstBit, bit]

theorem Test.toNum [∀ a, Decidable (p a)] (h : Test E p) :
    Num E (fun a => if p a then 1 else 0) :=
  (h.ite (Num.const E 1) (Num.const E 0)).eq
    (fun a => by by_cases hp : p a <;> simp only [hp, if_pos, if_neg, not_false_eq_true])

theorem Bin.mod2 (h : Bin E x) : Num E (fun a => x a%2) :=
  h.low.toNum.eq (fun a => by congr 1; dsimp only; split <;> omega)

theorem Test.binIf [∀ a, Decidable (p a)] (h : Test E p) (hx : Bin E x) (hy : Bin E y) :
    Bin E (fun a => if p a then x a else y a) :=
  (h.ite hx hy).eq (fun a => by dsimp only; split <;> rfl)

theorem Bin.twicePlus (h : Bin E x) (hi : Num E i) (h2 : ∀ a, i a < 2) :
    Bin E (fun a => 2*x a+i a) := by
  have hu := (hi.equal (Num.const E 1)).truth.append h
  refine ((h.zero.and (hi.equal (Num.const E 0))).ite (Bin.const _ 0) hu).eq (fun a => ?_)
  have hv := h2 a
  by_cases hz : x a = 0 ∧ i a = 0
  · rw [if_pos hz]; simp [hz.1,hz.2]
  rw [if_neg hz, digits_pos (show 2*x a+i a ≠ 0 by omega),
    show (2*x a+i a)%2 = i a by omega, show (2*x a+i a)/2=x a by omega]
  rfl

theorem Bin.of_columns (hn : Num E n) (hx : ∀ a, x a < 2^n a)
    (hb : ∀ {β : Type} (M : Env β) (g : β → α), Extends E M g →
      ∀ j, Num M j → Num M (fun a => (x (g a)/2^(j a))%2)) :
    Bin E x := by
  let v (a : α) (i : ℕ) := digits (x a / 2^(n a-i))
  have h0 : Get E (fun a => v a 0) :=
    (Bin.const E 0).eq fun a => by simp [v,Nat.div_eq_of_lt (hx a)]
  have hs : Short (E.step n).N (fun s => v (arg s) (idx s)) := by
    refine (hn.bound.pull arg).mono (fun s => ?_)
    unfold v
    rw [digits_len]
    exact lt_of_le_of_lt (Nat.div_le_self ..) (hx _)
  refine (hn.indexed v h0 hs ?_).eq (fun a => by simp [v])
  intro M e hi ht
  let j (s : Steps n) := n (arg s) - (idx s+1)
  have hj : Num M j := (e.num hn).sub (hi.add (Num.const M 1))
  have hh := hb M arg e j hj
  have hc : Bin M (fun s => x (arg s) / 2^(n (arg s)-idx s)) := ht
  refine (Bin.twicePlus hc hh (fun s => Nat.mod_lt _ (by decide))).eq (fun s => ?_)
  have hi' : idx s < n (arg s) := s.property
  dsimp only [v]
  rw [show n (arg s)-idx s = j s + 1 by unfold j; omega,
    pow_succ, ← Nat.div_div_eq_div_mul]
  exact congrArg digits (Nat.div_add_mod (x (arg s)/2^(j s)) 2).symm

end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack
variable {α β : Type} {E : Env α} {M : Env β} {g : β → α} {x y n i : α → ℕ}

def plusCarry (x y j : ℕ) := (x+y)/2^j - (x/2^j + y/2^j)

theorem carry_id (x y j : ℕ) :
    (x+y)/2^j = x/2^j + y/2^j + plusCarry x y j ∧ plusCarry x y j ≤ 1 := by
  induction j with
  | zero => simp [plusCarry]
  | succ j ih =>
    unfold plusCarry
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul]
    omega

theorem carry_succ (x y j : ℕ) : plusCarry x y (j+1) =
    if 2 ≤ (x/2^j)%2 + (y/2^j)%2 + plusCarry x y j then 1 else 0 := by
  have h := carry_id x y j
  rw [plusCarry,pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul]
  split <;> omega

theorem Bin.carry (hx : Bin E x) (hy : Bin E y) (hi : Num E i) :
    Num E (fun a => plusCarry (x a) (y a) (i a)) := by
  let v (a : α) (j : ℕ) := unary (plusCarry (x a) (y a) j)
  refine hi.indexed v ((Num.const _ 0).eq (fun _ => by simp [v,plusCarry])) ?_ ?_
  · exact (Small.const _ 1).mono (fun s => by unfold v; rw [unary_len]; exact (carry_id ..).2)
  · intro M e hj ht
    have hu : Num M (fun s => plusCarry (x (arg s)) (y (arg s)) (idx s)) := ht
    have hs := (((e.bin hx).shr hj).mod2.add ((e.bin hy).shr hj).mod2).add hu
    exact ((Num.const M 2).le hs).toNum.eq (fun s => by simp only [v,carry_succ])

theorem Num.mod2 (h : Num E n) : Num E (fun a => n a%2) := by
  refine h.iterateNum (fun _ i => i%2) (Num.const _ 0)
    ((Small.const _ 1).mono (fun _ => by omega)) ?_
  intro M _ ht
  exact (ht.equal (Num.const M 0)).toNum.eq (fun s => by congr 1; dsimp only; split <;> omega)

theorem Bin.add (hx : Bin E x) (hy : Bin E y) :
    Bin E (fun a => x a+y a) := by
  refine Bin.of_columns ((hx.size.add hy.size).add (Num.const E 1)) (fun a => ?_) ?_
  · have ha := Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_add_right (digits (x a)).length (digits (y a)).length)
    have hb := Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_add_left (digits (y a)).length (digits (x a)).length)
    rw [pow_succ]
    have := digits_lt (x a)
    have := digits_lt (y a)
    omega
  · intro β M g e j hj
    have hu := (e.bin hx).shr hj
    have hv := (e.bin hy).shr hj
    have hc := (e.bin hx).carry (e.bin hy) hj
    exact ((hu.mod2.add hv.mod2).add hc).mod2.eq (fun a => by
      have h := carry_id (x (g a)) (y (g a)) (j a)
      congr 1
      dsimp only
      omega)

end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack
variable {α : Type} {E : Env α} {x y n i : α → ℕ}

theorem Bin.test (h : Bin E x) (hi : Num E i) :
    Test E (fun a => (x a).testBit (i a) = true) :=
  (h.shr hi).low.congr (fun a => by simp [Nat.testBit_eq_decide_div_mod_eq])

theorem Bin.of_bits (hn : Num E n) (hx : ∀ a, x a < 2^n a)
    (hb : ∀ {β : Type} (M : Env β) (g : β → α), Extends E M g →
      ∀ j, Num M j → Test M (fun a => (x (g a)).testBit (j a) = true)) :
    Bin E x := by
  apply Bin.of_columns hn hx
  intro β M g e j hj
  refine (hb M g e j hj).toNum.eq (fun a => ?_)
  congr 1
  simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  split <;> omega

theorem Bin.modPow (hx : Bin E x) (hn : Num E n) :
    Bin E (fun a => x a % 2^n a) := by
  apply Bin.of_bits hn (fun _ => Nat.mod_lt _ (by positivity))
  intro β M g e j hj
  exact ((hj.lt (e.num hn)).and ((e.bin hx).test hj)).congr
    (fun a => by simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq])

theorem Bin.complement (hx : Bin E x) (hn : Num E n) (hu : ∀ a, x a < 2^n a) :
    Bin E (fun a => 2^n a - (x a+1)) := by
  apply Bin.of_bits hn (fun a => by have := hu a; omega)
  intro β M g e j hj
  exact ((hj.lt (e.num hn)).and ((e.bin hx).test hj).not).congr
    (fun a => by simp [Nat.testBit_two_pow_sub_succ (hu (g a))])

theorem Bin.le (hx : Bin E x) (hy : Bin E y) : Test E (fun a => x a ≤ y a) := by
  let n (a : α) := (digits (x a)).length
  have h := ((hx.complement hx.size (fun a => digits_lt (x a))).add (Bin.const E 1)).add hy
  refine ((h.shr hx.size).zero.not).congr (fun a => ?_)
  have hu := digits_lt (x a)
  have hp : 0 < 2^n a := by positivity
  change x a ≤ y a ↔ ¬ (2^n a - (x a + 1) + 1 + y a) / 2^n a = 0
  rw [Nat.div_eq_zero_iff_lt hp]
  unfold n; omega

theorem Bin.lt (hx : Bin E x) (hy : Bin E y) : Test E (fun a => x a < y a) :=
  (hy.le hx).not.congr (fun a => by simp)

theorem Bin.equal (hx : Bin E x) (hy : Bin E y) : Test E (fun a => x a = y a) :=
  ((hx.le hy).and (hy.le hx)).congr fun _ => le_antisymm_iff

theorem Bin.sub (hx : Bin E x) (hy : Bin E y) : Bin E (fun a => x a - y a) := by
  let n (a : α) := (digits (x a)).length + (digits (y a)).length
  have hu (a) : y a < 2^n a :=
    (digits_lt _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  have hv (a) : x a < 2^n a :=
    (digits_lt _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hn : Num E n := hx.size.add hy.size
  have h := (((hy.complement hn hu).add (Bin.const E 1)).add hx).modPow hn
  refine ((hy.le hx).binIf h (Bin.const E 0)).eq (fun a => ?_)
  congr 1
  dsimp only
  split
  · have he : 2^n a - (y a+1) + 1 + x a = (x a-y a) + 2^n a := by have := hu a; omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := hv a; omega)]
  · omega

end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack
variable {α : Type} {E : Env α} {x y n : α → ℕ}

theorem Num.iterateBin (h : Num E n) (v : α → ℕ → ℕ)
    (h0 : Bin E (fun a => v a 0))
    {b : α → ℕ} (hb : Small E.N b) (hs : ∀ a i, i < n a → v a i < 2^b a)
    (step : ∀ M : Env (Steps n), Extends E M arg → Num M idx →
      Bin M (fun s => v (arg s) (idx s)) →
      Bin M (fun s => v (arg s) (idx s+1))) :
    Bin E (fun a => v a (n a)) :=
  h.indexed (fun a i => digits (v a i)) h0
    ((hb.pull arg).mono fun s => (digits_len ..).mpr (hs _ _ s.property)) step

theorem Bin.congr (h : Bin E x) (he : ∀ a, y a = x a) : Bin E y := by rw [funext he]; exact h

theorem Bin.mul (hx : Bin E x) (hy : Bin E y) : Bin E (fun a => x a * y a) := by
  let n (a : α) := (digits (x a)).length
  let v (a : α) (i : ℕ) := x a / 2^(n a-i) * y a
  have h0 : Bin E (fun a => v a 0) :=
    (Bin.const E 0).congr fun a => by simp [v,n,Nat.div_eq_of_lt (digits_lt _)]
  have hu (a : α) (i : ℕ) (_ : i < n a) :
      v a i < 2^((digits (x a)).length+(digits (y a)).length) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt ((Nat.div_le_self ..).trans_lt (digits_lt _)) (digits_lt _)
  refine (hx.size.iterateBin v h0 (hx.size.bound.add hy.size.bound) hu ?_).congr
    (fun a => by simp [v,n])
  intro M e hi ht
  let j (s : Steps n) := n (arg s) - (idx s+1)
  have hj : Num M j := (e.num hx.size).sub (hi.add (Num.const M 1))
  have hh := ((e.bin hx).shr hj).low.binIf (e.bin hy) (Bin.const M 0)
  refine ((ht.add ht).add hh).congr (fun s => ?_)
  have hs : idx s < n (arg s) := s.property
  change v (arg s) (idx s+1) = v (arg s) (idx s) + v (arg s) (idx s) +
    (if (x (arg s) / 2^j s)%2 = 1 then y (arg s) else 0)
  unfold v
  rw [show n (arg s)-idx s = j s + 1 by unfold j; omega, pow_succ,
    ← Nat.div_div_eq_div_mul, show n (arg s)-(idx s+1) = j s from rfl]
  generalize x (arg s) / 2 ^ j s = k
  split
  · nth_rw 1 [show k = k/2+k/2+1 by omega]
    ring
  · nth_rw 1 [show k = k/2+k/2 by omega]
    ring

end OMA.S_mo_188253.Stack
namespace OMA.S_mo_188253.Stack
variable {α : Type} {E : Env α} {x y : α → ℕ}

theorem double_div (x y : ℕ) : x / y = 2 * (x/2/y) +
    (if (2 * (x/2/y)+1) * y ≤ x ∧ y ≠ 0 then 1 else 0) := by
  by_cases h : y = 0
  · simp [h]
  have he : x/2/y = x/y/2 := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  simp only [he, ← Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h)]
  split <;> omega

theorem Bin.div (hx : Bin E x) (hy : Bin E y) : Bin E (fun a => x a / y a) := by
  let n (a : α) := (digits (x a)).length
  let v (a : α) (i : ℕ) := x a / 2^(n a-i) / y a
  have h0 : Bin E (fun a => v a 0) :=
    (Bin.const E 0).congr fun a => by simp [v,n,Nat.div_eq_of_lt (digits_lt _)]
  have hu (a : α) (i : ℕ) (_ : i < n a) : v a i < 2^n a :=
    (Nat.div_le_self ..).trans_lt ((Nat.div_le_self ..).trans_lt (digits_lt _))
  refine (hx.size.iterateBin v h0 hx.size.bound hu ?_).congr (fun a => by simp [v,n])
  intro M e hi ht
  let j (s : Steps n) := n (arg s) - (idx s+1)
  have hj : Num M j := (e.num hx.size).sub (hi.add (Num.const M 1))
  have hh := (e.bin hx).shr hj
  have hp := ((((ht.add ht).add (Bin.const M 1)).mul (e.bin hy)).le hh).and (e.bin hy).zero.not
  refine (ht.twicePlus hp.toNum (fun _ => by split <;> decide)).congr (fun s => ?_)
  have hs : idx s < n (arg s) := s.property
  dsimp only [v]
  simp only [show n (arg s)-idx s = j s + 1 by unfold j; omega, pow_succ _ (j s),
    ← Nat.div_div_eq_div_mul, ← two_mul]
  exact double_div (x (arg s)/2^j s) (y (arg s))

theorem Bin.mod (hx : Bin E x) (hy : Bin E y) : Bin E (fun a => x a % y a) :=
  (hx.sub (hy.mul (hx.div hy))).congr fun a => by
    have := Nat.mod_add_div (x a) (y a); omega

end OMA.S_mo_188253.Stack
namespace OMA.S_mo_188253.Stack

def euclid (q : ℕ × ℕ) : ℕ × ℕ :=
  if q.1 = 0 then q else if q.2 % q.1 = 0 then (0,q.1)
  else (q.1 % (q.2 % q.1), q.2 % q.1)

theorem euclid_gcd (q : ℕ × ℕ) :
    (euclid q).1.gcd (euclid q).2 = q.1.gcd q.2 := by
  unfold euclid
  split
  · rfl
  rw [Nat.gcd_rec q.1 q.2]
  split
  · rename_i h; rw [h]
  · exact (Nat.gcd_rec _ _).symm

theorem euclid_half (q : ℕ × ℕ) : 2*(euclid q).1 ≤ q.1 ∧ (euclid q).2 ≤ max q.1 q.2 := by
  unfold euclid
  split
  · rename_i h; simp [h]
  rename_i ha
  have h := Nat.mod_lt q.2 (Nat.pos_of_ne_zero ha)
  split
  · simp
  rename_i hb
  have h' := Nat.mod_lt q.1 (Nat.pos_of_ne_zero hb)
  have he := Nat.mod_add_div q.1 (q.2%q.1)
  have hl := Nat.mul_le_mul_left (q.2%q.1)
    (show 1 ≤ q.1/(q.2%q.1) by rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hb)]; omega)
  dsimp only; omega

theorem euclid_size (q : ℕ × ℕ) (j : ℕ) :
    (euclid^[j] q).1 ≤ q.1/2^j ∧ (euclid^[j] q).2 ≤ max q.1 q.2 ∧
      (euclid^[j] q).1.gcd (euclid^[j] q).2 = q.1.gcd q.2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',euclid_gcd,pow_succ,← Nat.div_div_eq_div_mul]
    obtain ⟨h1,h2,h3⟩ := ih
    obtain ⟨ha,hb⟩ := euclid_half (euclid^[j] q)
    have : (euclid^[j] q).1 ≤ q.1 := h1.trans (Nat.div_le_self ..)
    exact ⟨by omega, by omega, h3⟩

variable {α : Type} {E : Env α} {x y : α → ℕ}

theorem Bin.gcd (hx : Bin E x) (hy : Bin E y) : Bin E (fun a => (x a).gcd (y a)) := by
  let n (a : α) := (digits (x a)).length
  let v (a : α) (i : ℕ) := euclid^[i] (x a,y a)
  let u (a : α) (i : ℕ) := pair (digits (v a i).1) (digits (v a i).2)
  have hs : Short (E.step n).N (fun s => u (arg s) (idx s)) := by
    have hp (s : Steps n) := euclid_size (x (arg s),y (arg s)) (idx s)
    refine pair_short ((hx.small.pull arg).mono ?_) ?_
    · intro s
      simp only [digits,List.length_map]
      exact Nat.le_length_digits_le _ _ _ ((hp s).1.trans (Nat.div_le_self ..))
    refine ((hx.small.add hy.small).pull arg).mono (fun s => ?_)
    simp only [digits,List.length_map]
    refine le_trans (Nat.le_length_digits_le _ _ _ (hp s).2.1) ?_
    dsimp only
    rcases le_total (x (arg s)) (y (arg s)) with h|h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have hg : Get E (fun a => u a (n a)) := by
    refine hx.size.indexed u (hx.pairing hy) hs ?_
    intro M e hi ht
    let X (s : Steps n) := (v (arg s) (idx s)).1
    let Y (s : Steps n) := (v (arg s) (idx s)).2
    obtain ⟨hu,hv⟩ := Get.unpair (u := fun s => digits (X s)) (v := fun s => digits (Y s)) ht
    have hr := Bin.mod hv hu
    have hz := Bin.const M 0
    have hf := (Bin.zero hu).binIf hu (hr.zero.binIf hz (Bin.mod hu hr))
    have hb := (Bin.zero hu).binIf hv (hr.zero.binIf hu hr)
    exact (hf.pairing hb).eq (fun s => by
      simp only [u, v, Function.iterate_succ_apply', euclid, X,Y]
      split_ifs <;> rfl)
  obtain ⟨_,hb⟩ := Get.unpair (u := fun a => digits (v a (n a)).1)
    (v := fun a => digits (v a (n a)).2) hg
  refine Bin.congr hb (fun a => ?_)
  obtain ⟨hu,_,hv⟩ := euclid_size (x a,y a) (n a)
  have h0 : (v a (n a)).1 = 0 :=
    Nat.eq_zero_of_le_zero (hu.trans (Nat.div_eq_of_lt (digits_lt (x a))).le)
  change (v a (n a)).1.gcd (v a (n a)).2 = (x a).gcd (y a) at hv
  simp only [h0, Nat.gcd_zero_left] at hv
  exact hv.symm

end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack

abbrev Zed {α : Type} (E : Env α) (z : α → ℤ) := Get E (fun a => binary (z a))

variable {α β : Type} {E : Env α} {M : Env β} {g : β → α}
  {x y n : α → ℕ} {u v : α → ℤ} {p : α → Prop}

theorem Extends.zed (e : Extends E M g) (h : Zed E u) :
    Zed M (fun b => u (g b)) := e h

theorem Test.zIf [∀ a, Decidable (p a)] (h : Test E p) (hu : Zed E u) (hv : Zed E v) :
    Zed E (fun a => if p a then u a else v a) :=
  (h.ite hu hv).eq (fun a => by dsimp only; split <;> rfl)

theorem Num.bin (hn : Num E n) : Bin E n := by
  refine hn.iterateBin (fun _ i => i) (Bin.const _ 0) hn.bound
    (fun a i h => h.trans (n a).lt_two_pow_self) ?_
  intro M e hi ht
  exact ht.add (Bin.const M 1)

theorem Bin.zed (h : Bin E x) : Zed E (fun a => (x a : ℤ)) :=
  (h.cons false).eq (fun a => by simp [binary,digits])

namespace Zed

theorem const (E : Env α) (u : ℤ) : Zed E (fun _ => u) := Get.const E _

theorem congr (h : Zed E u) (hv : ∀ a, v a = u a) : Zed E v := by rw [funext hv]; exact h

theorem negative (h : Zed E u) : Test E (fun a => u a < 0) := by
  refine ⟨_,1,h,fun a => ?_⟩
  by_cases hu : u a < 0 <;> simp [binary,firstBit,bit,hu]

theorem abs (h : Zed E u) : Bin E (fun a => (u a).natAbs) := h.tail

theorem pos (h : Zed E u) : Bin E (fun a => (u a).toNat) :=
  (h.negative.binIf (Bin.const _ 0) h.abs).congr (fun a => by split <;> omega)

theorem minus (h : Zed E u) : Bin E (fun a => (-u a).toNat) :=
  (h.negative.binIf h.abs (Bin.const _ 0)).congr (fun a => by split <;> omega)

theorem of_sub (hx : Bin E x) (hy : Bin E y) :
    Zed E (fun a => (x a:ℤ)-y a) := by
  have hh := (hx.lt hy).truth.append ((hx.sub hy).add (hy.sub hx))
  refine hh.eq (fun a => ?_)
  have hs : ((x a : ℤ) - y a < 0) ↔ x a < y a := by omega
  have hd : ((x a : ℤ) - y a).natAbs = (x a-y a)+(y a-x a) := by omega
  simp [binary, hs, hd, digits]

theorem neg (h : Zed E u) : Zed E (fun a => -u a) :=
  (of_sub h.minus h.pos).congr (fun a => by omega)

theorem add (h : Zed E u) (g : Zed E v) : Zed E (fun a => u a+v a) :=
  (of_sub (h.pos.add g.pos) (h.minus.add g.minus)).congr (fun a => by omega)

theorem sub (h : Zed E u) (g : Zed E v) : Zed E (fun a => u a-v a) :=
  (h.add g.neg).congr (fun _ => sub_eq_add_neg ..)

theorem mul (h : Zed E u) (g : Zed E v) : Zed E (fun a => u a*v a) := by
  refine (of_sub ((h.pos.mul g.pos).add (h.minus.mul g.minus))
    ((h.pos.mul g.minus).add (h.minus.mul g.pos))).congr (fun a => ?_)
  push_cast
  calc
    _ = ((u a).toNat - ((-u a).toNat:ℤ))*((v a).toNat - ((-v a).toNat:ℤ)) :=
      congrArg₂ (· * ·) (by omega) (by omega)
    _ = _ := by ring

theorem lt (h : Zed E u) (g : Zed E v) : Test E (fun a => u a < v a) :=
  (h.sub g).negative.congr fun _ => sub_neg.symm

theorem le (h : Zed E u) (g : Zed E v) : Test E (fun a => u a ≤ v a) :=
  (g.lt h).not.congr fun _ => not_lt.symm

theorem equal (h : Zed E u) (g : Zed E v) : Test E (fun a => u a = v a) :=
  ((h.le g).and (g.le h)).congr fun _ => le_antisymm_iff

theorem div_nat (h : Zed E u) (hn : Bin E n) : Zed E (fun a => u a / n a) := by
  have hn' := (((h.abs.sub (Bin.const E 1)).div hn).add (Bin.const E 1)).zed.neg
  refine (hn.zero.zIf (const E 0) (h.negative.zIf hn' (h.abs.div hn).zed)).congr (fun a => ?_)
  cases n a with
  | zero => simp
  | succ d =>
    cases u a with
    | ofNat m => rfl
    | negSucc m =>
      simp only [Int.natAbs_negSucc, Nat.succ_sub_one, Int.negSucc_lt_zero,
        Nat.succ_ne_zero, if_false, if_true, Int.negSucc_ediv_ofNat_succ, Nat.succ_eq_add_one]
      omega

end Zed
end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack

noncomputable section

def rational (x : ℝ) : ℚ := Function.invFun (fun q : ℚ => (q : ℝ)) x

theorem rational_cast (q : ℚ) : rational (q:ℝ) = q :=
  Function.leftInverse_invFun (Rat.cast_injective (α := ℝ)) q

def valid (x : ℝ) : Prop := (rational x : ℝ) = x

def ratCode (x : ℝ) := pair (binary (rational x).num) (digits (rational x).den)

structure RealGet {α : Type} (E : Env α) (x : α → ℝ) : Prop where
  ok : ∀ a, valid (x a)
  value : Get E (fun a => ratCode (x a))

variable {α β : Type} {E : Env α} {M : Env β} {g : β → α}
  {x y : α → ℝ} {u v : α → ℤ} {p : α → Prop}

theorem Extends.real (h : Extends E M g) (hx : RealGet E x) :
    RealGet M (fun s => x (g s)) := ⟨fun _ => hx.ok _,h hx.value⟩

theorem Zed.sign (h : Zed E u) : Zed E (fun a => (u a).sign) := by
  refine (h.negative.zIf (Zed.const _ (-1))
    ((h.equal (Zed.const _ 0)).zIf (Zed.const _ 0) (Zed.const _ 1))).congr (fun a => ?_)
  split
  · exact Int.sign_eq_neg_one_of_neg (by assumption)
  split
  · rename_i h0; rw [h0]; rfl
  · exact Int.sign_eq_one_of_pos (by omega)

theorem Zed.ratio (hu : Zed E u) (hv : Zed E v) :
    RealGet E (fun a => (u a:ℝ) / (v a:ℝ)) := by
  have hq (a) : rational ((u a:ℝ) / (v a:ℝ)) = (Rat.divInt (u a) (v a)) := by
    rw [← Rat.cast_divInt,rational_cast]
  constructor
  · intro a; unfold valid; rw [hq,Rat.cast_divInt]
  · have hg := hv.abs.gcd hu.abs
    have hn : Zed E (fun a => (Rat.divInt (u a) (v a)).num) :=
      ((hv.sign.mul hu).div_nat hg).congr (fun a => Rat.num_divInt _ _)
    have hd : Bin E (fun a => (Rat.divInt (u a) (v a)).den) :=
      ((hv.equal (Zed.const _ 0)).binIf (Bin.const _ 1) (hv.abs.div hg)).congr
        (fun a => Rat.den_divInt _ _)
    exact (hn.pairing hd).eq (fun a => by simp only [ratCode,hq])

theorem Zed.real (hu : Zed E u) : RealGet E (fun a => (u a:ℝ)) := by
  simpa only [Int.cast_one, div_one] using hu.ratio (Zed.const E 1)

theorem Bin.real {x : α → ℕ} (hx : Bin E x) : RealGet E (fun a => (x a:ℝ)) := by
  simpa only [Int.cast_natCast] using hx.zed.real

namespace RealGet

theorem num (h : RealGet E x) : Zed E (fun a => (rational (x a)).num) :=
  (Get.unpair (u := fun a => binary (rational (x a)).num)
    (v := fun a => digits (rational (x a)).den) h.value).1

theorem den (h : RealGet E x) : Bin E (fun a => (rational (x a)).den) :=
  (Get.unpair (u := fun a => binary (rational (x a)).num)
    (v := fun a => digits (rational (x a)).den) h.value).2

theorem val (h : RealGet E x) (a : α) : x a =
    ((rational (x a)).num:ℝ) / (rational (x a)).den := by
  exact (h.ok a).symm.trans (Rat.cast_def _)

theorem congr (h : RealGet E x) (he : ∀ a, y a = x a) : RealGet E y :=
  (funext he).symm ▸ h

theorem neg (h : RealGet E x) : RealGet E (fun a => -x a) := by
  refine (h.num.neg.ratio h.den.zed).congr (fun a => ?_)
  push_cast
  rw [neg_div,← h.val]

theorem mul (h : RealGet E x) (g : RealGet E y) : RealGet E (fun a => x a * y a) := by
  refine ((h.num.mul g.num).ratio (h.den.mul g.den).zed).congr (fun a => ?_)
  push_cast
  rw [← div_mul_div_comm, ← h.val, ← g.val]

theorem div (h : RealGet E x) (g : RealGet E y) : RealGet E (fun a => x a / y a) := by
  refine ((h.num.mul g.den.zed).ratio (h.den.zed.mul g.num)).congr (fun a => ?_)
  push_cast
  rw [← div_div_div_eq, ← h.val, ← g.val]

theorem add (h : RealGet E x) (g : RealGet E y) : RealGet E (fun a => x a + y a) := by
  refine (((h.num.mul g.den.zed).add (g.num.mul h.den.zed)).ratio
    (h.den.mul g.den).zed).congr (fun a => ?_)
  push_cast
  have hx : ((rational (x a)).den:ℝ) ≠ 0 := by exact_mod_cast (rational (x a)).den_nz
  have hy : ((rational (y a)).den:ℝ) ≠ 0 := by exact_mod_cast (rational (y a)).den_nz
  exact (congrArg₂ (· + ·) (h.val a) (g.val a)).trans (by field_simp)

theorem sub (h : RealGet E x) (g : RealGet E y) : RealGet E (fun a => x a - y a) :=
  (h.add g.neg).congr (fun _ => sub_eq_add_neg ..)

theorem lt (h : RealGet E x) (g : RealGet E y) : Test E (fun a => x a < y a) := by
  refine ((h.sub g).num.negative).congr (fun a => ?_)
  have hd : (0:ℝ) < (rational (x a-y a)).den := by exact_mod_cast (rational _).den_pos
  have hp := (h.sub g).val a
  change x a < y a ↔ (rational (x a-y a)).num < 0
  change x a - y a = _ at hp
  rw [← sub_neg]
  conv_lhs => rw [hp, div_lt_iff₀ hd, zero_mul]
  exact Int.cast_lt_zero

theorem floor (h : RealGet E x) : Zed E (fun a => ⌊x a⌋) := by
  refine (h.num.div_nat h.den).congr (fun a => ?_)
  conv_lhs => rw [h.val a, Int.floor_div_natCast, Int.floor_intCast]

theorem roundZ (h : RealGet E x) : Zed E (fun a => round (x a)) := by
  have h2 : RealGet E (fun _ => 2) := by simpa using (Zed.const E 2).real
  refine (((h2.mul h).floor.add (Zed.const E 1)).div_nat (Bin.const E 2)).congr (fun a => ?_)
  rw [round_eq_div]; norm_num

end RealGet
end
end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack

def tab (u : ℕ → Bits) : ℕ → Bits
  | 0 => []
  | i+1 => pair (u i) (tab u i)

theorem tab_zero (u : ℕ → Bits) (n : ℕ) : tab u n = [] ↔ n = 0 := by
  cases n <;> simp [tab,pair]

theorem tab_len (u : ℕ → Bits) (n : ℕ) : n ≤ (tab u n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ i ih => rw [tab,pair,List.length_append,List.length_cons]; omega

theorem tab_mono (u : ℕ → Bits) : Monotone (fun n => (tab u n).length) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [tab,pair,List.length_append,List.length_cons]; omega

theorem tab_max {u : ℕ → Bits} {n b : ℕ} (h : ∀ i < n, (u i).length ≤ b) :
    (tab u n).length ≤ n * (2*b+1) := by
  induction n with
  | zero => simp [tab]
  | succ i ih =>
    specialize ih fun j hj => h j (by omega)
    have := h i (by omega)
    rw [tab,pair,List.length_append,List.length_cons,quote_length,Nat.succ_mul i]
    omega

theorem tab_congr {u v : ℕ → Bits} {n : ℕ} (h : ∀ i < n, u i = v i) : tab u n = tab v n := by
  induction n with
  | zero => rfl
  | succ i ih => rw [tab,tab,h i (by omega),ih (fun j hj => h j (by omega))]

variable {α β : Type} {E : Env α} {u : α → ℕ → Bits}
    {i n m : α → ℕ} {p : α → Prop}

theorem Num.congr (h : Num E n) (he : ∀ a, m a = n a) : Num E m := by rw [funext he]; exact h

theorem Test.numIf [∀ a, Decidable (p a)] (h : Test E p) (hx : Num E n) (hy : Num E m) :
    Num E (fun a => if p a then n a else m a) :=
  (h.ite hx hy).eq (fun a => by dsimp only; split <;> rfl)

theorem Num.tabulate (hn : Num E n) (u : α → ℕ → Bits)
    (h : ∀ M : Env (Steps n), Extends E M arg → Num M idx →
      Get M (fun s => u (arg s) (idx s))) :
    Get E (fun a => tab (u a) (n a)) := by
  have hi : Short (E.step n).N (fun s => unary (idx s)) :=
    hn.idx_small.mono fun _ => (unary_len _).le
  let M := (E.step n).extend hi
  have e : Extends E M arg := fun {_} hw => (hw.pull arg).lift hi
  obtain ⟨k,hk⟩ := (h M e ((E.step n).bound hi)).small
  have hb : Small (E.step n).N (fun s => (E.N (arg s)+2)^k) := ⟨k,fun _ => le_rfl⟩
  refine hn.indexed (fun a => tab (u a)) (Get.const _ []) ?_ ?_
  · refine (hn.idx_small.mul (((Small.const _ 2).mul hb).add (Small.const _ 1))).mono ?_
    intro s
    refine tab_max (fun j hj => ?_)
    exact hk ⟨(arg s,j),lt_trans hj s.property⟩
  · intro P ep hj ht
    exact (h P ep hj).pairing ht

theorem Get.fetch (ht : Get E (fun a => tab (u a) (n a))) (hi : Num E i)
    (hl : ∀ a, i a < n a) (hn : Num E n) : Get E (fun a => u a (i a)) := by
  let m (a : α) := n a - (i a+1)
  have hm : Num E m := hn.sub (hi.add (Num.const _ 1))
  have hg : Get E (fun a => tab (u a) (i a+1)) := by
    refine (hm.indexed (fun a j => tab (u a) (n a-j)) ht
      ((ht.small.pull arg).mono fun s => tab_mono _ (Nat.sub_le ..)) ?_).eq ?_
    · intro M e hj hx
      have ht' : Get M (fun s => pair (u (arg s) (n (arg s)-(idx s+1)))
          (tab (u (arg s)) (n (arg s)-(idx s+1)))) := by
        refine hx.eq (fun s => ?_)
        have h : idx s < n (arg s) - (i (arg s)+1) := s.property
        rw [show n (arg s) - idx s = n (arg s)-(idx s+1)+1 by omega,tab]
      exact ht'.unpair.2
    · intro a
      have := hl a
      dsimp only [m]
      rw [show n a - (n a-(i a+1)) = i a+1 by omega]
  exact (Get.unpair (u := fun a => u a (i a)) (v := fun a => tab (u a) (i a)) hg).1

theorem Get.tabCount (ht : Get E (fun a => tab (u a) (n a))) : Num E n := by
  let m (a : α) := (tab (u a) (n a)).length
  let v (a : α) (j : ℕ) := pair (unary (min j (n a))) (tab (u a) (n a-j))
  have hs : Short (E.step m).N (fun s => v (arg s) (idx s)) := by
    refine pair_short (ht.len.idx_small.mono ?_) ((ht.small.pull arg).mono ?_)
    · intro s; rw [unary_len]; exact min_le_left ..
    · intro s; exact tab_mono _ (Nat.sub_le ..)
  have hg : Get E (fun a => v a (m a)) := by
    refine ht.len.indexed v (((Num.const _ 0).pairing ht).eq (fun a => by simp [v])) hs ?_
    intro M e hi hx
    obtain ⟨hc,hr⟩ := Get.unpair (u := fun s => unary (min (idx s) (n (arg s))))
      (v := fun s => tab (u (arg s)) (n (arg s)-idx s)) hx
    apply hr.nil.split
    · refine (hx.pull _).eq (fun s => ?_)
      have h := (tab_zero _ _).mp s.property
      simp only [v,show n (arg s.val) - (idx s.val+1) = n (arg s.val)-idx s.val by omega,
        show min (idx s.val+1) (n (arg s.val)) = min (idx s.val) (n (arg s.val)) by omega]
    · let S := {s : Steps m // ¬ tab (u (arg s)) (n (arg s)-idx s) = []}
      let t (s : S) := n (arg s.val)-(idx s.val+1)
      have hl (s : S) : idx s.val < n (arg s.val) := by
        have := mt (tab_zero _ _).mpr s.property
        omega
      have hw : Get (M.reindex (fun s : S => s.val))
          (fun s => pair (u (arg s.val) (t s)) (tab (u (arg s.val)) (t s))) := by
        refine (hr.pull _).eq (fun s => ?_)
        have := hl s
        rw [show n (arg s.val)-idx s.val = t s+1 by unfold t; omega,tab]
      refine (((hi.pull (fun s : S => s.val)).add (Num.const _ 1)).pairing hw.unpair.2).eq ?_
      intro s
      simp only [v,min_eq_left (Nat.succ_le_of_lt (hl s)),t]
  refine (Get.unpair (u := fun a => unary (min (m a) (n a)))
    (v := fun a => tab (u a) (n a-m a)) hg).1.eq ?_
  intro a
  dsimp only [m]
  rw [min_eq_right (tab_len ..)]

end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack
open Polynomial
variable {α β : Type} {E : Env α} {n m i : α → ℕ}

theorem Num.up (h : Num E n) : Num E (fun a => n a + 1) := h.add (Num.const _ 1)

theorem Num.div (h : Num E n) (g : Num E m) : Num E (fun a => n a / m a) := by
  let v (a : α) (j : ℕ) := min j (n a/m a)
  refine (h.indexed (fun a j => unary (v a j)) ((Num.const _ 0).eq (fun a => by simp [v]))
    (h.idx_small.mono (fun s => by rw [unary_len]; exact min_le_left ..)) ?_).eq ?_
  · intro M e hj hx
    refine ((hj.bin.lt (e.bin (h.bin.div g.bin))).numIf hj.up hx).eq (fun s => ?_)
    dsimp only [v]; split <;> congr 1 <;> omega
  · intro a; simp only [v,min_eq_right (Nat.div_le_self ..)]

theorem Num.factorial (h : Num E n) : Bin E (fun a => (n a).factorial) := by
  refine h.iterateBin (fun _ => Nat.factorial) (Bin.const _ 1)
    ((h.bound.mul h.bound).add (Small.const _ 1)) ?_ ?_
  · intro a j hj
    refine j.factorial_le_pow.trans_lt ?_
    refine (Nat.pow_le_pow_left j.lt_two_pow_self.le j).trans_lt ?_
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le (Nat.mul_le_mul hj.le hj.le))
  · intro M e hj hx
    exact (hj.up.bin.mul hx).congr fun _ => Nat.factorial_succ _

theorem Num.choose (h : Num E n) (g : Num E i) : Bin E (fun a => (n a).choose (i a)) := by
  refine ((g.le h).binIf (h.factorial.div (g.factorial.mul (h.sub g).factorial))
    (Bin.const _ 0)).congr (fun a => ?_)
  split
  · exact Nat.choose_eq_factorial_div_factorial (by assumption)
  · exact Nat.choose_eq_zero_of_lt (by omega)

theorem Num.twoPow (h : Num E n) : Bin E (fun a => 2^n a) := by
  refine h.iterateBin (fun _ j => 2^j) (Bin.const _ 1) h.bound
    (fun _ _ hj => Nat.pow_lt_pow_right (by decide) hj) ?_
  intro M e hi ht
  exact (ht.mul (Bin.const _ 2)).congr fun _ => pow_succ ..

theorem Num.rank (h : Num E n) (P : α → ℕ → Prop) [∀ a j, Decidable (P a j)]
    (g : ∀ M : Env (Steps n), Extends E M arg → Num M idx →
      Test M (fun s => P (arg s) (idx s))) :
    Num E (fun a => ((Finset.range (n a)).filter (P a)).card) := by
  let v (a : α) (j : ℕ) := ((Finset.range j).filter (P a)).card
  refine h.indexed (fun a i => unary (v a i)) ((Num.const _ 0).eq (fun a => by simp [v]))
    (h.idx_small.mono ?_) ?_
  · intro s
    rw [unary_len]
    exact (Finset.card_filter_le ..).trans (Finset.card_range _).le
  · intro M e hi ht
    have hv : Num M (fun s => v (arg s) (idx s)) := ht
    refine ((g M e hi).numIf hv.up hv).eq ?_
    intro s
    simp only [v,Finset.range_add_one,Finset.filter_insert]
    split <;> simp

theorem Num.spec (h : Num E n) (P : α → ℕ → Prop)
    (hi : ∀ a, i a < n a) (hu : ∀ a j, j < n a → (P a j ↔ j = i a))
    (g : ∀ M : Env (Steps n), Extends E M arg → Num M idx →
      Test M (fun s => P (arg s) (idx s))) : Num E i := by
  classical
  let v (a : α) (j : ℕ) := if i a < j then i a else 0
  refine (h.indexed (fun a j => unary (v a j)) ((Num.const _ 0).eq (by simp [v]))
    (h.idx_small.mono ?_) ?_).eq ?_
  · intro s; rw [unary_len]; unfold v; split <;> omega
  · intro M e hj ht
    refine ((g M e hj).numIf hj ht).eq (fun s => ?_)
    dsimp only [v]
    simp only [hu (arg s) (idx s) s.property]
    split_ifs <;> first | rfl | (congr 1; omega)
  · intro a; simp [v,hi a]

def initialEnv : Env Domain := ⟨inputSize,data,data_short⟩

theorem tab_input (f : ℤ[X]) (n : ℕ) :
    tab (fun i => binary (f.coeff i)) n =
      gather [] ((List.range n).map (binary ∘ f.coeff)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tab,ih,List.range_succ,List.map_append]
    simp [gather]

theorem source_tab : Get initialEnv (fun a =>
    tab (fun i => binary (a.val.coeff i)) (a.val.natDegree+1)) :=
  initialEnv.source.eq (fun _ => tab_input ..)

theorem source_degree : Num initialEnv (fun a => a.val.natDegree) :=
  source_tab.tabCount.sub_one

theorem gather_exact (u : Store) (b : Bits) :
    (gather b u).length + u.length = b.length + 2*(pack u).length := by
  induction u generalizing b with
  | nil => simp [gather,pack]
  | cons c t ih =>
    specialize ih (pair c b)
    change (gather (pair c b) t).length + (c::t).length = _
    rw [pack_cons,List.length_cons]
    rw [show (pair c b).length = 2*c.length+(b.length+1) by simp [pair,quote_length]] at ih
    omega

theorem source_length : Num initialEnv inputSize := by
  refine ((initialEnv.source.len.add source_tab.tabCount).div (Num.const _ 2)).congr ?_
  intro a
  have h := gather_exact (input a.val) []
  rw [pack_input, List.length_nil,zero_add] at h
  change inputSize a = ((data a).length + (a.val.natDegree+1))/2
  rw [show a.val.natDegree+1 = (input a.val).length by simp [input],data,h,
    Nat.mul_div_cancel_left _ (by decide)]
  rfl

end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack
open Reduction.Frame
noncomputable section
variable {α β : Type} {E : Env α} {M : Env β} {n m : α → ℕ} {u : α → ℤ}
    {x y : α → ℝ} {p : α → Prop}

theorem binary_bound {z : ℤ} {i : ℕ} (h : |z| ≤ 2^i) :
    (binary z).length ≤ i+2 := by
  change (digits z.natAbs).length+1 ≤ i+2
  have h' : z.natAbs ≤ 2^i := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]; push_cast; exact h
  exact Nat.succ_le_succ ((digits_len ..).mpr
    (h'.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))

theorem ratio_ok {x : ℝ} {b : ℕ} (h : Ratio b x) : valid x := by
  obtain ⟨p,q,_,_,_,rfl⟩ := h
  unfold valid; rw [← Rat.cast_divInt,rational_cast]

theorem rat_bound {x : ℝ} {b : ℕ} (h : Ratio b x) : (ratCode x).length ≤ 3*b+6 := by
  obtain ⟨p,q,hq,hp,hb,rfl⟩ := h
  unfold ratCode
  rw [← Rat.cast_divInt,rational_cast]
  obtain ⟨c,hc,hd⟩ := Rat.num_den_mk hq.ne' (show Rat.divInt p q = Rat.divInt p q from rfl)
  have hc' : 0 < c := by
    by_contra! h
    exact (not_le.mpr hq) (hd.le.trans (mul_nonpos_of_nonpos_of_nonneg h (by positivity)))
  have hp' : |(Rat.divInt p q).num| ≤ 2^b :=
    (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ |c| by rw [abs_of_pos hc']; omega)).trans
      (by rw [← abs_mul,← hc]; exact hp)
  have hd' : (Rat.divInt p q).den ≤ 2^b := by
    exact_mod_cast (le_mul_of_one_le_left (by positivity : (0:ℤ) ≤ (Rat.divInt p q).den)
      (show 1 ≤ c by omega)).trans (hd.ge.trans hb)
  have h1 := binary_bound hp'
  have h2 := (digits_len (Rat.divInt p q).den (b+1)).mpr
    (hd'.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
  rw [pair,List.length_append,quote_length,List.length_cons]
  omega

theorem ratio_code {x : ℝ} (h : valid x) : Ratio (ratCode x).length x := by
  let q := rational x
  have ha : (ratCode x).length = 2*((digits q.num.natAbs).length+1)+((digits q.den).length+1) := by
    rw [ratCode,pair,List.length_append,quote_length,List.length_cons]; rfl
  refine ⟨q.num,q.den,by exact_mod_cast q.den_pos,?_,?_,h.symm.trans (Rat.cast_def q)⟩
  · have : q.num.natAbs < 2^(ratCode x).length :=
      (digits_len ..).mp (by omega)
    rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs] at this
    push_cast at this
    exact this.le
  · have : q.den < 2^(ratCode x).length := (digits_len ..).mp (by omega)
    exact_mod_cast this.le

theorem ratio_add {x y : ℝ} {b c : ℕ} (h : Ratio b x) (g : Ratio c y) :
    Ratio (b+(c+1)) (x+y) := by
  obtain ⟨p,q,hq,hp,hb,rfl⟩ := h
  obtain ⟨s,t,ht,hs,hc,rfl⟩ := g
  refine ⟨p*t+s*q,q*t,by positivity,?_,?_,?_⟩
  · rw [← Nat.add_assoc, pow_succ',two_mul,pow_add]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_pos ht]; exact mul_le_mul hp hc ht.le (by positivity)
    · rw [abs_mul,abs_of_pos hq,mul_comm]
      exact mul_le_mul hb hs (abs_nonneg _) (by positivity)
  · rw [pow_add]
    exact mul_le_mul hb (hc.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)))
      ht.le (by positivity)
  · push_cast; have hq' : (q:ℝ) ≠ 0 := by positivity
    have ht' : (t:ℝ) ≠ 0 := by positivity
    field_simp

theorem ratio_sum {f : ℕ → ℝ} {n b : ℕ} (h : ∀ i < n, Ratio b (f i)) :
    Ratio (n*(b+1)) (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => exact ⟨0,1,by norm_num,by norm_num,by norm_num,by simp⟩
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.succ_mul n]
    exact ratio_add (ih fun j hj => h _ (by omega)) (h n (by omega))

theorem Test.realIf [∀ a, Decidable (p a)] (h : Test E p) (hx : RealGet E x)
    (hy : RealGet E y) : RealGet E (fun a => if p a then x a else y a) := by
  constructor
  · intro a; split
    · exact hx.ok _
    · exact hy.ok _
  · exact (h.ite hx.value hy.value).eq (fun a => by split <;> rfl)

theorem RealGet.zero (E : Env α) : RealGet E (fun _ => 0) := by
  simpa using (Zed.const E 0).real

theorem RealGet.one (E : Env α) : RealGet E (fun _ => 1) := by
  simpa using (Zed.const E 1).real

theorem RealGet.le (h : RealGet E x) (g : RealGet E y) : Test E (fun a => x a ≤ y a) :=
  (g.lt h).not.congr fun _ => not_lt.symm

theorem RealGet.sq (h : RealGet E x) : RealGet E (fun a => (x a)^2) :=
  (h.mul h).congr fun _ => pow_two _

theorem Num.realSum (hn : Num E n) (u : α → ℕ → ℝ)
    (h : ∀ M : Env (Steps n), Extends E M arg → Num M idx →
      RealGet M (fun s => u (arg s) (idx s))) :
    RealGet E (fun a => ∑ i ∈ Finset.range (n a), u a i) := by
  have hi : Short (E.step n).N (fun s => unary (idx s)) :=
    hn.idx_small.mono fun _ => (unary_len _).le
  let M := (E.step n).extend hi
  have e : Extends E M arg := fun {_} hw => (hw.pull arg).lift hi
  have hx := h M e ((E.step n).bound hi)
  obtain ⟨k,hk⟩ := hx.value.small
  let b (a : α) := (E.N a+2)^k
  have hb : Small E.N b := ⟨k,fun _ => le_rfl⟩
  let v (a : α) (j : ℕ) := ∑ i ∈ Finset.range j, u a i
  have hs (a : α) (j : ℕ) (hj : j ≤ n a) : Ratio (j*(b a+1)) (v a j) := by
    apply ratio_sum
    intro i hi
    let s : Steps n := ⟨(a,i),hi.trans_le hj⟩
    obtain ⟨p,q,hq,hp,hr,he⟩ := ratio_code (hx.ok s)
    have hl : (2:ℤ)^(ratCode (u a i)).length ≤ 2^b a :=
      pow_le_pow_right₀ (by norm_num) (hk s)
    exact ⟨p,q,hq,hp.trans hl,hr.trans hl,he⟩
  refine ⟨fun a => ratio_ok (hs a _ le_rfl),?_⟩
  refine hn.indexed (fun a j => ratCode (v a j)) ((RealGet.zero E).value.eq
    (fun a => by simp [v])) ?_ ?_
  · exact (((Small.const _ 3).mul (hn.idx_small.mul ((hb.pull arg).add
      (Small.const _ 1)))).add (Small.const _ 6)).mono
      (fun s => rat_bound (hs _ _ s.property.le))
  intro L f hj ht
  have hy : RealGet L (fun s => v (arg s) (idx s)) :=
    ⟨fun s => ratio_ok (hs _ _ s.property.le),ht⟩
  exact (hy.add (h L f hj)).value.eq (fun s => by simp only [v,Finset.sum_range_succ])

end
end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack
noncomputable section
open Complex

structure CGet {α : Type} (E : Env α) (z : α → ℂ) : Prop where
  re : RealGet E (fun a => (z a).re)
  im : RealGet E (fun a => (z a).im)

variable {α β : Type} {E : Env α} {M : Env β} {g : β → α}
  {z w : α → ℂ} {x : α → ℝ} {n : α → ℕ} {u : α → ℤ}

theorem Extends.cpx (e : Extends E M g) (h : CGet E z) :
    CGet M (fun b => z (g b)) := ⟨e.real h.re,e.real h.im⟩

theorem RealGet.cpx (h : RealGet E x) : CGet E (fun a => (x a : ℂ)) :=
  ⟨h,RealGet.zero _⟩

theorem Zed.cpx (h : Zed E u) : CGet E (fun a => (u a : ℂ)) := by
  simpa only [Complex.ofReal_intCast] using h.real.cpx

theorem Bin.cpx (h : Bin E n) : CGet E (fun a => (n a : ℂ)) := by
  simpa only [Complex.ofReal_natCast] using h.real.cpx

theorem Num.rtwo (h : Num E n) : RealGet E (fun a => 2^n a) := by
  simpa using h.twoPow.real

theorem Num.ctwo (h : Num E n) : CGet E (fun a => 2^n a) := by
  simpa using h.twoPow.cpx

theorem CGet.mul (h : CGet E z) (k : CGet E w) : CGet E (fun a => z a * w a) :=
  ⟨(h.re.mul k.re).sub (h.im.mul k.im), (h.re.mul k.im).add (h.im.mul k.re)⟩

theorem CGet.congr (h : CGet E z) (he : ∀ a, w a = z a) : CGet E w := by
  rw [funext he]; exact h

theorem CGet.normSq (h : CGet E z) : RealGet E (fun a => Complex.normSq (z a)) :=
  ((h.re.mul h.re).add (h.im.mul h.im)).congr fun _ => Complex.normSq_apply _

theorem Num.complexSum (hn : Num E n) (u : α → ℕ → ℂ)
    (h : ∀ M : Env (Steps n), Extends E M arg → Num M idx →
      CGet M (fun s => u (arg s) (idx s))) :
    CGet E (fun a => ∑ i ∈ Finset.range (n a), u a i) := by
  constructor
  · simp only [Complex.re_sum]
    exact hn.realSum _ (fun M e hi => (h M e hi).re)
  · simp only [Complex.im_sum]
    exact hn.realSum _ (fun M e hi => (h M e hi).im)

abbrev Point := ℤ × ℤ

def pt (b : Point) : ℂ := ⟨b.1,b.2⟩
def ptCode (b : Point) := pair (binary b.1) (binary b.2)
def PointGet (E : Env α) (p : α → Point) := Get E (fun a => ptCode (p a))

variable {p q : α → Point}

theorem Extends.point (e : Extends E M g) (h : PointGet E p) :
    PointGet M (fun b => p (g b)) := e h

theorem PointGet.fst (h : PointGet E p) : Zed E (fun a => (p a).1) :=
  (Get.unpair (u := fun a => binary (p a).1) (v := fun a => binary (p a).2) h).1

theorem PointGet.snd (h : PointGet E p) : Zed E (fun a => (p a).2) :=
  (Get.unpair (u := fun a => binary (p a).1) (v := fun a => binary (p a).2) h).2

theorem PointGet.equal (h : PointGet E p) (k : PointGet E q) :
    Test E (fun a => p a = q a) :=
  ((h.fst.equal k.fst).and (h.snd.equal k.snd)).congr fun _ => Prod.ext_iff

def times (p q : Point) : Point := (p.1*q.1 - p.2*q.2,p.1*q.2+p.2*q.1)

theorem PointGet.times (h : PointGet E p) (k : PointGet E q) :
    PointGet E (fun a => Stack.times (p a) (q a)) :=
  ((h.fst.mul k.fst).sub (h.snd.mul k.snd)).pairing
    ((h.fst.mul k.snd).add (h.snd.mul k.fst))

def amplify (p : Point) : ℕ → Point
  | 0 => (1,0)
  | j+1 => times (amplify p j) p

theorem amplify_correct (p : Point) (j : ℕ) : pt (amplify p j) = pt p ^ j := by
  induction j with
  | zero => apply Complex.ext <;> simp [pt,amplify]
  | succ j ih =>
    rw [pow_succ,← ih,amplify]
    apply Complex.ext <;> simp [pt,times]

def massZ (p : Point) := |p.1|+|p.2|

theorem amplify_bound (p : Point) (j : ℕ) :
    massZ (amplify p j) ≤ massZ p ^ j := by
  induction j with
  | zero => simp [amplify,massZ]
  | succ j ih =>
    rw [amplify,pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by unfold massZ; positivity))
    simp only [massZ,times]
    refine (add_le_add (abs_sub ..) (abs_add_le ..)).trans ?_
    simp only [abs_mul]
    exact le_of_eq (by ring)

theorem pt_bound {p : Point} {b : ℕ} (h : |p.1| ≤ 2^b) (k : |p.2| ≤ 2^b) :
    (ptCode p).length ≤ 3*b+7 := by
  rw [ptCode,pair,List.length_append,quote_length,List.length_cons]
  have := binary_bound h
  have := binary_bound k
  omega

theorem PointGet.pow (h : PointGet E p) (hn : Num E n) :
    CGet E (fun a => pt (p a) ^ n a) := by
  let k (a : α) := (digits (p a).1.natAbs).length + (digits (p a).2.natAbs).length + 1
  have hk : Num E k := (h.fst.abs.size.add h.snd.abs.size).up
  have hb (a : α) : massZ (p a) ≤ 2^k a := by
    have hm := pow_pair (by decide : 2 ≤ (2:ℕ))
      (i := (digits (p a).1.natAbs).length) (j := (digits (p a).2.natAbs).length)
    have hu : (p a).1.natAbs + (p a).2.natAbs ≤ 2^k a :=
      (Nat.add_le_add (digits_lt _).le (digits_lt _).le).trans hm
    rw [← Nat.cast_le (α := ℤ), Nat.cast_add,Int.natCast_natAbs,Int.natCast_natAbs] at hu
    push_cast at hu
    exact hu
  have hg : PointGet E (fun a => amplify (p a) (n a)) := by
    refine hn.indexed (fun a i => ptCode (amplify (p a) i))
      (Get.const _ (ptCode (1,0))) ?_ ?_
    · refine (((Small.const _ 3).mul ((hk.bound.pull arg).mul hn.idx_small)).add
        (Small.const _ 7)).mono ?_
      intro s
      have hl := (amplify_bound (p (arg s)) (idx s)).trans
        (pow_le_pow_left₀ (by unfold massZ; positivity) (hb _) _)
      rw [← pow_mul] at hl
      unfold massZ at hl
      exact pt_bound ((le_add_of_nonneg_right (abs_nonneg _)).trans hl)
        ((le_add_of_nonneg_left (abs_nonneg _)).trans hl)
    · intro M e hi ht
      exact PointGet.times (p := fun s => amplify (p (arg s)) (idx s)) ht (e.point h)
  have hc : CGet E (fun a => pt (amplify (p a) (n a))) := ⟨hg.fst.real,hg.snd.real⟩
  exact hc.congr fun a => (amplify_correct ..).symm

end
end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack
variable {α β : Type} {E : Env α} {M : Env β} {g : β → α}
   {n m i : α → ℕ} {p : α → Prop}

theorem Extends.id (E : Env α) : Extends E E id := fun {_} h => h
theorem Extends.reindex (E : Env α) (g : β → α) : Extends E (E.reindex g) g :=
  fun {_} h => h.pull g

theorem Num.mod (h : Num E n) (k : Num E m) : Num E (fun a => n a % m a) :=
  (h.sub (k.mul (h.div k))).congr fun a => by have := Nat.mod_add_div (n a) (m a); omega

theorem Num.first (h : Num E n) (P : α → ℕ → Prop)
    (hi : ∀ a, i a ≤ n a) (hu : ∀ a j, j < n a → j ≤ i a → (P a j ↔ j = i a))
    (g : ∀ M : Env (Steps n), Extends E M arg → Num M idx →
      Test M (fun s => P (arg s) (idx s))) : Num E i := by
  let v (a : α) (j : ℕ) := min (i a) j
  refine (h.indexed (fun a j => unary (v a j)) ((Num.const _ 0).eq (by simp [v]))
    (h.idx_small.mono ?_) ?_).eq ?_
  · intro s; rw [unary_len]; exact min_le_right ..
  · intro M e hj ht
    have hv : Num M (fun s => v (arg s) (idx s)) := ht
    classical
    refine (((hv.lt hj).or (g M e hj)).numIf hv hj.up).eq (fun s => ?_)
    dsimp only [v]
    by_cases hl : idx s ≤ i (arg s)
    · simp only [hu (arg s) (idx s) s.property hl]; split <;> congr 1 <;> omega
    · rw [if_pos (Or.inl (by omega))]; congr 1; omega
  · intro a; simp [v,hi a]

def inside {n : ℕ} (u : Fin n → Bits) (i : ℕ) := if h : i < n then u ⟨i,h⟩ else []
def ft {n : ℕ} (u : Fin n → Bits) := tab (inside u) n

theorem ft_max {n b : ℕ} {u : Fin n → Bits} (h : ∀ i, (u i).length ≤ b) :
    (ft u).length ≤ n * (2*b+1) :=
  tab_max fun i hi => by rw [inside,dif_pos hi]; exact h _

theorem inside_step {n : ℕ} (u : Fin n → Bits) (j : Fin n) :
    tab (inside u) (j.val+1) = pair (u j) (tab (inside u) j.val) := by
  rw [tab]; simp only [inside,dif_pos j.isLt]

theorem Num.table (hn : Num E n) (u : ∀ a, Fin (n a) → Bits)
    (h : ∀ {β : Type} (M : Env β) (g : β → α), Extends E M g →
      ∀ j : (s : β) → Fin (n (g s)), Num M (fun s => (j s).val) →
      Get M (fun s => u (g s) (j s))) :
    Get E (fun a => ft (u a)) := by
  refine hn.tabulate (fun a => inside (u a)) ?_
  intro M e hj
  refine (h M arg e (fun s => ⟨idx s,s.property⟩) hj).eq ?_
  intro s
  rw [inside,dif_pos (show idx s < n (arg s) from s.property)]

theorem Get.entry {u : ∀ a, Fin (n a) → Bits}
    (h : Get E (fun a => ft (u a))) (hn : Num E n) (j : (a : α) → Fin (n a))
    (hj : Num E (fun a => (j a).val)) : Get E (fun a => u a (j a)) := by
  refine (Get.fetch (u := fun a => inside (u a)) h hj (fun a => (j a).isLt) hn).eq ?_
  intro a
  rw [inside,dif_pos (j a).isLt]

theorem Get.preEntry {u : ∀ a, Fin (n a) → Bits}
    (h : Get E (fun a => tab (inside (u a)) (m a))) (hm : Num E m)
    (j : (a : α) → Fin (n a)) (hj : Num E (fun a => (j a).val))
    (hl : ∀ a, (j a).val < m a) : Get E (fun a => u a (j a)) := by
  refine (Get.fetch (u := fun a => inside (u a)) h hj hl hm).eq ?_
  intro a
  rw [inside,dif_pos (j a).isLt]

theorem Num.firstFin (hn : Num E n) (P : ∀ a, Fin (n a) → Prop)
    (hi : ∀ a, i a ≤ n a)
    (hu : ∀ a (j : Fin (n a)), j.val ≤ i a → (P a j ↔ j.val = i a))
    (h : ∀ {β : Type} (M : Env β) (g : β → α), Extends E M g →
      ∀ j : (s : β) → Fin (n (g s)), Num M (fun s => (j s).val) →
      Test M (fun s => P (g s) (j s))) : Num E i := by
  refine hn.first (fun a j => ∃ hj : j < n a, P a ⟨j,hj⟩) hi ?_ ?_
  · intro a j hj hl
    exact ⟨fun ⟨_,h⟩ => (hu a ⟨j,hj⟩ hl).mp h,fun he => ⟨hj,(hu a ⟨j,hj⟩ hl).mpr he⟩⟩
  · intro M e hj
    exact (h M arg e (fun s => ⟨idx s,s.property⟩) hj).congr
      (fun s => ⟨fun ⟨_,hp⟩ => hp,fun hp => ⟨s.property,hp⟩⟩)

theorem Test.splitTest {q : α → Prop} (h : Test E p)
    (ht : Test (E.reindex (fun a : {a // p a} => a.val)) (fun a => q a.val))
    (hf : Test (E.reindex (fun a : {a // ¬p a} => a.val)) (fun a => q a.val)) :
    Test E q := by
  classical
  exact Test.of_truth (h.split ht.truth hf.truth)

theorem Test.const (E : Env α) (p : Prop) : Test E (fun _ => p) := by
  classical
  exact Test.of_truth (Get.const _ [decide p])

end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack
open Polynomial Grid Relations Reduction
noncomputable section
variable {α β : Type} {E : Env α} {M : Env β} {g : β → α}
  {d w i j k : α → ℕ} {b : α → Point} {r : α → Domain}

theorem Num.prec (h : Num E i) : Num E (fun a => precisionBits (i a)) := by
  have h6 := (Num.const E 6).mul h
  exact (h6.add (Num.const E 3)).add
    ((h6.up.add (((Num.const E 2).mul h).mul h)).mul h)

theorem Num.rounds (h : Num E i) : Num E (fun a => Grid.rounds (i a)) := by
  have h2 := (Num.const E 2).mul h
  exact ((h.prec.add ((h2.add (Num.const E 2)).mul h)).add h2).add h2

theorem Num.diag (h : Num E i) : Num E (fun a => diagonalBits (i a)) :=
  (((h.prec.add (((Num.const E 2).mul h).mul h)).up).mul (Num.const E 2)).up

theorem Num.limit (h : Num E d) (hw : Num E w) :
    Num E (fun a => Frame.limit (d a) (w a)) :=
  (Num.const E 3).mul (((Num.const E 2).mul ((hw.mul h).mul h.up)).up)

theorem Num.maxCells (h : Num E i) : Num E (fun a => Grid.maxCells (i a)) :=
  h.mul ((((Num.const E 2).mul ((h.up.pow 2).up)).up).pow 2)

theorem Extends.coeff (h : Extends initialEnv E r) (hi : Num E i)
    (hl : ∀ a, i a < (r a).val.natDegree+1) :
    Zed E (fun a => (r a).val.coeff (i a)) :=
  Get.fetch (u := fun a j => binary ((r a).val.coeff j)) (h source_tab) hi hl
    (h.num source_degree.up)

theorem PointGet.center (h : PointGet E b) (hi : Num E i) :
    CGet E (fun a => Grid.center 1 (b a) ^ i a) := by
  refine (h.pow hi).congr fun a => ?_
  have hc : Grid.center 1 (b a) = pt (b a) := by apply Complex.ext <;> simp [Grid.center,pt]
  rw [hc]

theorem Extends.powers (h : Extends initialEnv E r) (hb : PointGet E b) (hi : Num E i) :
    CGet E (fun a => Grid.powers (r a).val (b a) (i a)) := by
  have hn := h.num source_length
  have hc := (((Num.const E 2).mul hn).mul hi).rtwo.div (hn.rounds.mul hi).rtwo
  refine (hn.prec.rtwo.cpx.mul ((hb.center hi).mul hc.cpx)).congr (fun a => ?_)
  have he : Grid.center (meshWidth (inputSize (r a))) (b a) =
      Grid.center 1 (b a) * (meshWidth (inputSize (r a)) : ℂ) := by
    apply Complex.ext <;> simp [Grid.center]
  unfold Grid.powers scale
  rw [show (word (r a).val).length = inputSize (r a) from rfl, he, mul_pow]
  simp only [meshWidth,stepSize,initial,pow_mul,div_pow,Complex.ofReal_div,Complex.ofReal_pow]

theorem Extends.taylor (h : Extends initialEnv E r) (hb : PointGet E b)
    (hk : Num E k) (hi : Num E i) :
    CGet E (fun a => Grid.scaledTaylor (r a).val (k a) (b a) (i a)) := by
  unfold Grid.scaledTaylor
  refine (h.num source_degree.up).complexSum _ ?_
  intro M e hj
  have hr := h.trans e
  have hz := hr.coeff hj (fun s => s.property)
  have hw := (e.point hb).center (hj.sub (e.num hi))
  have hx := ((((Num.const M 2).mul (hr.num source_length)).mul hj).ctwo)
  have hy := ((e.num hk).mul ((hr.num source_degree).sub hj)).ctwo
  refine (((((hj.choose (e.num hi)).cpx.mul hz.cpx).mul hw).mul hx).mul hy).congr ?_
  intro s
  simp only [pow_mul,inputSize]

theorem Extends.detect (h : Extends initialEnv E r) (hb : PointGet E b) (hk : Num E k) :
    Test E (fun a => Grid.test (r a).val (k a) (b a)) := by
  have hn := h.num source_degree.up
  have h0 := h.taylor hb hk (Num.const _ 0)
  have ht : RealGet E (fun a => ((r a).val.natDegree+1:ℝ)^2) := by
    simpa using hn.bin.real.sq
  unfold Grid.test
  simp only [Finset.mem_range]
  refine hn.some _ ?_
  intro M e hj
  exact (e.real h0.normSq).le ((e.real ht).mul
    ((h.trans e).taylor (e.point hb) (e.num hk) hj.up).normSq)

end
end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack
open Polynomial Grid Reduction Reduction.Frame
noncomputable section
variable {α β : Type} {E : Env α} {M : Env β} {g : β → α}

def colCode {n d : ℕ} {z : ℕ → ℂ} (F : Frame n d z) (j : Idx d) :=
  pair (ratCode (F.D j)) (ft (fun i => ratCode (F.μ i j)))

def rowCode {n d : ℕ} {z : ℕ → ℂ} (F : Frame n d z) (i : Idx d) :=
  ft (fun k : Idx d => binary ((F.row i).coeff k))

def matrix {n d : ℕ} {z : ℕ → ℂ} (F : Frame n d z) :=
  pair (ft (colCode F)) (ft (rowCode F))

def Sound {n d : ℕ} {z : ℕ → ℂ} (F : Frame n d z) :=
  (∀ i, valid (F.D i)) ∧ ∀ i j, valid (F.μ i j)

variable {n d : α → ℕ} {z : α → ℕ → ℂ}
  {F : ∀ a, Frame (n a) (d a) (z a)}
  {i j k : ∀ a, Idx (d a)}

structure Mat (E : Env α) (F : ∀ a, Frame (n a) (d a) (z a)) : Prop where
  dim : Num E d
  ok : ∀ a, Sound (F a)
  code : Get E (fun a => matrix (F a))

theorem Extends.mat (e : Extends E M g) (h : Mat E F) :
    Mat M (fun s => F (g s)) := ⟨e.num h.dim,fun _ => h.ok _, e h.code⟩

theorem Mat.col (h : Mat E F) (j : ∀ a, Idx (d a)) (hj : Num E (fun a => (j a).val)) :
    Get E (fun a => colCode (F a) (j a)) := by
  have hc := (Get.unpair (u := fun a => ft (colCode (F a)))
    (v := fun a => ft (rowCode (F a))) h.code).1
  exact hc.entry h.dim.up j hj

theorem col_split (hj : Get E (fun a => colCode (F a) (j a))) :
    Get E (fun a => ratCode ((F a).D (j a))) ∧
    Get E (fun a => ft (fun i => ratCode ((F a).μ i (j a)))) := Get.unpair hj

theorem Mat.diag (h : Mat E F) (j : ∀ a, Idx (d a)) (hj : Num E (fun a => (j a).val)) :
    RealGet E (fun a => (F a).D (j a)) :=
  ⟨fun a => (h.ok a).1 _, (col_split (h.col j hj)).1⟩

theorem Mat.mu (h : Mat E F) (i j : ∀ a, Idx (d a)) (hi : Num E (fun a => (i a).val))
    (hj : Num E (fun a => (j a).val)) : RealGet E (fun a => (F a).μ (i a) (j a)) :=
  ⟨fun a => (h.ok a).2 _ _, (col_split (h.col j hj)).2.entry h.dim.up i hi⟩

theorem Mat.coeff (h : Mat E F) (i k : ∀ a, Idx (d a))
    (hi : Num E (fun a => (i a).val)) (hk : Num E (fun a => (k a).val)) :
    Zed E (fun a => ((F a).row (i a)).coeff (k a)) := by
  have hr := (Get.unpair (u := fun a => ft (colCode (F a)))
    (v := fun a => ft (rowCode (F a))) h.code).2.entry h.dim.up i hi
  exact Get.entry (u := fun a l => binary (((F a).row (i a)).coeff l)) hr h.dim.up k hk

theorem makeMat (hd : Num E d)
    (hD : ∀ {β : Type} (M : Env β) (g : β → α), Extends E M g →
      ∀ j : (s : β) → Idx (d (g s)), Num M (fun s => (j s).val) →
      RealGet M (fun s => (F (g s)).D (j s)))
    (hμ : ∀ {β : Type} (M : Env β) (g : β → α), Extends E M g →
      ∀ i j : (s : β) → Idx (d (g s)), Num M (fun s => (i s).val) →
      Num M (fun s => (j s).val) → RealGet M (fun s => (F (g s)).μ (i s) (j s)))
    (hr : ∀ {β : Type} (M : Env β) (g : β → α), Extends E M g →
      ∀ i k : (s : β) → Idx (d (g s)), Num M (fun s => (i s).val) →
      Num M (fun s => (k s).val) → Zed M (fun s => ((F (g s)).row (i s)).coeff (k s))) :
    Get E (fun a => matrix (F a)) := by
  unfold matrix
  apply Get.pairing
  · refine hd.up.table _ ?_
    intro β M g e j hj
    unfold colCode
    apply (hD M g e j hj).value.pairing
    refine (e.num hd.up).table _ ?_
    intro γ L f ef i hi
    exact (hμ L _ (e.trans ef) i (fun t => j (f t)) hi (ef.num hj)).value
  · refine hd.up.table _ ?_
    intro β M g e i hi
    unfold rowCode
    refine (e.num hd.up).table _ ?_
    intro γ L f ef k hk
    exact hr L _ (e.trans ef) (fun t => i (f t)) k (ef.num hi) hk

theorem finEq {m : α → ℕ} {i j : ∀ a, Fin (m a)}
    (hi : Num E (fun a => (i a).val)) (hj : Num E (fun a => (j a).val)) :
    Test E (fun a => i a = j a) :=
  (hi.equal hj).congr (fun _ => Fin.ext_iff)

theorem Mat.reduce (h : Mat E F) (i j : ∀ a, Idx (d a))
    (hi : Num E (fun a => (i a).val)) (hj : Num E (fun a => (j a).val))
    (hl : ∀ a, i a < j a) :
    Get E (fun a => matrix ((F a).reduceRow (hl a) (round ((F a).μ (j a) (i a))))) := by
  have hq := (h.mu j i hj hi).roundZ
  refine makeMat h.dim ?_ ?_ ?_
  · intro β M g e k hk
    exact (e.mat h).diag k hk
  · intro β M g e k l hk hl'
    have H := e.mat h
    have ha := H.mu (fun s => j (g s)) l (e.num hj) hl'
    have hb := H.mu (fun s => i (g s)) l (e.num hi) hl'
    have he := finEq (i := k) (j := fun s => j (g s)) hk (e.num hj)
    refine (he.realIf (ha.sub ((e.zed hq).real.mul hb)) (H.mu k l hk hl')).congr ?_
    intro s
    simp only [reduceRow,changeRows,zsmul_eq_mul]
  · intro β M g e k l hk hl'
    have H := e.mat h
    have ha := H.coeff (fun s => j (g s)) l (e.num hj) hl'
    have hb := H.coeff (fun s => i (g s)) l (e.num hi) hl'
    have he := finEq (i := k) (j := fun s => j (g s)) hk (e.num hj)
    refine (he.zIf (ha.sub ((e.zed hq).mul hb)) (H.coeff k l hk hl')).congr ?_
    intro s
    simp only [reduceRow,changeRows]
    split <;> simp [zsmul_eq_mul]

theorem Mat.sweepStep (h : Mat E F) {t : α → ℕ} (ht : Num E t) :
    Get E (fun a => matrix ((F a).cleanAt (t a))) := by
  let i (a : α) : Idx (d a) := ⟨d a-t a%(d a+1),by omega⟩
  let j (a : α) : Idx (d a) := ⟨t a/(d a+1)%(d a+1),Nat.mod_lt _ (by omega)⟩
  have hi : Num E (fun a => (i a).val) := h.dim.sub (ht.mod h.dim.up)
  have hj : Num E (fun a => (j a).val) := (ht.div h.dim.up).mod h.dim.up
  have hl : Test E (fun a => i a < j a) := hi.lt hj
  apply hl.split
  · let S := {a // i a < j a}
    have e := Extends.reindex E (fun a : S => a.val)
    refine ((e.mat h).reduce (fun a => i a.val) (fun a => j a.val) (e.num hi) (e.num hj)
      (fun a => a.property)).eq ?_
    intro a
    have he : (F a.val).cleanAt (t a.val) =
        (F a.val).reduceRow a.property (round ((F a.val).μ (j a.val) (i a.val))) :=
      dif_pos a.property
    rw [he]
  · refine (h.code.pull _).eq ?_
    intro a
    have he : (F a.val).cleanAt (t a.val) = F a.val := dif_neg a.property
    rw [he]

end
end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack
open Polynomial Grid Reduction Reduction.Frame
noncomputable section
variable {α β : Type} {E : Env α} {M : Env β} {g : β → α}
    {n d : α → ℕ} {z : α → ℕ → ℂ} {F : ∀ a, Frame (n a) (d a) (z a)}

theorem swapNum (i j k : ∀ a, Idx (d a)) (hi : Num E (fun a => (i a).val))
    (hj : Num E (fun a => (j a).val)) (hk : Num E (fun a => (k a).val)) :
    Num E (fun a => (Equiv.swap (i a) (j a) (k a)).val) := by
  refine ((finEq (i := k) (j := i) hk hi).numIf hj
    ((finEq (i := k) (j := j) hk hj).numIf hi hk)).congr ?_
  intro a
  rw [Equiv.swap_apply_def]
  split_ifs <;> rfl

theorem Mat.swap (h : Mat E F) (i j : ∀ a, Idx (d a))
    (hi : Num E (fun a => (i a).val)) (hj : Num E (fun a => (j a).val))
    (hl : ∀ a, (i a).val + 1 = (j a).val) :
    Get E (fun a => matrix ((F a).exchange (i := i a) (j := j a) (hl a))) := by
  have ha := h.diag i hi
  have hb := h.diag j hj
  have ht := h.mu j i hj hi
  have hs := hb.add (ht.sq.mul ha)
  refine makeMat h.dim ?_ ?_ ?_
  · intro β M g e k hk
    have h1 := finEq (i := k) (j := fun s => i (g s)) hk (e.num hi)
    have h2 := finEq (i := k) (j := fun s => j (g s)) hk (e.num hj)
    exact h1.realIf (e.real hs) (h2.realIf (e.real ((ha.mul hb).div hs))
      ((e.mat h).diag k hk))
  · intro β M g e k l hk hl'
    let u (s : β) := Equiv.swap (i (g s)) (j (g s)) (k s)
    have hu : Num M (fun s => (u s).val) :=
      swapNum (fun s => i (g s)) (fun s => j (g s)) k (e.num hi) (e.num hj) hk
    have h1 := finEq (i := l) (j := fun s => i (g s)) hl' (e.num hi)
    have h2 := finEq (i := l) (j := fun s => j (g s)) hl' (e.num hj)
    have xa := (e.mat h).mu u (fun s => i (g s)) hu (e.num hi)
    have xb := (e.mat h).mu u (fun s => j (g s)) hu (e.num hj)
    have xc := (e.mat h).mu u l hu hl'
    exact h1.realIf ((((e.real (ht.mul ha)).mul xa).add ((e.real hb).mul xb)).div (e.real hs))
      (h2.realIf (xa.sub ((e.real ht).mul xb)) xc)
  · intro β M g e k l hk hl'
    exact (e.mat h).coeff (fun s => Equiv.swap (i (g s)) (j (g s)) (k s)) l
      (swapNum (fun s => i (g s)) (fun s => j (g s)) k (e.num hi) (e.num hj) hk) hl'

def failing {n d : ℕ} {z : ℕ → ℂ} (F : Frame n d z) :=
  if h : F.bad.Nonempty then (F.bad.min' h).val else d

theorem Mat.failing (h : Mat E F) : Num E (fun a => Stack.failing (F a)) := by
  refine h.dim.firstFin (fun a k => k ∈ (F a).bad) ?_ ?_ ?_
  · intro a; unfold Stack.failing; split
    · exact (Fin.isLt _).le
    · exact le_rfl
  · intro a j
    unfold Stack.failing
    split
    · rename_i hb
      intro hl
      constructor
      · intro hj
        exact le_antisymm hl (Finset.min'_le _ _ hj)
      · intro he
        rw [Fin.ext he]
        exact Finset.min'_mem _ _
    · rename_i hb
      intro _
      exact iff_of_false (fun hj => hb ⟨j,hj⟩) (ne_of_lt j.isLt)
  · intro β M g e j hj
    have hu := (e.mat h).diag (fun s => (j s).succ) hj.up
    have hv := (e.mat h).diag (fun s => (j s).castSucc) hj
    exact ((hu.add hu).lt hv).congr (fun s => by simp [bad,two_mul])

theorem Mat.advance (h : Mat E F) (hc : Mat E (fun a => (F a).clean)) :
    Get E (fun a => matrix ((F a).advance)) := by
  have hb : Test E (fun a => (F a).bad.Nonempty) := (h.failing.lt h.dim).congr (fun a => by
    unfold Stack.failing; split
    · exact iff_of_true (by assumption) (Fin.isLt _)
    · exact iff_of_false (by assumption) (lt_irrefl _))
  apply hb.split
  · let S := {a // (F a).bad.Nonempty}
    let j (s : S) := (F s.val).bad.min' s.property
    have e := Extends.reindex E (fun s : S => s.val)
    have hj : Num (E.reindex (fun s : S => s.val)) (fun s => (j s).val) :=
      (e.num h.failing).congr (fun s => by simp only [Stack.failing,dif_pos s.property,j])
    refine ((e.mat hc).swap (fun s => (j s).castSucc) (fun s => (j s).succ)
      hj hj.up (fun _ => rfl)).eq ?_
    intro s
    rw [Frame.advance,dif_pos s.property]
    rfl
  · refine (h.code.pull _).eq ?_
    intro s
    rw [Frame.advance,dif_neg s.property]

end
end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack
open Polynomial Grid Reduction Reduction.Frame
noncomputable section

def tabBits (n b : ℕ) := n*(2*b+1)
def pairBits (b c : ℕ) := 2*b+(c+1)
def realBits (b : ℕ) := 3*b+6

theorem pair_len {u v : Bits} {b c : ℕ} (h : u.length ≤ b) (g : v.length ≤ c) :
    (pair u v).length ≤ pairBits b c := by
  rw [pair,List.length_append,List.length_cons,quote_length,pairBits]
  omega

def matBits (d N : ℕ) :=
  let w := diagonalBits N
  let v := gramBits N
  let m := volBits d w v
  let col := pairBits (realBits (w+(v+m))) (tabBits (d+1) (realBits (sweepBits d w+m)))
  pairBits (tabBits (d+1) col) (tabBits (d+1) (tabBits (d+1) (rowBits d w+2)))

variable {α : Type} {E : Env α} {d N m n : α → ℕ}
    {r : α → Domain} {p : α → Point}

theorem Num.tb (h : Num E m) (g : Num E n) : Num E (fun a => tabBits (m a) (n a)) :=
  h.mul (((Num.const E 2).mul g).up)

theorem Num.pb (h : Num E m) (g : Num E n) : Num E (fun a => pairBits (m a) (n a)) :=
  ((Num.const E 2).mul h).add g.up

theorem Num.rb (h : Num E m) : Num E (fun a => realBits (m a)) :=
  ((Num.const E 3).mul h).add (Num.const E 6)

theorem Num.matBits (h : Num E d) (hn : Num E N) :
    Num E (fun a => Stack.matBits (d a) (N a)) := by
  have w := hn.diag
  have v := ((hn.rounds.mul hn).mul (Num.const E 2)).up
  have m := (v.add w).mul h.up
  have sw := ((Num.const E 2).mul (h.up.pow 2)).add ((w.mul h).add (h.add w))
  have rw' := h.add (w.add (sw.mul (Num.const E 2)))
  have col := (w.add (v.add m)).rb.pb (h.up.tb (sw.add m).rb)
  exact (h.up.tb col).pb (h.up.tb (h.up.tb (rw'.add (Num.const E 2))))

def run (a : Domain) (p : Point) {d : ℕ} (l : d ≤ a.val.natDegree) (r t : ℕ) :=
  (Frame.advance^[r] (Init.frame (powers a.val p) l)).sweep t

theorem run_info {a : Domain} {p : Point} {d : ℕ} (hp : p ∈ locations a.val)
    (l : d ≤ a.val.natDegree) (r t : ℕ) (ht : t ≤ (d+1)^2) :
    Sound (run a p l r t) ∧ (matrix (run a p l r t)).length ≤ matBits d (inputSize a) := by
  obtain ⟨hm,hd,hr⟩ := frame_sizes a.property.1 hp l r t ht
  refine ⟨⟨fun i => ratio_ok (hd i), fun i j => ratio_ok (hm i j)⟩,?_⟩
  exact pair_len (ft_max fun j => pair_len (rat_bound (hd j)) (ft_max fun i => rat_bound (hm i j)))
    (ft_max fun i => ft_max fun k => binary_bound (hr i k.val))

theorem run_clean (h : Extends initialEnv E r) (hp : ∀ a, p a ∈ locations (r a).val)
    (hd : Num E d) (l : ∀ a, d a ≤ (r a).val.natDegree) (q : α → ℕ)
    (hx : Get E (fun a => matrix (run (r a) (p a) (l a) (q a) 0))) :
    Mat E (fun a => (run (r a) (p a) (l a) (q a) 0).clean) := by
  have hn := hd.up.pow 2
  refine ⟨hd,fun a => (run_info (hp a) (l a) (q a) _ le_rfl).1,?_⟩
  refine hn.indexed (fun a t => matrix (run (r a) (p a) (l a) (q a) t)) hx ?_ ?_
  · exact ((hd.matBits (h.num source_length)).bound.pull arg).mono
      fun s => (run_info (hp (arg s)) (l _) (q _) (idx s) s.property.le).2
  intro M e hi ht
  have hx' : Mat M (fun s => run (r (arg s)) (p (arg s)) (l (arg s)) (q (arg s)) (idx s)) :=
    ⟨e.num hd,fun s => (run_info (hp _) (l _) _ _ s.property.le).1,ht⟩
  exact hx'.sweepStep hi

theorem run_basis (h : Extends initialEnv E r) (hp : ∀ a, p a ∈ locations (r a).val)
    (hd : Num E d) (l : ∀ a, d a ≤ (r a).val.natDegree)
    (hx : Get E (fun a => matrix (Init.frame (powers (r a).val (p a)) (l a)))) :
    Mat E (fun a => basis (r a).val (p a) (d a) (l a)) := by
  have hn := hd.limit (h.num source_length).diag
  refine ⟨hd,fun a => (run_info (hp a) (l a) (limit (d a) (diagonalBits (inputSize (r a))))
    0 (Nat.zero_le _)).1,?_⟩
  refine hn.indexed (fun a i => matrix (run (r a) (p a) (l a) i 0)) hx ?_ ?_
  · exact ((hd.matBits (h.num source_length)).bound.pull arg).mono
      fun s => (run_info (hp (arg s)) (l _) (idx s) 0 (Nat.zero_le _)).2
  intro M e hi ht
  have hx' : Mat M (fun s => run (r (arg s)) (p (arg s)) (l (arg s)) (idx s) 0) :=
    ⟨e.num hd,fun s => (run_info (hp _) (l _) _ 0 (Nat.zero_le _)).1,ht⟩
  have hc := run_clean (h.trans e) (p := fun s => p (arg s)) (fun s => hp (arg s))
    (e.num hd) (fun s => l (arg s)) idx ht
  refine (hx'.advance hc).eq ?_
  intro s
  simp only [run,sweep,Function.iterate_succ_apply']

end
end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack
open Polynomial Grid Reduction Reduction.Frame
noncomputable section
variable {α β : Type} {E : Env α} {M : Env β} {g : β → α}
    {d n : α → ℕ} {z : α → ℕ → ℂ} {F : ∀ a, Frame (n a) (d a) (z a)}

theorem CGet.dot {x y : α → ℂ} (h : CGet E x) (k : CGet E y) :
    RealGet E (fun a => innerₗ ℂ (x a) (y a)) := by
  refine ((h.re.mul k.re).add (h.im.mul k.im)).congr ?_
  intro a
  rw [innerₗ_apply_apply,real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  simp only [← pow_two,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im]
  ring

def correction (z : ℕ → ℂ) (i j k : ℕ) :=
  Init.residual z k (z k) (z i) * Init.residual z k (z k) (z j) / Init.D z k

theorem residual_sum (z : ℕ → ℂ) (i j m : ℕ) :
    Init.residual z m (z i) (z j) =
      innerₗ ℂ (z i) (z j) - ∑ k ∈ Finset.range m, correction z i j k := by
  induction m with
  | zero => simp [Init.residual]
  | succ m ih =>
    rw [Init.residual,Init.next_apply,ih,Finset.sum_range_succ,← sub_sub]
    rfl

theorem correction_mu {d n : ℕ} {z : ℕ → ℂ} (l : d ≤ n)
    (i j k : Idx d) (hi : k < i) (hj : k < j) :
    correction z i j k = (Init.frame z l).μ i k * (Init.frame z l).μ j k *
      (Init.frame z l).D k := by
  simp only [correction,Init.frame,Init.mu,if_neg hi.ne',if_neg hj.ne',if_pos hi,if_pos hj,
    zero_add]
  have hd : Init.D z k ≠ 0 := (lt_of_lt_of_le zero_lt_one (Init.D_ge z k)).ne'
  field_simp

structure PartialCols (E : Env α) (F : ∀ a, Frame (n a) (d a) (z a)) (m : α → ℕ) : Prop where
  dim : Num E d
  len : Num E m
  ok : ∀ a, Sound (F a)
  code : Get E (fun a => tab (inside (colCode (F a))) (m a))

variable {m : α → ℕ}

theorem Extends.cols (e : Extends E M g) (h : PartialCols E F m) :
    PartialCols M (fun s => F (g s)) (fun s => m (g s)) :=
  ⟨e.num h.dim,e.num h.len,fun _ => h.ok _,e h.code⟩

theorem PartialCols.item (h : PartialCols E F m) (k : ∀ a, Idx (d a))
    (hk : Num E (fun a => (k a).val)) (hl : ∀ a, (k a).val < m a) :
    RealGet E (fun a => (F a).D (k a)) ∧
      ∀ i : ∀ a, Idx (d a), Num E (fun a => (i a).val) →
        RealGet E (fun a => (F a).μ (i a) (k a)) := by
  have hc := col_split (F := F) (j := k) (h.code.preEntry h.len k hk hl)
  exact ⟨⟨fun a => (h.ok a).1 _,hc.1⟩,fun i hi =>
    ⟨fun a => (h.ok a).2 _ _,hc.2.entry h.dim.up i hi⟩⟩

theorem PartialCols.residual (l : ∀ a, d a ≤ n a)
    (h : PartialCols E (fun a => Init.frame (z a) (l a)) m) (i j : ∀ a, Idx (d a))
    (hi : Num E (fun a => (i a).val)) (hj : Num E (fun a => (j a).val))
    (zi : CGet E (fun a => z a (i a))) (zj : CGet E (fun a => z a (j a)))
    (li : ∀ a, m a ≤ (i a).val) (lj : ∀ a, m a ≤ (j a).val) :
    RealGet E (fun a => Init.residual (z a) (m a) (z a (i a)) (z a (j a))) := by
  simp only [residual_sum]
  apply (zi.dot zj).sub
  refine h.len.realSum _ ?_
  intro M e hk
  have hs (s : Steps m) : idx s < m (arg s) := s.property
  let k (s : Steps m) : Idx (d (arg s)) :=
    ⟨idx s, ((hs s).trans_le (li _)).trans (i _).isLt⟩
  obtain ⟨hv,hu⟩ := (e.cols h).item k hk hs
  have ha := hu (fun s => i (arg s)) (e.num hi)
  have hb := hu (fun s => j (arg s)) (e.num hj)
  exact ((ha.mul hb).mul hv).congr fun s =>
    correction_mu (z := z (arg s)) (l _) (i _) (j _) (k s)
      (Fin.lt_def.mpr ((hs s).trans_le (li _))) (Fin.lt_def.mpr ((hs s).trans_le (lj _)))

variable {r : α → Domain} {p : α → Point}

theorem init_col (h : Extends initialEnv E r) (hp : PointGet E p)
    (l : ∀ a, d a ≤ (r a).val.natDegree) (j : ∀ a, Idx (d a))
    (hc : PartialCols E (fun a => Init.frame (powers (r a).val (p a)) (l a))
      (fun a => (j a).val)) :
    Get E (fun a => colCode (Init.frame (powers (r a).val (p a)) (l a)) (j a)) := by
  have hj := hc.len
  have hz := h.powers hp hj
  have hD := (RealGet.one E).add (hc.residual l j j hj hj hz hz (fun _ => le_rfl) (fun _ => le_rfl))
  unfold colCode
  apply hD.value.pairing
  refine hc.dim.up.table _ ?_
  intro β M g e i hi
  let k (s : β) := j (g s)
  have he := finEq (i := i) (j := k) hi (e.num hj)
  have hu := he.realIf (RealGet.one _) (RealGet.zero _)
  have ht : Test M (fun s => k s < i s) := (e.num hj).lt hi
  apply ht.split
  · let S := {s // k s < i s}
    have f := Extends.reindex M (fun s : S => s.val)
    have hx := (e.trans f).cols hc
    have ha := hx.residual (fun s => l (g s.val)) (fun s => k s.val) (fun s => i s.val)
      hx.len (f.num hi) ((e.trans f).cpx hz) ((h.trans (e.trans f)).powers
        ((e.trans f).point hp) (f.num hi)) (fun _ => le_rfl)
      (fun s => (Fin.lt_def.mp s.property).le)
    refine ((f.real hu).add (ha.div ((e.trans f).real hD))).value.eq ?_
    intro s
    have hlt : j (g s.val) < i s.val := s.property
    simp only [Init.frame,Init.mu,if_pos hlt,k,Init.D,Init.pivot]
  · refine ((hu.add (RealGet.zero _)).value.pull _).eq ?_
    intro s
    have hlt : ¬ j (g s.val) < i s.val := s.property
    simp only [Init.frame,Init.mu,if_neg hlt,k]

end
end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack
open Polynomial Grid Relations Reduction Reduction.Frame
noncomputable section
variable {α : Type} {E : Env α} {d : α → ℕ}
    {r : α → Domain} {p : α → Point}

theorem start_basis (h : Extends initialEnv E r) (hb : PointGet E p)
    (hp : ∀ a, p a ∈ locations (r a).val)
    (hd : Num E d) (l : ∀ a, d a ≤ (r a).val.natDegree) :
    Mat E (fun a => basis (r a).val (p a) (d a) (l a)) := by
  let F (a : α) := Init.frame (powers (r a).val (p a)) (l a)
  have info (a : α) : Sound (F a) ∧ (matrix (F a)).length ≤ matBits (d a) (inputSize (r a)) :=
    run_info (hp a) (l a) 0 0 (Nat.zero_le _)
  refine run_basis h hp hd l ?_
  change Get E (fun a => pair (ft (colCode (F a))) (ft (rowCode (F a))))
  apply Get.pairing
  · refine hd.up.indexed (fun a => tab (inside (colCode (F a)))) (Get.const E []) ?_ ?_
    · refine ((hd.matBits (h.num source_length)).bound.pull arg).mono ?_
      intro s
      refine (tab_mono _ s.property.le).trans (le_trans ?_ (info (arg s)).2)
      change (ft (colCode (F (arg s)))).length ≤ _
      rw [matrix,pair,List.length_append,quote_length]
      omega
    intro M e hj ht
    let j (s : Steps (fun a => d a+1)) : Idx (d (arg s)) := ⟨idx s,s.property⟩
    have hc : PartialCols M (fun s => F (arg s)) (fun s => (j s).val) :=
      ⟨e.num hd,hj,fun s => (info _).1,ht⟩
    refine ((init_col (h.trans e) (e.point hb) (fun s => l (arg s)) j hc).pairing ht).eq ?_
    intro s
    exact inside_step (colCode (F (arg s))) (j s)
  · refine hd.up.table _ ?_
    intro β M g e i hi
    unfold rowCode
    refine (e.num hd.up).table _ ?_
    intro γ L f ef k hk
    refine ((hk.equal (ef.num hi)).zIf (Zed.const _ 1) (Zed.const _ 0)).eq ?_
    intro s
    simp only [F,Init.frame,Init.row,coeff_X_pow]

theorem Extends.passed (h : Extends initialEnv E r) (hb : PointGet E p)
    (hp : ∀ a, p a ∈ locations (r a).val)
    (hd : Num E d) (l : ∀ a, d a < (r a).val.natDegree+1) :
    Test E (fun a => d a ∈ Relations.passed (r a).val.natDegree (inputSize (r a))
      (Grid.powers (r a).val (p a)) (vectors (r a).val (p a))) := by
  have l' (a) := Nat.le_of_lt_succ (l a)
  have H := start_basis h hb hp hd l'
  have he := H.diag (fun _ => 0) (Num.const E 0)
  have hx := (((Num.const E 5).mul (h.num source_length)).up.rtwo).sq
  refine (he.le hx).congr (fun a => ?_)
  rw [Relations.passed,Finset.mem_filter,Finset.mem_range,and_iff_right (l a),
    vectors,dif_pos (l' a),Frame.energy_first]
  rfl

end
end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack
open Polynomial Grid
noncomputable section
open scoped Classical

def place (s : Finset ℕ) (i : ℕ) := (s.filter (· < i)).card

theorem place_lt {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) : place s i < s.card := by
  apply Finset.card_lt_card
  exact ⟨Finset.filter_subset _ _,fun he => (lt_irrefl i) (Finset.mem_filter.mp (he hi)).2⟩

theorem place_strict {s : Finset ℕ} {i j : ℕ} (hi : i ∈ s) (h : i < j) :
    place s i < place s j := by
  apply Finset.card_lt_card
  refine ⟨fun k hk => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hk).1,(Finset.mem_filter.mp hk).2.trans h⟩,fun he => ?_⟩
  exact (lt_irrefl i) (Finset.mem_filter.mp (he (Finset.mem_filter.mpr ⟨hi,h⟩))).2

theorem place_inj (s : Finset ℕ) : Set.InjOn (place s) s := by
  intro i hi j hj he
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((place_strict hi h).ne he)
  · exact h
  · exact False.elim ((place_strict hj h).ne he.symm)

theorem place_onto (s : Finset ℕ) : s.image (place s) = Finset.range s.card := by
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (place_lt hi)
  · rw [Finset.card_range,Finset.card_image_of_injOn (place_inj _)]

def locate (s : Finset ℕ) (j : ℕ) : ℕ :=
  if h : j < s.card then Classical.choose
    (Finset.mem_image.mp ((place_onto s).symm ▸ Finset.mem_range.mpr h :
      j ∈ s.image (place s))) else 0

theorem locate_spec (s : Finset ℕ) {j : ℕ} (hj : j < s.card) :
    locate s j ∈ s ∧ place s (locate s j) = j := by
  unfold locate
  rw [dif_pos hj]
  exact Classical.choose_spec (Finset.mem_image.mp ((place_onto s).symm ▸ Finset.mem_range.mpr hj :
    j ∈ s.image (place s)))

theorem locate_place {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) : locate s (place s i) = i :=
  place_inj s (locate_spec s (place_lt hi)).1 hi (locate_spec s (place_lt hi)).2

variable {α β : Type} {E : Env α} {n i : α → ℕ} {s : α → Finset ℕ}

structure Select (E : Env α) (n : α → ℕ) (s : α → Finset ℕ) : Prop where
  num : Num E n
  sub : ∀ a j, j ∈ s a → j < n a
  mem : ∀ {β : Type} (M : Env β) (g : β → α), Extends E M g →
    ∀ j, Num M j → (∀ t, j t < n (g t)) → Test M (fun t => j t ∈ s (g t))

theorem Select.card (h : Select E n s) : Num E (fun a => (s a).card) := by
  refine (h.num.rank (fun a j => j ∈ s a) ?_).congr ?_
  · intro M e hj
    exact h.mem M arg e idx hj (fun t => t.property)
  · intro a
    have he : (Finset.range (n a)).filter (fun j => j ∈ s a) = s a := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_range]
      exact and_iff_right_of_imp (h.sub _ _)
    rw [he]

theorem Select.index (h : Select E n s) (hi : Num E i) (hl : ∀ a, i a < (s a).card) :
    Num E (fun a => locate (s a) (i a)) := by
  refine h.num.spec (fun a j => j ∈ s a ∧ place (s a) j = i a)
    (fun a => h.sub _ _ (locate_spec _ (hl a)).1) ?_ ?_
  · intro a j _
    have hx := locate_spec _ (hl a)
    exact ⟨fun ⟨hu,hv⟩ => place_inj _ hu hx.1 (hv.trans hx.2.symm), fun e => e.symm ▸ hx⟩
  intro M e hj
  have hp : Select M (fun t => n (arg t)) (fun t => (s (arg t)).filter (· < idx t)) := by
    refine ⟨e.num h.num,fun t j hh => h.sub _ _ (Finset.mem_filter.mp hh).1,?_⟩
    intro γ L f ef k hk hu
    exact ((h.mem L _ (e.trans ef) k hk hu).and (hk.lt (ef.num hj))).congr
      (fun t => Finset.mem_filter)
  exact (h.mem M arg e idx hj (fun t => t.property)).and (hp.card.equal (e.num hi))

def fresh {X : Type} (u : ℕ → X) (j : ℕ) : Prop := ¬∃ k < j, u k = u j

/-- 只保留符合谓词且在序列中第一次出现的值的下标。 -/
def uniqueAt {X : Type} (n : ℕ) (u : ℕ → X) (P : X → Prop) :=
  (Finset.range n).filter (fun j => P (u j) ∧ fresh u j)

theorem mem_unique {X : Type} {n : ℕ} {u : ℕ → X} {P : X → Prop} {j : ℕ} :
    j ∈ uniqueAt n u P ↔ j ∈ Finset.range n ∧ P (u j) ∧ fresh u j :=
  Finset.mem_filter

theorem fresh_image {X : Type} [DecidableEq X] (n : ℕ) (u : ℕ → X) (P : X → Prop)
    [DecidablePred P] :
    (uniqueAt n u P).image u = ((Finset.range n).image u).filter P := by
  ext x
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hi,hp,_⟩ := mem_unique.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,hi,rfl⟩,hp⟩
  · intro h
    obtain ⟨hx,hp⟩ := Finset.mem_filter.mp h
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hx
    let t := (Finset.range n).filter (fun j => u j = x)
    have ht : t.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
    obtain ⟨hj,hx⟩ := Finset.mem_filter.mp (t.min'_mem ht)
    refine Finset.mem_image.mpr ⟨_,mem_unique.mpr ⟨hj,hx.symm ▸ hp,?_⟩,hx⟩
    rintro ⟨k,hk,hke⟩
    exact (not_le.mpr hk) (t.min'_le k (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (hk.trans (Finset.mem_range.mp hj)),hke.trans hx⟩))

theorem fresh_card {X : Type} [DecidableEq X] (n : ℕ) (u : ℕ → X) (P : X → Prop)
    [DecidablePred P] :
    (uniqueAt n u P).card = (((Finset.range n).image u).filter P).card := by
  rw [← fresh_image]
  symm
  apply Finset.card_image_of_injOn
  intro i hi j hj he
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((mem_unique.mp hj).2.2 ⟨i,h,he⟩)
  · exact h
  · exact False.elim ((mem_unique.mp hi).2.2 ⟨j,h,he.symm⟩)

theorem Num.distinct {X : Type} (hn : Num E n) (u : α → ℕ → X) (P : α → X → Prop)
    (hp : ∀ {β : Type} (M : Env β) (g : β → α), Extends E M g →
      ∀ j, Num M j → (∀ t, j t < n (g t)) → Test M (fun t => P (g t) (u (g t) (j t))))
    (he : ∀ {β : Type} (M : Env β) (g : β → α), Extends E M g →
      ∀ j k, Num M j → Num M k → (∀ t, j t < n (g t)) → (∀ t, k t < n (g t)) →
      Test M (fun t => u (g t) (k t) = u (g t) (j t))) :
    Select E n (fun a => uniqueAt (n a) (u a) (P a)) := by
  refine ⟨hn,fun a j h => Finset.mem_range.mp (Finset.mem_filter.mp h).1,?_⟩
  intro β M g e j hj hl
  have ht : Test M (fun t => ∃ k < j t, u (g t) k = u (g t) (j t)) := by
    refine hj.some _ ?_
    intro L f hk
    exact he L _ (e.trans f) (fun s => j (arg s)) idx (f.num hj) hk
      (fun s => hl _) (fun s => lt_trans s.property (hl _))
  exact ((hp M g e j hj hl).and ht.not).congr
    (fun t => by rw [mem_unique,Finset.mem_range,and_iff_right (hl t)]; rfl)

end
end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack
open Polynomial Grid
noncomputable section
open scoped Classical

structure Bag where
  n : ℕ
  atN : ℕ → Point

namespace Bag

def values (x : Bag) := (Finset.range x.n).image x.atN
def code (x : Bag) := tab (fun i => ptCode (x.atN i)) x.n

def prune (x : Bag) (a : Domain) (k : ℕ) : Bag :=
  let s := uniqueAt x.n x.atN (Grid.test a.val k)
  ⟨s.card, fun j => x.atN (locate s j)⟩

theorem prune_values (x : Bag) (a : Domain) (k : ℕ) :
    (x.prune a k).values = x.values.filter (Grid.test a.val k) := by
  unfold values
  rw [← fresh_image]
  let s := uniqueAt x.n x.atN (Grid.test a.val k)
  change (Finset.range s.card).image (fun j => x.atN (locate s j)) = s.image x.atN
  ext b
  constructor
  · intro hb
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨_,(locate_spec s (Finset.mem_range.mp hj)).1,rfl⟩
  · intro hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨place s i,Finset.mem_range.mpr (place_lt hi),
      congrArg x.atN (locate_place hi)⟩

theorem prune_card (x : Bag) (a : Domain) (k : ℕ) :
    (x.prune a k).n = (x.prune a k).values.card := by
  rw [prune_values]
  exact fresh_card ..

def child (p : Point) (j : ℕ) : Point :=
  (p.1+p.1-3+((j%49/7:ℕ):ℤ),p.2+p.2-3+((j%7:ℕ):ℤ))

def expand (x : Bag) : Bag := ⟨x.n*49,fun j => child (x.atN (j/49)) j⟩

theorem expand_values (x : Bag) :
    x.expand.values = x.values.biUnion children := by
  ext b
  rw [values,Finset.mem_image,Finset.mem_biUnion]
  constructor
  · rintro ⟨j,hj,rfl⟩
    have h : j < x.n*49 := Finset.mem_range.mp hj
    refine ⟨x.atN (j/49),Finset.mem_image.mpr ⟨j/49, Finset.mem_range.mpr (by omega),rfl⟩,?_⟩
    simp only [expand,child,children,box,Finset.mem_product,Finset.mem_Icc,
      Prod.fst_add,Prod.snd_add,Nat.cast_ofNat]
    omega
  · rintro ⟨p,hp,hb⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    replace hi := Finset.mem_range.mp hi
    simp only [children,box,Finset.mem_product,Finset.mem_Icc,Prod.fst_add,Prod.snd_add,
      Nat.cast_ofNat] at hb
    let u := (b.1-((x.atN i).1+(x.atN i).1-3)).toNat
    let v := (b.2-((x.atN i).2+(x.atN i).2-3)).toNat
    have hu : u < 7 := by unfold u; omega
    have hv : v < 7 := by unfold v; omega
    let j := i*49+u*7+v
    have hj : j/49 = i := by unfold j; omega
    have hj' : j%49/7 = u := by unfold j; omega
    have hj'' : j%7 = v := by unfold j; omega
    refine ⟨j,Finset.mem_range.mpr (show j < x.n*49 by unfold j; omega),?_⟩
    simp only [expand,child,hj,hj',hj'']
    apply Prod.ext <;> simp only [u,v] <;> omega

def origin : Bag := ⟨1,fun _ => (0,0)⟩
def level (a : Domain) : ℕ → Bag
  | 0 => origin.prune a 0
  | k+1 => (level a k).expand.prune a (k+1)

theorem level_values (a : Domain) (k : ℕ) : (level a k).values = integerCells a.val k := by
  induction k with
  | zero =>
    rw [level,prune_values,integerCells]
    have h : origin.values = {0} := by
      simp [origin,values,Finset.range_one]
    rw [h]
  | succ k ih => rw [level,prune_values,expand_values,ih,integerCells]

theorem level_card (a : Domain) (k : ℕ) :
    (level a k).n ≤ maxCells a.val.natDegree := by
  have he : (level a k).n = (level a k).values.card := by
    cases k <;> rw [level,prune_card]
  rw [he,level_values,integerCells_eq a.property.1]
  exact (all_levels a.property.1 k).1

theorem level_len (a : Domain) (k : ℕ) :
    (level a k).code.length ≤ tabBits (maxCells a.val.natDegree) (3*(k+2)+7) := by
  refine le_trans (tab_max (b := 3*(k+2)+7) ?_) (Nat.mul_le_mul_right _ (level_card a k))
  intro j hj
  have hm : (level a k).atN j ∈ (level a k).values :=
    Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
  rw [level_values] at hm
  obtain ⟨hu,hv⟩ := index_bound _ _ _ hm
  have hn : (0:ℤ) ≤ 2^k := by positivity
  apply pt_bound <;> rw [pow_add] <;> norm_num <;> omega

end Bag

variable {α β : Type} {E : Env α} {M : Env β} {g : β → α}
    {r : α → Domain} {x : α → Bag} {j k : α → ℕ}

def BagGet (E : Env α) (x : α → Bag) := Get E (fun a => (x a).code)

theorem Extends.bag (e : Extends E M g) (h : BagGet E x) :
    BagGet M (fun t => x (g t)) := e h

theorem BagGet.size (h : BagGet E x) : Num E (fun a => (x a).n) :=
  Get.tabCount (u := fun a i => ptCode ((x a).atN i)) h

theorem BagGet.point (h : BagGet E x) (hj : Num E j) (hl : ∀ a, j a < (x a).n) :
    PointGet E (fun a => (x a).atN (j a)) :=
  Get.fetch (u := fun a i => ptCode ((x a).atN i)) h hj hl h.size

theorem BagGet.expand (h : BagGet E x) : BagGet E (fun a => (x a).expand) := by
  refine (h.size.mul (Num.const E 49)).tabulate
    (fun a i => ptCode ((x a).expand.atN i)) ?_
  intro M e hi
  have hp := (e.bag h).point (hi.div (Num.const M 49)) (fun s => by
    have : idx s < (x (arg s)).n * 49 := s.property
    omega)
  have hu := ((hi.mod (Num.const M 49)).div (Num.const M 7)).bin.zed
  have hv := (hi.mod (Num.const M 7)).bin.zed
  exact (((hp.fst.add hp.fst).sub (Zed.const M 3)).add hu).pairing
    (((hp.snd.add hp.snd).sub (Zed.const M 3)).add hv)

theorem BagGet.prune (h : BagGet E x) (hr : Extends initialEnv E r) (hk : Num E k) :
    BagGet E (fun a => (x a).prune (r a) (k a)) := by
  let s (a : α) := uniqueAt (x a).n (x a).atN (Grid.test (r a).val (k a))
  have hs : Select E (fun a => (x a).n) s := by
    refine h.size.distinct (fun a => (x a).atN) (fun a => Grid.test (r a).val (k a)) ?_ ?_
    · intro β M g e j hj hl
      exact (hr.trans e).detect ((e.bag h).point hj hl) (e.num hk)
    · intro β M g e j i hj hi hl hu
      exact ((e.bag h).point hi hu).equal ((e.bag h).point hj hl)
  refine hs.card.tabulate (fun a i => ptCode ((x a).atN (locate (s a) i))) ?_
  intro M e hi
  have hc : Select M (fun t => (x (arg t)).n) (fun t => s (arg t)) :=
    ⟨e.num h.size,fun t => hs.sub _,fun L f ef => hs.mem L _ (e.trans ef)⟩
  exact (e.bag h).point (hc.index hi (fun t => t.property))
    (fun t => hs.sub _ _ (locate_spec _ t.property).1)

theorem Extends.level (h : Extends initialEnv E r) (hk : Num E k) :
    BagGet E (fun a => Bag.level (r a) (k a)) := by
  have h0 : BagGet E (fun _ => Bag.origin) := Get.const E _
  refine hk.indexed (fun a i => (Bag.level (r a) i).code)
    (h0.prune h (Num.const E 0)) ?_ ?_
  · have hm := (h.num source_degree).maxCells
    have hb := (Num.const E 3).mul (hk.add (Num.const E 2))
    refine ((hm.tb (hb.add (Num.const E 7))).bound.pull arg).mono ?_
    intro t
    refine (Bag.level_len (r (arg t)) (idx t)).trans (Nat.mul_le_mul_left _ ?_)
    have : idx t < k (arg t) := t.property
    omega
  · intro M e hi ht
    have hx : BagGet M (fun t => Bag.level (r (arg t)) (idx t)) := ht
    exact hx.expand.prune (h.trans e) hi.up

end
end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack
open Polynomial Grid Relations Reduction
noncomputable section
open scoped Classical

def passes (a : Domain) (p : Point) :=
  Relations.passed a.val.natDegree (inputSize a) (powers a.val p) (vectors a.val p)

theorem passes_nz (a : Domain) (p : Point) (h : p ∈ locations a.val) :
    (passes a p).Nonempty := by
  obtain ⟨z,hz,ha⟩ := samples_valid a.property.1 p h
  exact passed_nonempty a.property.1 hz ha (stage a.property.1 _ h)

def winner (a : Domain) (p : Point) (h : p ∈ locations a.val) :=
  (passes a p).min' (passes_nz a p h)

theorem winner_le (a : Domain) (p : Point) (h : p ∈ locations a.val) :
    winner a p h ≤ a.val.natDegree :=
  Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp
    ((passes a p).min'_mem (passes_nz a p h))).1)

def picked (a : Domain) (p : Point) (h : p ∈ locations a.val) :=
  (basis a.val p (winner a p h) (winner_le a p h)).row 0

theorem picked_eq (a : Domain) (p : Point) (h : p ∈ locations a.val) :
    picked a p h = result a.property.1 (stage a.property.1) ⟨p,h⟩ := by
  change picked a p h = vectors a.val p (winner a p h)
  rw [vectors,dif_pos (winner_le a p h)]
  rfl

variable {α β : Type} {E : Env α} {M : Env β} {g : β → α}
    {r : α → Domain} {p : α → Point} {d n : α → ℕ}

theorem Extends.winner (h : Extends initialEnv E r) (hb : PointGet E p)
    (hp : ∀ a, p a ∈ locations (r a).val) :
    Num E (fun a => Stack.winner (r a) (p a) (hp a)) := by
  refine (h.num source_degree.up).first (fun a i => i ∈ passes (r a) (p a))
    (fun a => (winner_le ..).trans (Nat.le_succ _)) ?_ ?_
  · intro a j _ hj
    exact ⟨fun hj' => le_antisymm hj (Finset.min'_le _ _ hj'),
      fun he => he.symm ▸ (passes _ _).min'_mem (passes_nz _ _ (hp a))⟩
  · intro M e hi
    exact (h.trans e).passed (e.point hb) (fun s => hp _) hi (fun s => s.property)

structure PGet (E : Env α) (f : α → ℤ[X]) (n : α → ℕ) : Prop where
  dim : Num E n
  nz : ∀ a, f a ≠ 0
  le : ∀ a, (f a).natDegree ≤ n a
  coeff : ∀ {β : Type} (M : Env β) (g : β → α), Extends E M g →
    ∀ i, Num M i → Zed M (fun t => (f (g t)).coeff (i t))

theorem Extends.picked (h : Extends initialEnv E r) (hb : PointGet E p)
    (hp : ∀ a, p a ∈ locations (r a).val) :
    PGet E (fun a => Stack.picked (r a) (p a) (hp a)) (fun a => (r a).val.natDegree) := by
  let d (a : α) := Stack.winner (r a) (p a) (hp a)
  have hd : Num E d := h.winner hb hp
  have H := start_basis h hb hp hd (fun a => winner_le _ _ (hp a))
  refine ⟨h.num source_degree, fun a => Frame.first_ne_zero _,
    fun a => (Frame.degree _ _).trans (winner_le _ _ (hp a)),?_⟩
  intro β M g e i hi
  apply (hi.lt (e.num hd.up)).split
  · let S := {s : β // i s < d (g s)+1}
    have f := Extends.reindex M (fun s : S => s.val)
    exact ((e.trans f).mat H).coeff (fun _ => 0) (fun s => ⟨i s.val,s.property⟩)
      (Num.const _ 0) (f.num hi)
  · refine (Zed.const _ 0).eq ?_
    intro s
    have hu : d (g s.val) < i s.val := Nat.lt_of_succ_le (not_lt.mp s.property)
    have hz : (Stack.picked (r (g s.val)) (p (g s.val)) (hp (g s.val))).natDegree ≤
        d (g s.val) := Frame.degree _ _
    dsimp only
    rw [coeff_eq_zero_of_natDegree_lt (hz.trans_lt hu)]

variable {u v : α → ℤ[X]}

theorem PGet.lead (h : PGet E u n) : Zed E (fun a => (u a).leadingCoeff) := by
  have hd : Num E (fun a => n a-(u a).natDegree) := by
    refine h.dim.up.first (fun a j => (u a).coeff (n a-j) ≠ 0)
      (fun a => (Nat.sub_le ..).trans (Nat.le_succ _)) ?_ ?_
    · intro a j hj hl
      have := h.le a
      constructor
      · intro hu
        by_contra hn
        exact hu (coeff_eq_zero_of_natDegree_lt (by omega))
      · intro he
        rw [show n a-j = (u a).natDegree by omega]
        exact mt leadingCoeff_eq_zero.mp (h.nz a)
    · intro M e hi
      exact ((h.coeff M arg e _ ((e.num h.dim).sub hi)).equal (Zed.const _ 0)).not
  have ht : Num E (fun a => (u a).natDegree) :=
    (h.dim.sub hd).congr fun a => (Nat.sub_sub_self (h.le a)).symm
  exact h.coeff E id (Extends.id E) _ ht

theorem label_coeff {u : ℤ[X]} (h : u ≠ 0) (j : ℕ) :
    (label u).coeff j = (u.coeff j : ℚ) / u.leadingCoeff := by
  have hi : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hm := (Polynomial.map_ne_zero_iff hi).mpr h
  rw [label,normalize_apply,coe_normUnit_of_ne_zero hm,coeff_mul_C,coeff_map,
    leadingCoeff_map_of_injective hi,div_eq_mul_inv]
  rfl

theorem label_iff {u v : ℤ[X]} {n : ℕ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : u.natDegree ≤ n) (g : v.natDegree ≤ n) :
    label u = label v ↔ ∀ i < n+1, u.coeff i * v.leadingCoeff = v.coeff i * u.leadingCoeff := by
  have ha : (u.leadingCoeff:ℚ) ≠ 0 := by exact_mod_cast (mt leadingCoeff_eq_zero.mp hu)
  have hb : (v.leadingCoeff:ℚ) ≠ 0 := by exact_mod_cast (mt leadingCoeff_eq_zero.mp hv)
  have he (i : ℕ) : (label u).coeff i = (label v).coeff i ↔
      u.coeff i * v.leadingCoeff = v.coeff i * u.leadingCoeff := by
    rw [label_coeff hu,label_coeff hv,div_eq_div_iff ha hb]
    norm_cast
  constructor
  · intro eq i _
    exact (he i).mp (congrArg (fun f : ℚ[X] => f.coeff i) eq)
  · intro hi
    apply Polynomial.ext
    intro i
    apply (he i).mpr
    by_cases hl : i < n+1
    · exact hi i hl
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < i),
        coeff_eq_zero_of_natDegree_lt (by omega : v.natDegree < i),zero_mul,zero_mul]

theorem PGet.same (h : PGet E u n) (k : PGet E v n) :
    Test E (fun a => label (u a) = label (v a)) := by
  refine (h.dim.up.all (fun a i => (u a).coeff i * (v a).leadingCoeff =
    (v a).coeff i * (u a).leadingCoeff) ?_).congr
    (fun a => label_iff (h.nz a) (k.nz a) (h.le a) (k.le a))
  intro M e hi
  exact ((h.coeff M arg e _ hi).mul (e.zed k.lead)).equal
    ((k.coeff M arg e _ hi).mul (e.zed h.lead))

end
end OMA.S_mo_188253.Stack

namespace OMA.S_mo_188253.Stack
open Polynomial Grid Relations
noncomputable section
open scoped Classical

def finalBag (a : Domain) := Bag.level a (rounds (inputSize a))

theorem final_values (a : Domain) : (finalBag a).values = locations a.val := by
  rw [finalBag,Bag.level_values,integerCells_eq a.property.1]
  rfl

theorem final_get : BagGet initialEnv finalBag :=
  (Extends.id initialEnv).level source_length.rounds

theorem final_mem (a : Domain) {i : ℕ} (hi : i < (finalBag a).n) :
    (finalBag a).atN i ∈ locations a.val := by
  rw [← final_values]
  exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩

def finalLabel (a : Domain) (i : ℕ) : ℚ[X] :=
  if h : i < (finalBag a).n then label (picked a _ (final_mem a h)) else 0

theorem final_labels (a : Domain) :
    (Finset.range (finalBag a).n).image (finalLabel a) = labels a.val a.property.1 := by
  ext z
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have h := Finset.mem_range.mp hi
    refine Finset.mem_image.mpr ⟨⟨_,final_mem a h⟩,Finset.mem_univ _,?_⟩
    rw [finalLabel,dif_pos h,picked_eq]
  · intro h
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp h
    have hb : b.val ∈ (finalBag a).values := by
      rw [final_values]
      exact b.property
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hb
    refine Finset.mem_image.mpr ⟨i,hi,?_⟩
    have h := Finset.mem_range.mp hi
    have eq : (⟨(finalBag a).atN i,final_mem a h⟩ : ↥(locations a.val)) = b := Subtype.ext he
    rw [finalLabel,dif_pos h,picked_eq,eq]

theorem algorithm : Num initialEnv answer := by
  refine (final_get.size.distinct finalLabel (fun _ _ => True) ?_ ?_).card.congr ?_
  · intro β M g e j hj hl
    exact Test.const _ True
  · intro β M g e j k hj hk hl hu
    have h1 := e.picked ((e.bag final_get).point hj hl) (fun s => final_mem _ (hl s))
    have h2 := e.picked ((e.bag final_get).point hk hu) (fun s => final_mem _ (hu s))
    exact (h2.same h1).congr (fun s => by rw [finalLabel,dif_pos (hu s),finalLabel,dif_pos (hl s)])
  · intro a
    rw [fresh_card,final_labels]
    simp [answer]

end
end OMA.S_mo_188253.Stack

theorem OMA.solution : type_of% @OMA.S_mo_188253.main :=
  OMA.S_mo_188253.Stack.main_of_algorithm OMA.S_mo_188253.Stack.algorithm
