import OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2
def mg (n : ℕ) (F : List Bool) (i j : ℕ) : Bool := F.getD (i * n + j) false

def warsh (n : ℕ) (F : List Bool) : List Bool :=
  (List.range n).foldl
    (fun R k => (List.range n).flatMap fun i => (List.range n).map fun j =>
      mg n R i j || (mg n R i k && mg n R k j))
    ((List.range n).flatMap fun i => (List.range n).map fun j => decide (i = j) || mg n F i j)

def reachW (n : ℕ) (F : List Bool) (w : ℕ) : List Bool :=
  warsh n ((List.range n).flatMap fun i => (List.range n).map fun j =>
    (!decide (i = w) && !decide (j = w)) && mg n F i j)

def badPairs (n : ℕ) (F : List Bool) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun w => (List.range n).flatMap fun u =>
    if !decide (u = w) && (List.range n).any (fun v => !decide (v = w) && !mg n (reachW n F w) u v)
    then [(w, u)] else []

def matGet (n : ℕ) (flat : List Bool) (i j : ℕ) : Bool :=
  flat[i * n + j]?.getD false

lemma mg_eq (n : ℕ) (F : List Bool) (i j : ℕ) : mg n F i j = matGet n F i j := by
  simp [mg, matGet, List.getD_eq_getElem?_getD]
def flatOf {l r : ℕ} (A : Fin l → Fin r → Bool) : List Bool :=
  (List.ofFn fun i : Fin l => List.ofFn (A i)).flatten

lemma flatten_ofFn_getElem? {α : Type*} {m n : ℕ} (f : Fin m → List α)
    (hlen : ∀ i, (f i).length = n) (i : Fin m) (j : Fin n) :
    (List.ofFn f).flatten[i.1 * n + j.1]? = (f i)[j.1]? := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, zero_mul, zero_add]
      rw [List.getElem?_append_left (by rw [hlen 0]; exact j.2)]
    | succ k =>
      simp only [Fin.val_succ]
      have hge : (f 0).length ≤ (k.1 + 1) * n + j.1 := by
        rw [hlen 0]; nlinarith
      rw [List.getElem?_append_right hge, hlen 0]
      have hsub : (k.1 + 1) * n + j.1 - n = k.1 * n + j.1 := by
        have : (k.1 + 1) * n = k.1 * n + n := by ring
        omega
      rw [hsub]
      exact ih (fun t => f t.succ) (fun t => hlen t.succ) k

lemma matGet_flatOf {n : ℕ} (A : Fin n → Fin n → Bool) (i j : Fin n) :
    matGet n (flatOf A) i.1 j.1 = A i j := by
  unfold matGet flatOf
  rw [flatten_ofFn_getElem? (fun r : Fin n => List.ofFn (A r)) (fun r => by simp) i j]
  simp

lemma map_range_eq_ofFn {α : Type*} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.1) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

lemma map_eq_ofFn {α β : Type*} (xs : List α) (f : α → β) :
    xs.map f = List.ofFn (fun i : Fin xs.length => f xs[i.1]) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

lemma flatMap_eq_flatten_map {α β : Type*} (l : List α) (f : α → List β) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, ih]

lemma flatMap_map_eq_flatOf (xs : List ℕ) (f : ℕ → ℕ → Bool) :
    (xs.flatMap fun u => xs.map fun v => f u v) =
      flatOf (fun (a b : Fin xs.length) => f xs[a.1] xs[b.1]) := by
  rw [flatMap_eq_flatten_map]
  unfold flatOf
  congr 1
  rw [map_eq_ofFn]
  congr 1
  funext a
  exact map_eq_ofFn xs (fun v => f xs[a.1] v)

lemma flatMap_map_range_eq_flatOf {n : ℕ} (f : ℕ → ℕ → Bool) :
    ((List.range n).flatMap fun i => (List.range n).map fun j => f i j) =
      flatOf (fun (i j : Fin n) => f i.1 j.1) := by
  rw [flatMap_eq_flatten_map]
  unfold flatOf
  congr 1
  rw [map_range_eq_ofFn]
  congr 1
  funext i
  exact map_range_eq_ofFn n (fun j => f i.1 j)

lemma matGet_flatMap_map_range {n : ℕ} (f : ℕ → ℕ → Bool) {i j : ℕ} (hi : i < n) (hj : j < n) :
    matGet n ((List.range n).flatMap fun r => (List.range n).map fun c => f r c) i j = f i j := by
  rw [flatMap_map_range_eq_flatOf]
  exact matGet_flatOf (fun (r c : Fin n) => f r.1 c.1) ⟨i, hi⟩ ⟨j, hj⟩


variable {n : ℕ} (A : Fin n → Fin n → Bool)

private lemma list_split_first {α : Type*} [DecidableEq α] {x : α} {l : List α} (hx : x ∈ l) :
    ∃ p s : List α, l = p ++ x :: s ∧ x ∉ p := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    by_cases hax : a = x
    · subst hax; exact ⟨[], l, rfl, by simp⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact False.elim (hax rfl)
      · obtain ⟨p, s, rfl, hnot⟩ := ih hx'
        exact ⟨a :: p, s, rfl, by simp [Ne.symm hax, hnot]⟩

private lemma list_split_last {α : Type*} [DecidableEq α] {x : α} {l : List α} (hx : x ∈ l) :
    ∃ p s : List α, l = p ++ x :: s ∧ x ∉ s := by
  have hx' : x ∈ l.reverse := List.mem_reverse.mpr hx
  obtain ⟨p, s, hrev, hnot⟩ := list_split_first hx'
  refine ⟨s.reverse, p.reverse, ?_, by simpa using hnot⟩
  have := congrArg List.reverse hrev
  simpa [List.reverse_append] using this

section W
variable {n : ℕ} (A : Fin n → Fin n → Bool)

def IsCh : Fin n → List (Fin n) → Fin n → Prop
  | i, [], j => A i j = true
  | i, w :: ws, j => A i w = true ∧ IsCh w ws j

lemma isCh_append {i j m : Fin n} {xs ys : List (Fin n)} :
    IsCh A i (xs ++ m :: ys) j ↔ IsCh A i xs m ∧ IsCh A m ys j := by
  induction xs generalizing i with
  | nil => simp [IsCh]
  | cons w ws ih =>
    simp only [List.cons_append, IsCh, ih, and_assoc]

def HW (k : ℕ) (i j : Fin n) : Prop :=
  ∃ mid : List (Fin n), (∀ w ∈ mid, w.1 < k) ∧ IsCh A i mid j

lemma hw_succ {k : ℕ} (hk : k < n) (i j : Fin n) :
    HW A (k + 1) i j ↔
      HW A k i j ∨ (HW A k i ⟨k, hk⟩ ∧ HW A k ⟨k, hk⟩ j) := by
  constructor
  · rintro ⟨mid, hlt, hch⟩
    by_cases hmem : (⟨k, hk⟩ : Fin n) ∈ mid
    · obtain ⟨p₁, s₁, h1, hnot₁⟩ := list_split_first hmem
      obtain ⟨p₂, s₂, h2, hnot₂⟩ := list_split_last hmem
      have hch1 := (isCh_append A).mp (h1 ▸ hch)
      have hch2 := (isCh_append A).mp (h2 ▸ hch)
      right
      refine ⟨⟨p₁, fun w hw => ?_, hch1.1⟩, ⟨s₂, fun w hw => ?_, hch2.2⟩⟩
      · have hw_mid : w ∈ mid := by rw [h1]; exact List.mem_append_left _ hw
        have hltw := hlt w hw_mid
        have hne : w.1 ≠ k := fun heq => by
          have hwk : w = ⟨k, hk⟩ := Fin.ext heq
          exact hnot₁ (hwk ▸ hw)
        omega
      · have hw_mid : w ∈ mid := by rw [h2]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hw)
        have hltw := hlt w hw_mid
        have hne : w.1 ≠ k := fun heq => by
          have hwk : w = ⟨k, hk⟩ := Fin.ext heq
          exact hnot₂ (hwk ▸ hw)
        omega
    · left
      refine ⟨mid, fun w hw => ?_, hch⟩
      have hltw := hlt w hw
      have hne : w.1 ≠ k := fun heq => by
        have hwk : w = ⟨k, hk⟩ := Fin.ext heq
        exact hmem (hwk ▸ hw)
      omega
  · rintro (⟨mid, hlt, hch⟩ | ⟨⟨m₁, hlt₁, hch₁⟩, ⟨m₂, hlt₂, hch₂⟩⟩)
    · exact ⟨mid, fun w hw => by have := hlt w hw; omega, hch⟩
    · refine ⟨m₁ ++ ⟨k, hk⟩ :: m₂, ?_, (isCh_append A).mpr ⟨hch₁, hch₂⟩⟩
      intro w hw
      rcases List.mem_append.mp hw with hw₁ | hw₂
      · have := hlt₁ w hw₁; omega
      · rcases List.mem_cons.mp hw₂ with rfl | hw₂'
        · exact Nat.lt_succ_self k
        · have := hlt₂ w hw₂'; omega

lemma hw_iff (i j : Fin n) :
    (i = j ∨ HW A n i j) ↔ Relation.ReflTransGen (fun a b => A a b = true) i j := by
  constructor
  · rintro (rfl | ⟨mid, -, hch⟩)
    · exact Relation.ReflTransGen.refl
    · induction mid generalizing i with
      | nil => exact Relation.ReflTransGen.single hch
      | cons w ws ih =>
        exact Relation.ReflTransGen.head hch.1 (ih w hch.2)
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Or.inl rfl
    | head hab hbj ih =>
      rename_i a b
      right
      rcases ih with rfl | ⟨mid, -, hch⟩
      · exact ⟨[], by simp, hab⟩
      · exact ⟨b :: mid, fun w _ => w.2, hab, hch⟩

end W

lemma warsh_spec (n : ℕ) (F : List Bool) (i j : Fin n) :
    mg n (warsh n F) i.1 j.1 = true ↔
      Relation.ReflTransGen (fun a b : Fin n => mg n F a.1 b.1 = true) i j := by
  let A : Fin n → Fin n → Bool := fun a b => mg n F a.1 b.1
  rw [← hw_iff A i j]
  have hinv : ∀ k ≤ n, ∀ i j : Fin n,
      mg n ((List.range k).foldl
        (fun R k => (List.range n).flatMap fun i => (List.range n).map fun j =>
          mg n R i j || (mg n R i k && mg n R k j))
        ((List.range n).flatMap fun i => (List.range n).map fun j => decide (i = j) || mg n F i j))
        i.1 j.1 = true ↔ (i = j ∨ HW A k i j) := by
    intro k hk
    induction k with
    | zero =>
      intro i j
      simp only [List.range_zero, List.foldl_nil]
      rw [mg_eq, matGet_flatMap_map_range _ i.2 j.2]
      constructor
      · intro h
        rcases Bool.or_eq_true _ _ |>.mp h with h | h
        · exact Or.inl (Fin.ext (of_decide_eq_true h))
        · exact Or.inr ⟨[], fun _ hm => by simp at hm, h⟩
      · rintro (rfl | ⟨mid, hlt, hch⟩)
        · simp
        · cases mid with
          | nil => simp [IsCh, A] at hch; simp [hch]
          | cons w _ => have := hlt w (List.mem_cons_self ..); omega
    | succ k ih =>
      intro i j
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega)
      rw [mg_eq, matGet_flatMap_map_range _ i.2 j.2]
      rw [Bool.or_eq_true, Bool.and_eq_true, hw_succ A (by omega) i j]
      rw [hprev i j, hprev i ⟨k, by omega⟩, hprev ⟨k, by omega⟩ j]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact Or.inl (h1.trans h2)
          · subst h1; exact Or.inr (Or.inl h2)
          · subst h2; exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · rintro (h | h | ⟨h1, h2⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨Or.inr h1, Or.inr h2⟩
  exact hinv n le_rfl i j

lemma reachW_spec (n : ℕ) (F : List Bool) (w u v : Fin n) :
    mg n (reachW n F w.1) u.1 v.1 = true ↔
      Relation.ReflTransGen (fun a b : Fin n => a ≠ w ∧ b ≠ w ∧ mg n F a.1 b.1 = true) u v := by
  unfold reachW
  rw [warsh_spec]
  have : (fun a b : Fin n => mg n ((List.range n).flatMap fun i => (List.range n).map fun j =>
      (!decide (i = w.1) && !decide (j = w.1)) && mg n F i j) a.1 b.1 = true) =
      (fun a b : Fin n => a ≠ w ∧ b ≠ w ∧ mg n F a.1 b.1 = true) := by
    funext a b
    rw [mg_eq, matGet_flatMap_map_range _ a.2 b.2]
    simp [Fin.ext_iff, and_assoc]
  rw [this]

lemma badPairs_nil_iff (n : ℕ) (F : List Bool) :
    badPairs n F = [] ↔ ∀ w u v : Fin n, u ≠ w → v ≠ w →
      Relation.ReflTransGen (fun a b : Fin n => a ≠ w ∧ b ≠ w ∧ mg n F a.1 b.1 = true) u v := by
  unfold badPairs
  rw [List.flatMap_eq_nil_iff]
  constructor
  · intro h w u v huw hvw
    by_contra hc
    have h1 := h w.1 (List.mem_range.mpr w.2)
    rw [List.flatMap_eq_nil_iff] at h1
    have h2 := h1 u.1 (List.mem_range.mpr u.2)
    have hr : mg n (reachW n F w.1) u.1 v.1 = false := by
      cases hh : mg n (reachW n F w.1) u.1 v.1
      · rfl
      · exact absurd ((reachW_spec n F w u v).mp hh) hc
    have hcond : (!decide (u.1 = w.1) && (List.range n).any (fun v' =>
        !decide (v' = w.1) && !mg n (reachW n F w.1) u.1 v')) = true := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true,
        List.mem_range]
      exact ⟨fun e => huw (Fin.ext e), v.1, v.2, fun e => hvw (Fin.ext e), by simp [hr]⟩
    rw [if_pos hcond] at h2
    simp at h2
  · intro h w hw
    rw [List.flatMap_eq_nil_iff]
    intro u hu
    rw [List.mem_range] at hw hu
    rw [if_neg]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true,
      List.mem_range, not_and, not_exists]
    intro huw v hv hvw
    have := (reachW_spec n F ⟨w, hw⟩ ⟨u, hu⟩ ⟨v, hv⟩).mpr (h ⟨w, hw⟩ ⟨u, hu⟩ ⟨v, hv⟩
      (fun e => huw (congrArg Fin.val e)) (fun e => hvw (congrArg Fin.val e)))
    simp [this]

lemma mem_badPairs (n : ℕ) (F : List Bool) (w u : ℕ) (h : (w, u) ∈ badPairs n F) :
    w < n ∧ u < n ∧ u ≠ w ∧ ∃ v, v < n ∧ v ≠ w ∧ mg n (reachW n F w) u v = false := by
  unfold badPairs at h
  simp only [List.mem_flatMap, List.mem_range] at h
  obtain ⟨w', hw', u', hu', hm⟩ := h
  split_ifs at hm with hc
  · simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true,
      List.mem_range] at hc
    obtain ⟨huw, v, hv, hvw, hm⟩ := hc
    exact ⟨hw', hu', huw, v, hv, hvw, by simpa using hm⟩
  · simp at hm
lemma mem_filter_range (n : ℕ) (p : ℕ → Bool) {i : ℕ} :
    i ∈ (List.range n).filter p ↔ i < n ∧ p i = true := by simp

lemma filter_range_nodup (n : ℕ) (p : ℕ → Bool) : ((List.range n).filter p).Nodup :=
  List.nodup_range.filter _

def fEquiv (n : ℕ) (p : ℕ → Bool) :
    Fin ((List.range n).filter p).length ≃ {i : Fin n // p i.1 = true} where
  toFun a := ⟨⟨((List.range n).filter p)[a.1],
      ((mem_filter_range n p).mp (List.getElem_mem a.2)).1⟩,
    ((mem_filter_range n p).mp (List.getElem_mem a.2)).2⟩
  invFun i := ⟨((List.range n).filter p).idxOf i.1.1,
    List.idxOf_lt_length_iff.mpr ((mem_filter_range n p).mpr ⟨i.1.2, i.2⟩)⟩
  left_inv a := by
    apply Fin.ext
    exact (filter_range_nodup n p).idxOf_getElem a.1 a.2
  right_inv i := by
    apply Subtype.ext; apply Fin.ext
    exact List.getElem_idxOf _

lemma fEquiv_apply (n : ℕ) (p : ℕ → Bool) (a : Fin ((List.range n).filter p).length) :
    (fEquiv n p a).1.1 = ((List.range n).filter p)[a.1] := rfl

lemma idxOf_filter_range (p : ℕ → Bool) (n w : ℕ) (hw : w < n) (hp : p w = true) :
    ((List.range n).filter p).idxOf w =
      (((List.range n).filter p).filter (fun i => decide (i < w))).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.filter_append]
    rcases Nat.lt_or_ge w n with h | h
    · have hmem : w ∈ (List.range n).filter p := (mem_filter_range n p).mpr ⟨h, hp⟩
      rw [List.idxOf_append_of_mem hmem, List.filter_append, List.length_append, ih h]
      have : ([n].filter p).filter (fun i => decide (i < w)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        simp only [List.mem_filter, List.mem_singleton] at hx
        simp [hx.1]; omega
      rw [this]; rfl
    · have hwn : w = n := by omega
      subst hwn
      have hnot : w ∉ (List.range w).filter p := by simp
      rw [List.idxOf_append_of_notMem hnot]
      simp only [hp, List.filter_cons_of_pos, List.filter_nil]
      rw [List.filter_append]
      have h1 : ((List.range w).filter p).filter (fun i => decide (i < w)) = (List.range w).filter p := by
        apply List.filter_eq_self.mpr
        intro x hx
        simp only [List.mem_filter, List.mem_range] at hx
        simpa using hx.1
      rw [h1]
      simp
def inXl (n : ℕ) (F : List Bool) (w u : ℕ) : List Bool :=
  (List.range n).map fun i => !decide (i = w) && mg n (reachW n F w) u i

lemma inXl_getD (n : ℕ) (F : List Bool) (w u i : ℕ) (hi : i < n) :
    (inXl n F w u).getD i false = (!decide (i = w) && mg n (reachW n F w) u i) := by
  simp [inXl, List.getD_eq_getElem?_getD, hi]

lemma inXl_length (n : ℕ) (F : List Bool) (w u : ℕ) : (inXl n F w u).length = n := by
  simp [inXl]

/-- The reach set of `u` in the digraph minus `w` is closed under out-edges that avoid `w`. -/
lemma inX_closed (n : ℕ) (F : List Bool) (w u x y : Fin n)
    (hx : (inXl n F w.1 u.1).getD x.1 false = true) (hy : y ≠ w)
    (hy' : (inXl n F w.1 u.1).getD y.1 false = false) : mg n F x.1 y.1 = false := by
  rw [inXl_getD n F w u x x.2] at hx
  rw [inXl_getD n F w u y y.2] at hy'
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hx
  have hxw : x ≠ w := fun e => hx.1 (congrArg Fin.val e)
  have hyw : y.1 ≠ w.1 := fun e => hy (Fin.ext e)
  have hr := (reachW_spec n F w u x).mp hx.2
  by_contra hxy
  have hxy' : mg n F x.1 y.1 = true := by simpa using hxy
  have hr' := hr.tail ⟨hxw, hy, hxy'⟩
  have := (reachW_spec n F w u y).mpr hr'
  simp [hyw, this] at hy'

lemma inX_w (n : ℕ) (F : List Bool) (w u : Fin n) : (inXl n F w.1 u.1).getD w.1 false = false := by
  rw [inXl_getD n F w u w w.2]; simp

lemma mg_flatMap_list (xs : List ℕ) (f : ℕ → ℕ → Bool) (a b : ℕ) (ha : a < xs.length)
    (hb : b < xs.length) :
    mg xs.length (xs.flatMap fun u => xs.map fun v => f u v) a b = f xs[a] xs[b] := by
  rw [mg_eq, flatMap_map_eq_flatOf]
  exact matGet_flatOf (fun (a b : Fin xs.length) => f xs[a.1] xs[b.1]) ⟨a, ha⟩ ⟨b, hb⟩

def side1 (n : ℕ) (X : List Bool) (w : ℕ) : List ℕ :=
  (List.range n).filter fun i => X.getD i false || decide (i = w)

def side2 (n : ℕ) (X : List Bool) (w : ℕ) : List ℕ :=
  (List.range n).filter fun i => decide (i = w) || !X.getD i false

def mat1 (n : ℕ) (F X : List Bool) (w : ℕ) : List Bool :=
  (side1 n X w).flatMap fun a => (side1 n X w).map fun b =>
    if decide (a = w) then (List.range n).any (fun i => !X.getD i false && mg n F i b) else mg n F a b

def mat2 (n : ℕ) (F X : List Bool) (w : ℕ) : List Bool :=
  (side2 n X w).flatMap fun a => (side2 n X w).map fun b =>
    if decide (b = w) then (List.range n).any (fun j => (X.getD j false || decide (j = w)) && mg n F a j)
    else mg n F a b

lemma mg_mat1 (n : ℕ) (F X : List Bool) (w a b : ℕ) (ha : a < (side1 n X w).length)
    (hb : b < (side1 n X w).length) :
    mg (side1 n X w).length (mat1 n F X w) a b =
      (if decide ((side1 n X w)[a] = w) then (List.range n).any (fun i => !X.getD i false &&
        mg n F i (side1 n X w)[b]) else mg n F (side1 n X w)[a] (side1 n X w)[b]) :=
  mg_flatMap_list _ _ a b ha hb

lemma mg_mat2 (n : ℕ) (F X : List Bool) (w a b : ℕ) (ha : a < (side2 n X w).length)
    (hb : b < (side2 n X w).length) :
    mg (side2 n X w).length (mat2 n F X w) a b =
      (if decide ((side2 n X w)[b] = w) then (List.range n).any (fun j =>
        (X.getD j false || decide (j = w)) && mg n F (side2 n X w)[a] j)
      else mg n F (side2 n X w)[a] (side2 n X w)[b]) :=
  mg_flatMap_list _ _ a b ha hb

/-- Child sizes: `|side1| + |side2| = n + 1`, both at least 2, both at most `n - 1`. -/
lemma side_w_mem1 (n : ℕ) (X : List Bool) (w : ℕ) (hw : w < n) : w ∈ side1 n X w := by
  simp [side1, hw]

lemma side_w_mem2 (n : ℕ) (X : List Bool) (w : ℕ) (hw : w < n) : w ∈ side2 n X w := by
  simp [side2, hw]

section SplitNode
variable (n : ℕ) (F : List Bool) (w u : Fin n)

abbrev Xs : List Bool := inXl n F w.1 u.1
abbrev inXf : Fin n → Bool := fun i => (Xs n F w u).getD i.1 false
abbrev p1 : ℕ → Bool := fun i => (Xs n F w u).getD i false || decide (i = w.1)
abbrev p2 : ℕ → Bool := fun i => decide (i = w.1) || !(Xs n F w u).getD i false

lemma side1_eq : side1 n (Xs n F w u) w.1 = (List.range n).filter (p1 n F w u) := rfl
lemma side2_eq : side2 n (Xs n F w u) w.1 = (List.range n).filter (p2 n F w u) := rfl

def e1 : Fin (side1 n (Xs n F w u) w.1).length ≃ {i : Fin n // inXf n F w u i = true ∨ i = w} :=
  (fEquiv n (p1 n F w u)).trans (Equiv.subtypeEquivRight (fun i => by
    simp [p1, inXf, Fin.ext_iff]))

def e2 : Fin (side2 n (Xs n F w u) w.1).length ≃ {i : Fin n // i = w ∨ inXf n F w u i = false} :=
  (fEquiv n (p2 n F w u)).trans (Equiv.subtypeEquivRight (fun i => by
    simp [p2, inXf, Fin.ext_iff]))

lemma e1_val (a : Fin (side1 n (Xs n F w u) w.1).length) :
    (e1 n F w u a).1.1 = (side1 n (Xs n F w u) w.1)[a.1] := rfl

lemma e2_val (a : Fin (side2 n (Xs n F w u) w.1).length) :
    (e2 n F w u a).1.1 = (side2 n (Xs n F w u) w.1)[a.1] := rfl

def w1 : Fin (side1 n (Xs n F w u) w.1).length := (e1 n F w u).symm ⟨w, Or.inr rfl⟩
def w2 : Fin (side2 n (Xs n F w u) w.1).length := (e2 n F w u).symm ⟨w, Or.inl rfl⟩

lemma e1_w1 : (e1 n F w u (w1 n F w u)).1 = w := by simp [w1]
lemma e2_w2 : (e2 n F w u (w2 n F w u)).1 = w := by simp [w2]

lemma eq_w1_iff (a : Fin (side1 n (Xs n F w u) w.1).length) :
    a = w1 n F w u ↔ (side1 n (Xs n F w u) w.1)[a.1] = w.1 := by
  rw [← e1_val]
  constructor
  · rintro rfl; rw [e1_w1]
  · intro h
    apply (e1 n F w u).injective
    apply Subtype.ext
    rw [e1_w1]; exact Fin.ext h

lemma eq_w2_iff (a : Fin (side2 n (Xs n F w u) w.1).length) :
    a = w2 n F w u ↔ (side2 n (Xs n F w u) w.1)[a.1] = w.1 := by
  rw [← e2_val]
  constructor
  · rintro rfl; rw [e2_w2]
  · intro h
    apply (e2 n F w u).injective
    apply Subtype.ext
    rw [e2_w2]; exact Fin.ext h

lemma B1_eq :
    (fun a b : Fin (side1 n (Xs n F w u) w.1).length =>
      mg (side1 n (Xs n F w u) w.1).length (mat1 n F (Xs n F w u) w.1) a.1 b.1) =
    (fun a b => if a = w1 n F w u then
        decide (∃ i, inXf n F w u i = false ∧ mg n F i.1 (e1 n F w u b).1.1 = true)
      else mg n F (e1 n F w u a).1.1 (e1 n F w u b).1.1) := by
  funext a b
  rw [mg_mat1 _ _ _ _ _ _ a.2 b.2, e1_val, e1_val]
  by_cases h : (side1 n (Xs n F w u) w.1)[a.1] = w.1
  · rw [if_pos ((eq_w1_iff n F w u a).mpr h), if_pos (by simpa using h)]
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
    constructor
    · rintro ⟨i, hi, hh⟩
      rw [List.mem_range] at hi
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hh
      exact ⟨⟨i, hi⟩, hh.1, hh.2⟩
    · rintro ⟨i, hi, hh⟩
      exact ⟨i.1, List.mem_range.mpr i.2, by simp [inXf] at hi; simp [hi, hh]⟩
  · rw [if_neg (fun e => h ((eq_w1_iff n F w u a).mp e)), if_neg (by simpa using h)]

lemma B2_eq :
    (fun a b : Fin (side2 n (Xs n F w u) w.1).length =>
      mg (side2 n (Xs n F w u) w.1).length (mat2 n F (Xs n F w u) w.1) a.1 b.1) =
    (fun a b => if b = w2 n F w u then
        decide (∃ j, (inXf n F w u j = true ∨ j = w) ∧ mg n F (e2 n F w u a).1.1 j.1 = true)
      else mg n F (e2 n F w u a).1.1 (e2 n F w u b).1.1) := by
  funext a b
  rw [mg_mat2 _ _ _ _ _ _ a.2 b.2, e2_val, e2_val]
  by_cases h : (side2 n (Xs n F w u) w.1)[b.1] = w.1
  · rw [if_pos ((eq_w2_iff n F w u b).mpr h), if_pos (by simpa using h)]
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
    constructor
    · rintro ⟨j, hj, hh⟩
      rw [List.mem_range] at hj
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff] at hh
      refine ⟨⟨j, hj⟩, ?_, hh.2⟩
      rcases hh.1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Fin.ext h1)
    · rintro ⟨j, hj, hh⟩
      refine ⟨j.1, List.mem_range.mpr j.2, ?_⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff]
      refine ⟨?_, hh⟩
      rcases hj with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (congrArg Fin.val h1)
  · rw [if_neg (fun e => h ((eq_w2_iff n F w u b).mp e)), if_neg (by simpa using h)]

end SplitNode
/-- Local copy of the root `encode` (defeq). -/
def encodeL {l r : ℕ} (A : Fin l → Fin r → Bool) : List Bool :=
  List.replicate l true ++ [false] ++ List.replicate r true ++ [false] ++
    (List.ofFn fun i : Fin l => List.ofFn (A i)).flatten

lemma encodeL_eq {l r : ℕ} (A : Fin l → Fin r → Bool) :
    encodeL A = List.replicate l true ++ [false] ++ List.replicate r true ++ [false] ++ flatOf A := rfl

lemma length_flatOf {n : ℕ} (A : Fin n → Fin n → Bool) : (flatOf A).length = n * n := by
  unfold flatOf
  simp [List.length_flatten, List.sum_ofFn]

lemma takeWhile_sccOut {m : ℕ} (A B : Fin m → Fin m → Bool) :
    ((encodeL A ++ encodeL B).takeWhile id).length = m := by
  rw [encodeL_eq]
  simp only [List.append_assoc]
  rw [List.takeWhile_append_of_pos (by simp)]
  simp

lemma getD_flatOf {n : ℕ} (A : Fin n → Fin n → Bool) (i j : Fin n) :
    (flatOf A).getD (i.1 * n + j.1) false = A i j := by
  have := matGet_flatOf A i j
  simpa [matGet, List.getD_eq_getElem?_getD] using this

lemma getD_sccOut_A {m : ℕ} (A B : Fin m → Fin m → Bool) (i j : Fin m) :
    (encodeL A ++ encodeL B).getD ((2 * m + 2) + i.1 * m + j.1) false = A i j := by
  have hlt : i.1 * m + j.1 < m * m := by
    have := i.2; have := j.2; nlinarith
  rw [encodeL_eq A]
  simp only [List.append_assoc, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_replicate]
  rw [List.getElem?_append_right (by simp; omega)]
  rw [List.getElem?_append_right (by simp; omega)]
  rw [List.getElem?_append_right (by simp; omega)]
  rw [List.getElem?_append_left (by simp [length_flatOf]; omega)]
  have h := getD_flatOf A i j
  rw [List.getD_eq_getElem?_getD] at h
  convert h using 3
  simp; omega

lemma getD_sccOut_B {m : ℕ} (A B : Fin m → Fin m → Bool) (i j : Fin m) :
    (encodeL A ++ encodeL B).getD ((2 * m + 2) + m * m + 2 * m + 2 + i.1 * m + j.1) false = B i j := by
  have hlen : (encodeL A).length = 2 * m + 2 + m * m := by
    rw [encodeL_eq]; simp [length_flatOf]; ring
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]; omega), hlen]
  rw [encodeL_eq B]
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_replicate]
  rw [List.getElem?_append_right (by simp; omega)]
  rw [List.getElem?_append_right (by simp; omega)]
  rw [List.getElem?_append_right (by simp; omega)]
  have h := getD_flatOf B i j
  rw [List.getD_eq_getElem?_getD] at h
  convert h using 3
  simp; omega

section EncNode
variable (n : ℕ) (F : List Bool) (w u : Fin n)

lemma w1_val : (w1 n F w u).1 =
    ((side1 n (Xs n F w u) w.1).filter (fun i => decide (i < w.1))).length := by
  show ((List.range n).filter (p1 n F w u)).idxOf w.1 = _
  rw [side1_eq]
  exact idxOf_filter_range _ n w.1 w.2 (by simp [p1])

lemma w2_val : (w2 n F w u).1 =
    ((side2 n (Xs n F w u) w.1).filter (fun i => decide (i < w.1))).length := by
  show ((List.range n).filter (p2 n F w u)).idxOf w.1 = _
  rw [side2_eq]
  exact idxOf_filter_range _ n w.1 w.2 (by simp [p2])

lemma ofFn_inXf : List.ofFn (inXf n F w u) = Xs n F w u := by
  apply List.ext_getElem
  · simp [inXl_length]
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, h2]

lemma ofFn_e1_natE (f : ℕ → List Bool) :
    (List.ofFn fun a => f (e1 n F w u a).1.1).flatten = (side1 n (Xs n F w u) w.1).flatMap f := by
  rw [flatMap_eq_flatten_map, map_eq_ofFn]
  rfl

lemma ofFn_e2_natE (f : ℕ → List Bool) :
    (List.ofFn fun a => f (e2 n F w u a).1.1).flatten = (side2 n (Xs n F w u) w.1).flatMap f := by
  rw [flatMap_eq_flatten_map, map_eq_ofFn]
  rfl

end EncNode

/-- `encode` of the Fin matrix of a flat list of length `n * n` is the list header plus the list. -/
lemma flatOf_mg (n : ℕ) (F : List Bool) (hF : F.length = n * n) :
    flatOf (fun a b : Fin n => mg n F a.1 b.1) = F := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < n * n
  · have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hk
      · exact h
    have hq : k / n < n := by
      rw [Nat.div_lt_iff_lt_mul hn]; exact hk
    have hr : k % n < n := Nat.mod_lt _ hn
    have hkk : k = (k / n) * n + k % n := by rw [mul_comm]; exact (Nat.div_add_mod k n).symm
    have h1 := flatten_ofFn_getElem? (fun r : Fin n => List.ofFn (fun b : Fin n => mg n F r.1 b.1))
      (fun r => by simp) ⟨k / n, hq⟩ ⟨k % n, hr⟩
    unfold flatOf
    rw [hkk, h1]
    simp only [List.getElem?_ofFn, mg, List.getD_eq_getElem?_getD]
    rw [← hkk]
    rw [List.getElem?_eq_getElem (by omega)]
    simp [hr]
  · rw [List.getElem?_eq_none (by rw [length_flatOf]; omega), List.getElem?_eq_none (by omega)]
section Blocks
variable (m : ℕ) (s : ℕ → ℕ → Bool)

def repsL : List ℕ := (List.range m).filter fun u => (List.range u).all fun v => !s u v

lemma mem_repsL {u : ℕ} : u ∈ repsL m s ↔ u < m ∧ ∀ v < u, s u v = false := by
  simp [repsL]

variable (hrefl : ∀ u < m, s u u = true)
  (hsymm : ∀ u v, u < m → v < m → s u v = true → s v u = true)
  (htrans : ∀ u v w, u < m → v < m → w < m → s u v = true → s v w = true → s u w = true)
include hrefl hsymm htrans

lemma reps_cover (v : ℕ) (hv : v < m) : ∃ u ∈ repsL m s, s u v = true := by
  classical
  have hex : ∃ u, u < m ∧ s u v = true := ⟨v, hv, hrefl v hv⟩
  let u := Nat.find hex
  have hu : u < m ∧ s u v = true := Nat.find_spec hex
  refine ⟨u, (mem_repsL m s).mpr ⟨hu.1, fun v' hv' => ?_⟩, hu.2⟩
  by_contra hc
  have hc' : s u v' = true := by simpa using hc
  have hv'm : v' < m := by omega
  have h1 : s v' v = true := htrans v' u v hv'm hu.1 hv (hsymm u v' hu.1 hv'm hc') hu.2
  exact Nat.find_min hex hv' ⟨hv'm, h1⟩

omit hrefl in
lemma reps_unique (u u' v : ℕ) (hu : u ∈ repsL m s) (hu' : u' ∈ repsL m s) (hv : v < m)
    (h1 : s u v = true) (h2 : s u' v = true) : u = u' := by
  rw [mem_repsL] at hu hu'
  have huu' : s u u' = true := htrans u v u' hu.1 hv hu'.1 h1 (hsymm u' v hu'.1 hv h2)
  rcases lt_trichotomy u u' with h | h | h
  · have := hu'.2 u h
    rw [hsymm u u' hu.1 hu'.1 huu'] at this
    exact absurd this (by simp)
  · exact h
  · have := hu.2 u' h
    rw [huu'] at this
    exact absurd this (by simp)

end Blocks

lemma filter_len_add (p q : ℕ → Bool) (n : ℕ) :
    ((List.range n).filter p).length + ((List.range n).filter q).length =
      ((List.range n).filter (fun i => p i && q i)).length +
        ((List.range n).filter (fun i => p i || q i)).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.filter_append, List.length_append]
    cases hp : p n <;> cases hq : q n <;> simp [hp, hq] <;> omega

lemma filter_len_le_of_mem2 (l : List ℕ) (_hl : l.Nodup) (a b : ℕ) (hab : a ≠ b)
    (ha : a ∈ l) (hb : b ∈ l) : 2 ≤ l.length := by
  have hsub : [a, b] ⊆ l := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have hnd : [a, b].Nodup := by simp [hab]
  have := (List.subperm_of_subset hnd hsub).length_le
  simpa using this

section Sizes
variable (n : ℕ) (F : List Bool) (w u : Fin n)

lemma side_len_sum :
    (side1 n (Xs n F w u) w.1).length + (side2 n (Xs n F w u) w.1).length = n + 1 := by
  rw [side1_eq, side2_eq, filter_len_add]
  have h1 : (List.range n).filter (fun i => p1 n F w u i && p2 n F w u i) = [w.1] := by
    have : ∀ i ∈ List.range n, (p1 n F w u i && p2 n F w u i) = decide (i = w.1) := by
      intro i _
      by_cases hw : i = w.1
      · subst hw
        have := inX_w n F w u
        simp only [p1, p2, Xs] at this ⊢
        rw [this]; simp
      · simp only [p1, p2, hw, decide_false, Bool.or_false, Bool.false_or]
        cases (Xs n F w u).getD i false <;> rfl
    rw [List.filter_congr this, List.filter_eq,
      List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr w.2)]
    rfl
  have h2 : (List.range n).filter (fun i => p1 n F w u i || p2 n F w u i) = List.range n := by
    apply List.filter_eq_self.mpr
    intro i _
    simp only [p1, p2]
    cases (Xs n F w u).getD i false <;> simp
  rw [h1, h2]; simp; omega

lemma side1_len_ge (huw : u ≠ w) : 2 ≤ (side1 n (Xs n F w u) w.1).length := by
  rw [side1_eq]
  apply filter_len_le_of_mem2 _ (filter_range_nodup n _) w.1 u.1 (fun e => huw (Fin.ext e.symm))
  · simp [p1, w.2]
  · have : mg n (reachW n F w.1) u.1 u.1 = true := (reachW_spec n F w u u).mpr Relation.ReflTransGen.refl
    have hne : u.1 ≠ w.1 := fun e => huw (Fin.ext e)
    simp only [p1, Xs, Bool.or_eq_true, List.mem_filter, List.mem_range, u.2, true_and]
    left
    rw [inXl_getD n F w.1 u.1 u.1 u.2]
    simp [hne, this]

lemma side2_len_ge (v : Fin n) (hvw : v ≠ w) (hv : mg n (reachW n F w.1) u.1 v.1 = false) :
    2 ≤ (side2 n (Xs n F w u) w.1).length := by
  rw [side2_eq]
  apply filter_len_le_of_mem2 _ (filter_range_nodup n _) w.1 v.1 (fun e => hvw (Fin.ext e.symm))
  · simp [p2, w.2]
  · simp only [p2, Xs, Bool.or_eq_true, List.mem_filter, List.mem_range, v.2, true_and]
    right
    rw [inXl_getD n F w.1 u.1 v.1 v.2]
    simp [hv]

end Sizes

def natA (n : ℕ) : List Bool := List.replicate n true ++ [false]

def encN (nd : ℕ × List Bool) : List Bool :=
  List.replicate nd.1 true ++ [false] ++ List.replicate nd.1 true ++ [false] ++ nd.2

abbrev WSt := List (ℕ × List Bool) × List (List Bool)

def stepW (K : ℕ) (st : WSt) (t : ℕ) : WSt :=
  if t < st.1.length then
    let n := (st.1.getD t (0, [])).1
    let F := (st.1.getD t (0, [])).2
    match badPairs n F with
    | [] => (st.1, st.2 ++ [[false]])
    | (w, u) :: _ =>
      if 4 ≤ n ∧ st.1.length + 2 ≤ K then
        let X := inXl n F w u
        let s1 := side1 n X w
        let s2 := side2 n X w
        let N := st.1.length
        (st.1 ++ [(s1.length, mat1 n F X w), (s2.length, mat2 n F X w)],
          st.2 ++ [true :: (natA N ++ natA (N + 1) ++ X ++ natA w ++ s1.flatMap natA ++
            natA (s1.filter (fun i => decide (i < w))).length ++ s2.flatMap natA ++
            natA (s2.filter (fun i => decide (i < w))).length)])
      else (st.1, st.2 ++ [[false]])
  else st

def ch1 (n : ℕ) (F : List Bool) (w u : ℕ) : ℕ × List Bool :=
  ((side1 n (inXl n F w u) w).length, mat1 n F (inXl n F w u) w)

def ch2 (n : ℕ) (F : List Bool) (w u : ℕ) : ℕ × List Bool :=
  ((side2 n (inXl n F w u) w).length, mat2 n F (inXl n F w u) w)

def splitRec (n : ℕ) (F : List Bool) (w u N : ℕ) : List Bool :=
  true :: (natA N ++ natA (N + 1) ++ inXl n F w u ++ natA w ++
    (side1 n (inXl n F w u) w).flatMap natA ++
    natA ((side1 n (inXl n F w u) w).filter (fun i => decide (i < w))).length ++
    (side2 n (inXl n F w u) w).flatMap natA ++
    natA ((side2 n (inXl n F w u) w).filter (fun i => decide (i < w))).length)

lemma stepW_ge (K : ℕ) (st : WSt) (t : ℕ) (h : ¬ t < st.1.length) : stepW K st t = st := by
  unfold stepW; rw [if_neg h]

lemma stepW_nil (K : ℕ) (st : WSt) (t : ℕ) (h : t < st.1.length)
    (hb : badPairs (st.1.getD t (0, [])).1 (st.1.getD t (0, [])).2 = []) :
    stepW K st t = (st.1, st.2 ++ [[false]]) := by
  unfold stepW; rw [if_pos h]; simp only [hb]

lemma stepW_cons (K : ℕ) (st : WSt) (t w u : ℕ) (rest : List (ℕ × ℕ)) (h : t < st.1.length)
    (hb : badPairs (st.1.getD t (0, [])).1 (st.1.getD t (0, [])).2 = (w, u) :: rest) :
    stepW K st t = if 4 ≤ (st.1.getD t (0, [])).1 ∧ st.1.length + 2 ≤ K then
      (st.1 ++ [ch1 (st.1.getD t (0, [])).1 (st.1.getD t (0, [])).2 w u,
          ch2 (st.1.getD t (0, [])).1 (st.1.getD t (0, [])).2 w u],
        st.2 ++ [splitRec (st.1.getD t (0, [])).1 (st.1.getD t (0, [])).2 w u st.1.length])
      else (st.1, st.2 ++ [[false]]) := by
  unfold stepW; rw [if_pos h]; simp only [hb]; rfl

def NodeOK (p : ℕ × List Bool) : Prop :=
  p.2.length = p.1 * p.1 ∧ ∀ i < p.1, mg p.1 p.2 i i = true

def RecSplit (L : List (ℕ × List Bool)) (R : List (List Bool)) (t N : ℕ) : Prop :=
  ∃ w u : ℕ, ∃ rest, badPairs (L.getD t (0, [])).1 (L.getD t (0, [])).2 = (w, u) :: rest ∧
    4 ≤ (L.getD t (0, [])).1 ∧ t < N ∧ N + 1 < L.length ∧
    L.getD N (0, []) = ch1 (L.getD t (0, [])).1 (L.getD t (0, [])).2 w u ∧
    L.getD (N + 1) (0, []) = ch2 (L.getD t (0, [])).1 (L.getD t (0, [])).2 w u ∧
    R.getD t [false] = splitRec (L.getD t (0, [])).1 (L.getD t (0, [])).2 w u N

def RecOK (L : List (ℕ × List Bool)) (R : List (List Bool)) (t : ℕ) : Prop :=
  (R.getD t [false] = [false] ∧
    ((L.getD t (0, [])).1 ≤ 3 ∨ badPairs (L.getD t (0, [])).1 (L.getD t (0, [])).2 = [])) ∨
  ∃ N, RecSplit L R t N

def phiS (L : List (ℕ × List Bool)) (a : ℕ) : ℕ := ((L.drop a).map (fun p => p.1 - 3)).sum

def Inv (K : ℕ) (roots : List (ℕ × List Bool)) (k : ℕ) (st : WSt) : Prop :=
  st.2.length = min k st.1.length ∧
  roots.length ≤ st.1.length ∧ st.1.take roots.length = roots ∧
  (∀ t < st.1.length, NodeOK (st.1.getD t (0, []))) ∧
  (∀ t < st.2.length, RecOK st.1 st.2 t) ∧
  (∀ t', roots.length ≤ t' → t' < st.1.length →
    ∃ p N, p < st.2.length ∧ RecSplit st.1 st.2 p N ∧ (t' = N ∨ t' = N + 1)) ∧
  st.1.length + 2 * phiS st.1 st.2.length ≤ K

lemma getD_app_left {α : Type*} (l l' : List α) (d : α) (n : ℕ) (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma getD_app_len {α : Type*} (l l' : List α) (d : α) (k : ℕ) :
    (l ++ l').getD (l.length + k) d = l'.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

lemma phiS_step (L : List (ℕ × List Bool)) (k : ℕ) (h : k < L.length) :
    phiS L k = ((L.getD k (0, [])).1 - 3) + phiS L (k + 1) := by
  unfold phiS
  rw [List.drop_eq_getElem_cons h, List.map_cons, List.sum_cons]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

lemma phiS_app (L M : List (ℕ × List Bool)) (k : ℕ) (h : k ≤ L.length) :
    phiS (L ++ M) k = phiS L k + phiS M 0 := by
  unfold phiS
  rw [List.drop_append_of_le_length h]
  simp

lemma recSplit_mono {L M : List (ℕ × List Bool)} {R Q : List (List Bool)} {t N : ℕ}
    (hR : t < R.length) (h : RecSplit L R t N) : RecSplit (L ++ M) (R ++ Q) t N := by
  obtain ⟨w, u, rest, hb, h4, htN, hN, h1, h2, hr⟩ := h
  have ht : t < L.length := by omega
  refine ⟨w, u, rest, ?_, ?_, htN, ?_, ?_, ?_, ?_⟩
  · rw [getD_app_left _ _ _ _ ht]; exact hb
  · rw [getD_app_left _ _ _ _ ht]; exact h4
  · simp; omega
  · rw [getD_app_left _ _ _ _ ht, getD_app_left _ _ _ _ (by omega)]; exact h1
  · rw [getD_app_left _ _ _ _ ht, getD_app_left _ _ _ _ (by omega)]; exact h2
  · rw [getD_app_left _ _ _ _ ht, getD_app_left _ _ _ _ hR]; exact hr

lemma recOK_mono {L M : List (ℕ × List Bool)} {R Q : List (List Bool)} {t : ℕ}
    (hR : t < R.length) (hRL : R.length ≤ L.length) (h : RecOK L R t) :
    RecOK (L ++ M) (R ++ Q) t := by
  have ht : t < L.length := by omega
  rcases h with ⟨h1, h2⟩ | ⟨N, hN⟩
  · left
    rw [getD_app_left _ _ _ _ ht, getD_app_left _ _ _ _ hR]
    exact ⟨h1, h2⟩
  · right; exact ⟨N, recSplit_mono hR hN⟩

lemma mat1_length (n : ℕ) (F X : List Bool) (w : ℕ) :
    (mat1 n F X w).length = (side1 n X w).length * (side1 n X w).length := by
  unfold mat1; rw [flatMap_map_eq_flatOf, length_flatOf]

lemma mat2_length (n : ℕ) (F X : List Bool) (w : ℕ) :
    (mat2 n F X w).length = (side2 n X w).length * (side2 n X w).length := by
  unfold mat2; rw [flatMap_map_eq_flatOf, length_flatOf]

lemma side1_lt (n : ℕ) (X : List Bool) (w : ℕ) (i : ℕ) (hi : i < (side1 n X w).length) :
    (side1 n X w)[i] < n := by
  have h2 : (side1 n X w)[i] ∈ (List.range n).filter (fun i => X.getD i false || decide (i = w)) :=
    List.getElem_mem hi
  exact List.mem_range.mp (List.mem_of_mem_filter h2)

lemma side2_lt (n : ℕ) (X : List Bool) (w : ℕ) (i : ℕ) (hi : i < (side2 n X w).length) :
    (side2 n X w)[i] < n := by
  have h2 : (side2 n X w)[i] ∈ (List.range n).filter (fun i => decide (i = w) || !X.getD i false) :=
    List.getElem_mem hi
  exact List.mem_range.mp (List.mem_of_mem_filter h2)

lemma ch1_ok (n : ℕ) (F : List Bool) (w u : ℕ) (hw : w < n) (hok : NodeOK (n, F)) :
    NodeOK (ch1 n F w u) := by
  refine ⟨mat1_length _ _ _ _, fun i hi => ?_⟩
  show mg (side1 n (inXl n F w u) w).length (mat1 n F (inXl n F w u) w) i i = true
  rw [mg_mat1 _ _ _ _ _ _ hi hi]
  split_ifs with h
  · rw [List.any_eq_true]
    refine ⟨w, List.mem_range.mpr hw, ?_⟩
    have hX : (inXl n F w u).getD w false = false := by
      rw [inXl_getD n F w u w hw]; simp
    have hd : ∀ i < n, mg n F i i = true := hok.2
    have h' : (side1 n (inXl n F w u) w)[i] = w := by simpa using h
    rw [h', hX, hd w hw]; rfl
  · exact hok.2 _ (side1_lt _ _ _ _ hi)

lemma ch2_ok (n : ℕ) (F : List Bool) (w u : ℕ) (hw : w < n) (hok : NodeOK (n, F)) :
    NodeOK (ch2 n F w u) := by
  refine ⟨mat2_length _ _ _ _, fun i hi => ?_⟩
  show mg (side2 n (inXl n F w u) w).length (mat2 n F (inXl n F w u) w) i i = true
  rw [mg_mat2 _ _ _ _ _ _ hi hi]
  split_ifs with h
  · rw [List.any_eq_true]
    refine ⟨w, List.mem_range.mpr hw, ?_⟩
    have hd : ∀ i < n, mg n F i i = true := hok.2
    have h' : (side2 n (inXl n F w u) w)[i] = w := by simpa using h
    rw [h', hd w hw]; simp
  · exact hok.2 _ (side2_lt _ _ _ _ hi)

lemma ch_phi (n : ℕ) (F : List Bool) (w u : ℕ) (rest : List (ℕ × ℕ))
    (hb : badPairs n F = (w, u) :: rest) (h4 : 4 ≤ n) :
    ((ch1 n F w u).1 - 3) + ((ch2 n F w u).1 - 3) + 1 ≤ n - 3 := by
  have hm := mem_badPairs n F w u (by rw [hb]; exact List.mem_cons_self ..)
  obtain ⟨hw, hu, huw, v, hv, hvw, hr⟩ := hm
  have hs : (side1 n (inXl n F w u) w).length + (side2 n (inXl n F w u) w).length = n + 1 :=
    side_len_sum n F ⟨w, hw⟩ ⟨u, hu⟩
  have h1 : 2 ≤ (side1 n (inXl n F w u) w).length :=
    side1_len_ge n F ⟨w, hw⟩ ⟨u, hu⟩ (fun e => huw (congrArg Fin.val e))
  have h2 : 2 ≤ (side2 n (inXl n F w u) w).length :=
    side2_len_ge n F ⟨w, hw⟩ ⟨u, hu⟩ ⟨v, hv⟩ (fun e => hvw (congrArg Fin.val e)) hr
  show (side1 n (inXl n F w u) w).length - 3 + ((side2 n (inXl n F w u) w).length - 3) + 1 ≤ n - 3
  omega

lemma getD_at {α : Type*} (l l' : List α) (d : α) (k j : ℕ) (h : k = l.length + j) :
    (l ++ l').getD k d = l'.getD j d := by
  subst h; exact getD_app_len l l' d j

lemma inv_step (K : ℕ) (roots : List (ℕ × List Bool)) (k : ℕ) (st : WSt)
    (hI : Inv K roots k st) : Inv K roots (k + 1) (stepW K st k) := by
  obtain ⟨hlen, hr1, hr2, hok, hrec, hpar, hbud⟩ := hI
  by_cases hk : k < st.1.length
  swap
  · rw [stepW_ge K st k hk]
    refine ⟨?_, hr1, hr2, hok, hrec, hpar, hbud⟩
    rw [hlen]; omega
  have hk2 : st.2.length = k := by rw [hlen]; omega
  have hRL : st.2.length ≤ st.1.length := by omega
  have hokk := hok k hk
  have hphi := phiS_step st.1 k hk
  rw [hk2] at hbud
  have hL : (st.1 ++ ([] : List (ℕ × List Bool))) = st.1 := List.append_nil _
  -- the no-split outcome
  have hnone : ((st.1.getD k (0, [])).1 ≤ 3 ∨
      badPairs (st.1.getD k (0, [])).1 (st.1.getD k (0, [])).2 = []) →
      Inv K roots (k + 1) (st.1, st.2 ++ [[false]]) := by
    intro hcase
    refine ⟨?_, hr1, hr2, hok, ?_, ?_, ?_⟩
    · simp; omega
    · intro t ht
      simp at ht
      rcases Nat.lt_or_ge t st.2.length with h | h
      · have := recOK_mono (M := []) (Q := [[false]]) h hRL (hrec t h)
        rwa [hL] at this
      · have htk : t = k := by omega
        rw [htk]
        left
        refine ⟨?_, hcase⟩
        rw [getD_at _ _ _ k 0 (by omega)]
        rfl
    · intro t' h1 h2
      obtain ⟨p, N, hp, hs, ht⟩ := hpar t' h1 h2
      have := recSplit_mono (M := []) (Q := [[false]]) hp hs
      rw [hL] at this
      exact ⟨p, N, by simp; omega, this, ht⟩
    · simp only [List.length_append, List.length_singleton]
      rw [hk2]
      omega
  rcases hb : badPairs (st.1.getD k (0, [])).1 (st.1.getD k (0, [])).2 with _ | ⟨⟨w, u⟩, rest⟩
  · rw [stepW_nil K st k hk hb]
    exact hnone (Or.inr hb)
  rw [stepW_cons K st k w u rest hk hb]
  generalize hp : st.1.getD k (0, []) = p at hb hokk hphi ⊢
  obtain ⟨n, F⟩ := p
  dsimp only at hb hphi ⊢
  split_ifs with hc
  swap
  · apply hnone
    left
    rw [hp]
    by_contra h4
    apply hc
    refine ⟨by omega, ?_⟩
    omega
  obtain ⟨h4, hK⟩ := hc
  have hm := mem_badPairs _ _ w u (by rw [hb]; exact List.mem_cons_self ..)
  have hw := hm.1
  have hgk : (st.1 ++ [ch1 n F w u, ch2 n F w u]).getD k (0, []) = (n, F) :=
    (getD_app_left _ _ _ _ hk).trans hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp; omega
  · simp; omega
  · rw [List.take_append_of_le_length hr1]; exact hr2
  · intro t ht
    simp at ht
    rcases Nat.lt_or_ge t st.1.length with h | h
    · rw [getD_app_left _ _ _ _ h]; exact hok t h
    · obtain ⟨j, hj⟩ : ∃ j, t = st.1.length + j := ⟨t - st.1.length, by omega⟩
      rw [getD_at _ _ _ t j hj]
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact ch1_ok n F w u hw hokk
      · exact ch2_ok n F w u hw hokk
  · intro t ht
    simp at ht
    rcases Nat.lt_or_ge t st.2.length with h | h
    · exact recOK_mono h hRL (hrec t h)
    · have htk : t = k := by omega
      rw [htk]
      right
      refine ⟨st.1.length, w, u, rest, ?_, ?_, hk, ?_, ?_, ?_, ?_⟩
      · rw [hgk]; exact hb
      · rw [hgk]; exact h4
      · simp
      · rw [hgk, getD_at _ _ _ _ 0 (by omega)]; rfl
      · rw [hgk, getD_at _ _ _ _ 1 (by omega)]; rfl
      · rw [hgk, getD_at _ _ _ k 0 (by omega)]; rfl
  · intro t' h1 h2
    simp at h2
    rcases Nat.lt_or_ge t' st.1.length with h | h
    · obtain ⟨p, N, hp', hs, ht⟩ := hpar t' h1 h
      exact ⟨p, N, by simp; omega, recSplit_mono hp' hs, ht⟩
    · refine ⟨k, st.1.length, by simp; omega, ?_, by omega⟩
      refine ⟨w, u, rest, ?_, ?_, hk, ?_, ?_, ?_, ?_⟩
      · rw [hgk]; exact hb
      · rw [hgk]; exact h4
      · simp
      · rw [hgk, getD_at _ _ _ _ 0 (by omega)]; rfl
      · rw [hgk, getD_at _ _ _ _ 1 (by omega)]; rfl
      · rw [hgk, getD_at _ _ _ k 0 (by omega)]; rfl
  · have ha := phiS_app st.1 [ch1 n F w u, ch2 n F w u] (k + 1) (by omega)
    have hc := ch_phi n F w u rest hb h4
    have hM : phiS [ch1 n F w u, ch2 n F w u] 0 =
        ((ch1 n F w u).1 - 3) + ((ch2 n F w u).1 - 3) := by simp [phiS]
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [hk2, ha, hM]
    omega

lemma inv_fold (K : ℕ) (roots : List (ℕ × List Bool))
    (hok : ∀ t < roots.length, NodeOK (roots.getD t (0, [])))
    (hbud : roots.length + 2 * phiS roots 0 ≤ K) (k : ℕ) :
    Inv K roots k ((List.range k).foldl (stepW K) (roots, [])) := by
  induction k with
  | zero =>
    refine ⟨by simp, le_rfl, by simp, hok, by simp, ?_, by simpa using hbud⟩
    intro t' h1 h2
    simp only [List.range_zero, List.foldl_nil] at h2
    omega
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact inv_step K roots k _ ih

lemma inv_final (K : ℕ) (roots : List (ℕ × List Bool)) (st : WSt) (h : Inv K roots K st) :
    st.2.length = st.1.length ∧ st.1.length ≤ K := by
  obtain ⟨hlen, -, -, -, -, -, hb⟩ := h
  have : st.1.length ≤ K := by omega
  exact ⟨by rw [hlen]; omega, this⟩

def delim (l : List Bool) : List Bool := l.flatMap (fun b => [true, b]) ++ [false]

def splitAlg (inp : List Bool) : List Bool :=
  let m := (inp.takeWhile id).length
  let o1 := 2 * m + 2
  let o2 := o1 + m * m + 2 * m + 2
  let FA := (List.range m).flatMap fun i => (List.range m).map fun j => inp.getD (o1 + i * m + j) false
  let reps := (List.range m).filter fun u => (List.range u).all fun v => !inp.getD (o2 + u * m + v) false
  let blocks := reps.map fun u => (List.range m).filter fun v => inp.getD (o2 + u * m + v) false
  let roots := blocks.map fun bl => (bl.length, bl.flatMap fun a => bl.map fun b => mg m FA a b)
  let K := 3 * m + 3
  let st := (List.range K).foldl (stepW K) (roots, [])
  let nodes := st.1
  let ctx := encN (m, FA) ++ natA nodes.length ++ natA blocks.length ++
    (nodes.map fun nd => natA nd.1).flatten ++
    ((List.range nodes.length).map fun t => encN (nodes.getD t (0, [])) ++ st.2.getD t [false]).flatten ++
    ((List.range blocks.length).map fun c => natA c ++ (blocks.getD c []).flatMap natA).flatten
  true :: (delim ctx ++ (nodes.map fun nd => delim (encN nd)).flatten)

def rootOf (m : ℕ) (FA : List Bool) (bl : List ℕ) : ℕ × List Bool :=
  (bl.length, bl.flatMap fun a => bl.map fun b => mg m FA a b)

lemma rootOf_ok (m : ℕ) (FA : List Bool) (hdiag : ∀ a < m, mg m FA a a = true)
    (bl : List ℕ) (hbl : ∀ a ∈ bl, a < m) : NodeOK (rootOf m FA bl) := by
  refine ⟨?_, fun i hi => ?_⟩
  · show (bl.flatMap fun a => bl.map fun b => mg m FA a b).length = bl.length * bl.length
    rw [flatMap_map_eq_flatOf, length_flatOf]
  · show mg bl.length (bl.flatMap fun a => bl.map fun b => mg m FA a b) i i = true
    rw [mg_flatMap_list _ _ i i hi hi]
    exact hdiag _ (hbl _ (List.getElem_mem hi))

lemma roots_ok (m : ℕ) (FA : List Bool) (hdiag : ∀ a < m, mg m FA a a = true)
    (bls : List (List ℕ)) (hbl : ∀ bl ∈ bls, ∀ a ∈ bl, a < m) :
    ∀ t < (bls.map (rootOf m FA)).length, NodeOK ((bls.map (rootOf m FA)).getD t (0, [])) := by
  intro t ht
  rw [List.length_map] at ht
  rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map]
  exact rootOf_ok m FA hdiag _ (hbl _ (List.getElem_mem ht))

lemma phiS_roots_le (m : ℕ) (FA : List Bool) (bls : List (List ℕ)) :
    phiS (bls.map (rootOf m FA)) 0 ≤ (bls.map List.length).sum := by
  unfold phiS
  simp only [List.drop_zero, List.map_map]
  apply List.sum_le_sum
  intro bl _
  simp [rootOf]

/-- Disjoint blocks inside `range m` have total size at most `m`. -/
lemma blocks_sum_le (m : ℕ) (s : ℕ → ℕ → Bool)
    (hsymm : ∀ u v, u < m → v < m → s u v = true → s v u = true)
    (htrans : ∀ u v w, u < m → v < m → w < m → s u v = true → s v w = true → s u w = true) :
    (((repsL m s).map fun u => (List.range m).filter fun v => s u v).map List.length).sum ≤ m := by
  set bls := (repsL m s).map fun u => (List.range m).filter fun v => s u v with hbls
  have hnd : bls.flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro l hl
      rw [hbls, List.mem_map] at hl
      obtain ⟨u, _, rfl⟩ := hl
      exact filter_range_nodup m _
    · rw [hbls, List.pairwise_map]
      have hrn : (repsL m s).Nodup := filter_range_nodup m _
      refine hrn.imp_of_mem ?_
      intro u u' hu hu' hne
      rw [List.disjoint_left]
      intro v hv hv'
      rw [mem_filter_range] at hv hv'
      exact hne (reps_unique m s hsymm htrans u u' v hu hu' hv.1 hv.2 hv'.2)
  have hsub : bls.flatten ⊆ List.range m := by
    intro v hv
    rw [List.mem_flatten] at hv
    obtain ⟨l, hl, hv⟩ := hv
    rw [hbls, List.mem_map] at hl
    obtain ⟨u, _, rfl⟩ := hl
    exact List.mem_range.mpr ((mem_filter_range m _).mp hv).1
  have := (List.subperm_of_subset hnd hsub).length_le
  rw [List.length_flatten, List.length_range] at this
  exact this

lemma repsL_len_le (m : ℕ) (s : ℕ → ℕ → Bool) : (repsL m s).length ≤ m := by
  unfold repsL
  exact (List.length_filter_le _ _).trans (by simp)

/-- `splitAlg` with the size read off as a parameter. -/
def core (m : ℕ) (inp : List Bool) : List Bool :=
  let o1 := 2 * m + 2
  let o2 := o1 + m * m + 2 * m + 2
  let FA := (List.range m).flatMap fun i => (List.range m).map fun j => inp.getD (o1 + i * m + j) false
  let reps := (List.range m).filter fun u => (List.range u).all fun v => !inp.getD (o2 + u * m + v) false
  let blocks := reps.map fun u => (List.range m).filter fun v => inp.getD (o2 + u * m + v) false
  let roots := blocks.map fun bl => (bl.length, bl.flatMap fun a => bl.map fun b => mg m FA a b)
  let K := 3 * m + 3
  let st := (List.range K).foldl (stepW K) (roots, [])
  let nodes := st.1
  let ctx := encN (m, FA) ++ natA nodes.length ++ natA blocks.length ++
    (nodes.map fun nd => natA nd.1).flatten ++
    ((List.range nodes.length).map fun t => encN (nodes.getD t (0, [])) ++ st.2.getD t [false]).flatten ++
    ((List.range blocks.length).map fun c => natA c ++ (blocks.getD c []).flatMap natA).flatten
  true :: (delim ctx ++ (nodes.map fun nd => delim (encN nd)).flatten)

lemma splitAlg_eq_core (inp : List Bool) : splitAlg inp = core (inp.takeWhile id).length inp := rfl

lemma splitAlg_sccOut {m : ℕ} (A B : Fin m → Fin m → Bool) :
    splitAlg (encodeL A ++ encodeL B) = core m (encodeL A ++ encodeL B) := by
  rw [splitAlg_eq_core, takeWhile_sccOut]

lemma core_FA {m : ℕ} (A B : Fin m → Fin m → Bool) :
    ((List.range m).flatMap fun i => (List.range m).map fun j =>
      (encodeL A ++ encodeL B).getD (2 * m + 2 + i * m + j) false) = flatOf A := by
  rw [flatMap_map_range_eq_flatOf]
  congr 1
  funext i j
  exact getD_sccOut_A A B i j

lemma mg_flatOf {m : ℕ} (A : Fin m → Fin m → Bool) (a b : ℕ) (ha : a < m) (hb : b < m) :
    mg m (flatOf A) a b = A ⟨a, ha⟩ ⟨b, hb⟩ := by
  rw [mg_eq]; exact matGet_flatOf A ⟨a, ha⟩ ⟨b, hb⟩

open Classical in
/-- Local copy of the strong-component relation (defeq to the reduction's `sccM`). -/
noncomputable def sccMc {m : ℕ} (A : Fin m → Fin m → Bool) : Fin m → Fin m → Bool :=
  fun i j => decide (Relation.ReflTransGen (fun a b => A a b = true) i j ∧
    Relation.ReflTransGen (fun a b => A a b = true) j i)

/-- The SCC relation as read by `splitAlg` from the input. -/
def sIn (m : ℕ) (inp : List Bool) (u v : ℕ) : Bool :=
  inp.getD (2 * m + 2 + m * m + 2 * m + 2 + u * m + v) false

lemma sIn_eq {m : ℕ} (A : Fin m → Fin m → Bool) (u v : ℕ) (hu : u < m) (hv : v < m) :
    sIn m (encodeL A ++ encodeL (sccMc A)) u v = sccMc A ⟨u, hu⟩ ⟨v, hv⟩ :=
  getD_sccOut_B A (sccMc A) ⟨u, hu⟩ ⟨v, hv⟩

lemma sIn_refl {m : ℕ} (A : Fin m → Fin m → Bool) (u : ℕ) (hu : u < m) :
    sIn m (encodeL A ++ encodeL (sccMc A)) u u = true := by
  rw [sIn_eq A u u hu hu]
  simp only [sccMc, decide_eq_true_eq]
  exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

lemma sIn_symm {m : ℕ} (A : Fin m → Fin m → Bool) (u v : ℕ) (hu : u < m) (hv : v < m)
    (h : sIn m (encodeL A ++ encodeL (sccMc A)) u v = true) :
    sIn m (encodeL A ++ encodeL (sccMc A)) v u = true := by
  rw [sIn_eq A u v hu hv] at h; rw [sIn_eq A v u hv hu]
  simp only [sccMc, decide_eq_true_eq] at h ⊢
  exact ⟨h.2, h.1⟩

lemma sIn_trans {m : ℕ} (A : Fin m → Fin m → Bool) (u v w : ℕ) (hu : u < m) (hv : v < m)
    (hw : w < m) (h1 : sIn m (encodeL A ++ encodeL (sccMc A)) u v = true)
    (h2 : sIn m (encodeL A ++ encodeL (sccMc A)) v w = true) :
    sIn m (encodeL A ++ encodeL (sccMc A)) u w = true := by
  rw [sIn_eq A u v hu hv] at h1; rw [sIn_eq A v w hv hw] at h2; rw [sIn_eq A u w hu hw]
  simp only [sccMc, decide_eq_true_eq] at h1 h2 ⊢
  exact ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

/-- The root list built by `splitAlg` on the SCC-stage input. -/
noncomputable def blocksA {m : ℕ} (A : Fin m → Fin m → Bool) : List (List ℕ) :=
  (repsL m (sIn m (encodeL A ++ encodeL (sccMc A)))).map fun u =>
    (List.range m).filter fun v => sIn m (encodeL A ++ encodeL (sccMc A)) u v

noncomputable def rootsA {m : ℕ} (A : Fin m → Fin m → Bool) : List (ℕ × List Bool) :=
  (blocksA A).map (rootOf m (flatOf A))

/-- The worklist invariant holds for the real input after all `3m + 3` steps. -/
lemma alg_inv {m : ℕ} (A : Fin m → Fin m → Bool) (hd : ∀ i, A i i = true) :
    Inv (3 * m + 3) (rootsA A) (3 * m + 3)
      ((List.range (3 * m + 3)).foldl (stepW (3 * m + 3)) (rootsA A, [])) := by
  apply inv_fold
  · apply roots_ok
    · intro a ha; rw [mg_flatOf A a a ha ha]; exact hd _
    · intro bl hbl a ha
      unfold blocksA at hbl
      rw [List.mem_map] at hbl
      obtain ⟨u, _, rfl⟩ := hbl
      exact ((mem_filter_range m _).mp ha).1
  · have h1 := phiS_roots_le m (flatOf A) (blocksA A)
    have h2 : ((blocksA A).map List.length).sum ≤ m := blocks_sum_le m (sIn m (encodeL A ++ encodeL (sccMc A)))
      (fun u v hu hv h => sIn_symm A u v hu hv h)
      (fun u v w hu hv hw h1 h2 => sIn_trans A u v w hu hv hw h1 h2)
    have h3 := repsL_len_le m (sIn m (encodeL A ++ encodeL (sccMc A)))
    have h4 : (rootsA A).length = (repsL m (sIn m (encodeL A ++ encodeL (sccMc A)))).length := by
      simp [rootsA, blocksA]
    rw [h4]
    unfold rootsA
    omega

abbrev nodeSz (L : List (ℕ × List Bool)) (t : Fin L.length) : ℕ :=
  (L.getD t.1 (0, [])).1

abbrev nodeMat (L : List (ℕ × List Bool)) (t : Fin L.length) :
    Fin (nodeSz L t) → Fin (nodeSz L t) → Bool :=
  fun a b => mg (nodeSz L t) (L.getD t.1 (0, [])).2 a.1 b.1

structure Cut (n n1 n2 : ℕ) where
  inX : Fin n → Bool
  w : Fin n
  e1 : Fin n1 ≃ {i : Fin n // inX i = true ∨ i = w}
  w1 : Fin n1
  e2 : Fin n2 ≃ {i : Fin n // i = w ∨ inX i = false}
  w2 : Fin n2

abbrev Cut.OK {n n1 n2 : ℕ} (q : Cut n n1 n2)
    (B : Fin n → Fin n → Bool) (B1 : Fin n1 → Fin n1 → Bool)
    (B2 : Fin n2 → Fin n2 → Bool) : Prop :=
  q.inX q.w = false ∧ (q.e1 q.w1).1 = q.w ∧ (q.e2 q.w2).1 = q.w ∧
  (∀ x y, q.inX x = true → y ≠ q.w → q.inX y = false → B x y = false) ∧
  (B1 = fun a b => if a = q.w1 then
    decide (∃ i, q.inX i = false ∧ B i (q.e1 b).1 = true) else B (q.e1 a).1 (q.e1 b).1) ∧
  (B2 = fun a b => if b = q.w2 then
    decide (∃ j, (q.inX j = true ∨ j = q.w) ∧ B (q.e2 a).1 j = true) else B (q.e2 a).1 (q.e2 b).1)

def Cut.bits {n n1 n2 : ℕ} (q : Cut n n1 n2) (i1 i2 : ℕ) : List Bool :=
  true :: (natA i1 ++ natA i2 ++ List.ofFn q.inX ++ natA q.w.1 ++
    (List.ofFn fun a => natA (q.e1 a).1.1).flatten ++ natA q.w1.1 ++
    (List.ofFn fun a => natA (q.e2 a).1.1).flatten ++ natA q.w2.1)

lemma buildCut (n : ℕ) (F : List Bool) (w u : Fin n) (N : ℕ)
    (C1 C2 : ℕ × List Bool)
    (h1 : C1 = ch1 n F w.1 u.1) (h2 : C2 = ch2 n F w.1 u.1) :
    ∃ q : Cut n C1.1 C2.1,
      q.OK (fun a b => mg n F a.1 b.1)
        (fun a b => mg C1.1 C1.2 a.1 b.1)
        (fun a b => mg C2.1 C2.2 a.1 b.1) ∧
      q.bits N (N+1) = splitRec n F w.1 u.1 N := by
  subst C1
  subst C2
  refine ⟨⟨inXf n F w u, w, e1 n F w u, w1 n F w u, e2 n F w u, w2 n F w u⟩,
    ⟨inX_w n F w u, e1_w1 n F w u, e2_w2 n F w u,
      inX_closed n F w u, B1_eq n F w u, B2_eq n F w u⟩, ?_⟩
  change true :: (natA N ++ natA (N+1) ++ List.ofFn (inXf n F w u) ++ natA w.1 ++
    (List.ofFn fun a => natA (e1 n F w u a).1.1).flatten ++ natA (w1 n F w u).1 ++
    (List.ofFn fun a => natA (e2 n F w u a).1.1).flatten ++ natA (w2 n F w u).1) = _
  rw [ofFn_inXf, ofFn_e1_natE, ofFn_e2_natE, w1_val, w2_val]
  rfl

structure CutAt (L : List (ℕ × List Bool)) (t : Fin L.length) where
  i1 : Fin L.length
  i2 : Fin L.length
  cut : Cut (nodeSz L t) (nodeSz L i1) (nodeSz L i2)

abbrev CutAt.OK {L : List (ℕ × List Bool)} {t : Fin L.length} (s : CutAt L t) : Prop :=
  t.1 < s.i1.1 ∧ t.1 < s.i2.1 ∧ s.cut.OK (nodeMat L t) (nodeMat L s.i1) (nodeMat L s.i2)

def CutAt.bits {L : List (ℕ × List Bool)} {t : Fin L.length} (s : CutAt L t) : List Bool :=
  s.cut.bits s.i1.1 s.i2.1

lemma cutAt_of_recSplit {L : List (ℕ × List Bool)} {R : List (List Bool)}
    (t : Fin L.length) {N : ℕ} (h : RecSplit L R t.1 N) :
    ∃ s : CutAt L t, s.OK ∧ s.bits = R.getD t.1 [false] ∧ s.i1.1 = N ∧ s.i2.1 = N+1 := by
  obtain ⟨w, u, rest, hb, _, hlt, hN, h1, h2, hr⟩ := h
  have hw := mem_badPairs _ _ w u (by rw [hb]; exact List.mem_cons_self)
  obtain ⟨q, hq, hbits⟩ := buildCut (nodeSz L t) (L.getD t.1 (0, [])).2
    ⟨w, hw.1⟩ ⟨u, hw.2.1⟩ N _ _ h1 h2
  have hlt2 : t.1 < N+1 := Nat.lt_trans hlt (Nat.lt_succ_self N)
  exact ⟨⟨⟨N, Nat.lt_trans (Nat.lt_succ_self N) hN⟩, ⟨N+1, hN⟩, q⟩,
    ⟨hlt, hlt2, hq⟩, hbits.trans hr.symm, rfl, rfl⟩

open Classical in
noncomputable def cutOption (L : List (ℕ × List Bool)) (R : List (List Bool))
    (t : Fin L.length) : Option (CutAt L t) :=
  if h : ∃ s : CutAt L t, s.OK ∧ s.bits = R.getD t.1 [false] then some (Classical.choose h)
  else none

lemma cutOption_some {L : List (ℕ × List Bool)} {R : List (List Bool)}
    {t : Fin L.length} (h : ∃ s : CutAt L t, s.OK ∧ s.bits = R.getD t.1 [false]) :
    ∃ s, cutOption L R t = some s ∧ s.OK ∧ s.bits = R.getD t.1 [false] := by
  refine ⟨Classical.choose h, ?_, Classical.choose_spec h⟩
  simp only [cutOption, dif_pos h]

lemma cutOption_bits {L : List (ℕ × List Bool)} {R : List (List Bool)}
    (t : Fin L.length) (h : RecOK L R t.1) :
    ((cutOption L R t).map CutAt.bits).getD [false] = R.getD t.1 [false] := by
  by_cases he : ∃ s : CutAt L t, s.OK ∧ s.bits = R.getD t.1 [false]
  · obtain ⟨s, hs, _, hb⟩ := cutOption_some he
    rw [hs]
    exact hb
  · rw [cutOption, dif_neg he]
    rcases h with h | ⟨N, hN⟩
    · exact h.1.symm
    · obtain ⟨s, hok, hb, _, _⟩ := cutAt_of_recSplit t hN
      exact (he ⟨s, hok, hb⟩).elim
noncomputable abbrev sccIn {m : ℕ} (A : Fin m → Fin m → Bool) :=
  sIn m (encodeL A ++ encodeL (sccMc A))

noncomputable abbrev repsA {m : ℕ} (A : Fin m → Fin m → Bool) := repsL m (sccIn A)

noncomputable abbrev repAt {m : ℕ} (A : Fin m → Fin m → Bool)
    (c : Fin (blocksA A).length) : ℕ := (repsA A).getD c.1 0

noncomputable abbrev blockAt {m : ℕ} (A : Fin m → Fin m → Bool)
    (c : Fin (blocksA A).length) : List ℕ := (blocksA A).getD c.1 []

lemma repAt_mem {m : ℕ} (A : Fin m → Fin m → Bool)
    (c : Fin (blocksA A).length) : repAt A c ∈ repsA A := by
  have hc : c.1 < (repsA A).length := by simpa only [blocksA, List.length_map] using c.2
  rw [repAt, List.getD_eq_getElem _ _ hc]
  exact List.getElem_mem hc

lemma blockAt_eq {m : ℕ} (A : Fin m → Fin m → Bool)
    (c : Fin (blocksA A).length) :
    blockAt A c = (List.range m).filter (sccIn A (repAt A c)) := by
  have hc : c.1 < (repsA A).length := by simpa only [blocksA, List.length_map] using c.2
  rw [blockAt, List.getD_eq_getElem _ _ c.2, repAt, List.getD_eq_getElem _ _ hc]
  simp only [blocksA, List.getElem_map]

lemma repAt_injective {m : ℕ} (A : Fin m → Fin m → Bool) :
    Function.Injective (repAt A) := by
  intro c c' hc
  have h1 : c.1 < (repsA A).length := by simpa only [blocksA, List.length_map] using c.2
  have h2 : c'.1 < (repsA A).length := by simpa only [blocksA, List.length_map] using c'.2
  have hn : (repsA A).Nodup := List.nodup_range.filter _
  simp only [repAt, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hc
  exact Fin.ext (hn.getElem_inj_iff.mp hc)

lemma repAt_surjective_on {m : ℕ} (A : Fin m → Fin m → Bool) {u : ℕ}
    (hu : u ∈ repsA A) : ∃ c, repAt A c = u := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hu
  have hc : i < (blocksA A).length := by simpa only [blocksA, List.length_map] using hi
  exact ⟨⟨i, hc⟩, (List.getD_eq_getElem _ _ hi).trans he⟩

abbrev rootFin {m : ℕ} {A : Fin m → Fin m → Bool} {L : List (ℕ × List Bool)}
    (h : (blocksA A).length ≤ L.length) (c : Fin (blocksA A).length) : Fin L.length :=
  ⟨c.1, c.2.trans_le h⟩

lemma root_at {m : ℕ} (A : Fin m → Fin m → Bool) (L : List (ℕ × List Bool))
    (h : (blocksA A).length ≤ L.length) (hp : L.take (blocksA A).length = rootsA A)
    (c : Fin (blocksA A).length) :
    L.getD (rootFin h c).1 (0, []) = rootOf m (flatOf A) (blockAt A c) := by
  have hc : c.1 < L.length := c.2.trans_le h
  have hc' : c.1 < (L.take (blocksA A).length).length := by simp [List.length_take, c.2, hc]
  have hr : c.1 < (rootsA A).length := by simpa only [rootsA, List.length_map] using c.2
  have eq := congrArg (fun l : List (ℕ × List Bool) => l.getD c.1 (0, [])) hp
  rw [List.getD_eq_getElem _ _ hc', List.getElem_take,
    List.getD_eq_getElem _ _ hr] at eq
  rw [List.getD_eq_getElem _ _ hc, blockAt, List.getD_eq_getElem _ _ c.2]
  exact eq.trans (List.getElem_map ..)

def listEmb {m n : ℕ} (xs : List ℕ) (hn : n = xs.length)
    (hNd : xs.Nodup) (hm : ∀ u ∈ xs, u < m) : Fin n ↪ Fin m where
  toFun a := ⟨xs[a.1]'(by omega), hm _ (List.getElem_mem (by omega))⟩
  inj' a b h := Fin.ext (hNd.getElem_inj_iff.mp (congrArg Fin.val h))

lemma mem_listEmb {m n : ℕ} (xs : List ℕ) (hn : n = xs.length)
    (hNd : xs.Nodup) (hm : ∀ u ∈ xs, u < m) (v : Fin m) :
    v ∈ Set.range (listEmb xs hn hNd hm) ↔ v.1 ∈ xs := by
  constructor
  · rintro ⟨a, rfl⟩
    exact List.getElem_mem _
  · intro hv
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hv
    exact ⟨⟨i, by omega⟩, Fin.ext he⟩

lemma listEmb_bits {m n : ℕ} (xs : List ℕ) (hn : n = xs.length)
    (hNd : xs.Nodup) (hm : ∀ u ∈ xs, u < m) :
    (List.ofFn fun a => natA (listEmb xs hn hNd hm a).1).flatten = xs.flatMap natA := by
  subst n
  rw [flatMap_eq_flatten_map, map_eq_ofFn]
  rfl

noncomputable def rootEmb {m : ℕ} {A : Fin m → Fin m → Bool} {L : List (ℕ × List Bool)}
    (h : (blocksA A).length ≤ L.length) (hp : L.take (blocksA A).length = rootsA A)
    (c : Fin (blocksA A).length) : Fin (nodeSz L (rootFin h c)) ↪ Fin m :=
  listEmb (blockAt A c) (congrArg Prod.fst (root_at A L h hp c))
    (by rw [blockAt_eq]; exact List.nodup_range.filter _)
    (by rw [blockAt_eq]; exact fun u hu => ((mem_filter_range _ _).mp hu).1)

lemma rootEmb_range {m : ℕ} {A : Fin m → Fin m → Bool} {L : List (ℕ × List Bool)}
    (h : (blocksA A).length ≤ L.length) (hp : L.take (blocksA A).length = rootsA A)
    (c : Fin (blocksA A).length) (v : Fin m) :
    v ∈ Set.range (rootEmb h hp c) ↔ sccIn A (repAt A c) v.1 = true := by
  refine (mem_listEmb (blockAt A c) _ _ _ v).trans ?_
  rw [blockAt_eq, mem_filter_range]
  exact and_iff_right v.2

lemma mat_rootOf {m : ℕ} (A : Fin m → Fin m → Bool) (xs : List ℕ) (P : ℕ × List Bool)
    (hP : P = rootOf m (flatOf A) xs) (hm : ∀ u ∈ xs, u < m) (hNd : xs.Nodup) :
    (fun a b : Fin P.1 => mg P.1 P.2 a.1 b.1) =
      fun a b => A (listEmb xs (congrArg Prod.fst hP) hNd hm a)
        (listEmb xs (congrArg Prod.fst hP) hNd hm b) := by
  subst P
  funext a b
  exact (mg_flatMap_list xs (mg m (flatOf A)) a.1 b.1 a.2 b.2).trans
    (mg_flatOf A _ _ (hm _ (List.getElem_mem a.2)) (hm _ (List.getElem_mem b.2)))

lemma rootEmb_mat {m : ℕ} {A : Fin m → Fin m → Bool} {L : List (ℕ × List Bool)}
    (h : (blocksA A).length ≤ L.length) (hp : L.take (blocksA A).length = rootsA A)
    (c : Fin (blocksA A).length) :
    nodeMat L (rootFin h c) = fun a b => A (rootEmb h hp c a) (rootEmb h hp c b) :=
  mat_rootOf A (blockAt A c) _ (root_at A L h hp c) _ _
lemma node_encode (L : List (ℕ × List Bool)) (t : Fin L.length)
    (h : NodeOK (L.getD t.1 (0, []))) :
    encodeL (nodeMat L t) = encN (L.getD t.1 (0, [])) := by
  unfold encN
  rw [encodeL_eq, flatOf_mg _ _ h.1]

noncomputable def workState {m : ℕ} (A : Fin m → Fin m → Bool) : WSt :=
  (List.range (3 * m + 3)).foldl (stepW (3 * m + 3)) (rootsA A, [])

lemma map_eq_ofFn_getD {α β : Type*} (xs : List α) (d : α) (f : α → β) :
    xs.map f = List.ofFn (fun t : Fin xs.length => f (xs.getD t.1 d)) := by
  rw [map_eq_ofFn]
  apply congrArg List.ofFn
  funext t
  rw [List.getD_eq_getElem _ _ t.2]

lemma core_output {m : ℕ} (A : Fin m → Fin m → Bool) :
    let L := (workState A).1
    let R := (workState A).2
    splitAlg (encodeL A ++ encodeL (sccMc A)) =
      true :: (delim (encodeL A ++ natA L.length ++ natA (blocksA A).length ++
        (List.ofFn fun t : Fin L.length => natA (nodeSz L t)).flatten ++
        (List.ofFn fun t : Fin L.length => encN (L.getD t.1 (0, [])) ++ R.getD t.1 [false]).flatten ++
        (List.ofFn fun c : Fin (blocksA A).length => natA c.1 ++ (blockAt A c).flatMap natA).flatten) ++
        (List.ofFn fun t : Fin L.length => delim (encN (L.getD t.1 (0, [])))).flatten) := by
  dsimp only
  rw [splitAlg_sccOut]
  unfold core
  dsimp only
  rw [core_FA]
  let L := (workState A).1
  let R := (workState A).2
  change true :: (delim (encodeL A ++ natA L.length ++ natA (blocksA A).length ++
    (L.map fun nd => natA nd.1).flatten ++
    ((List.range L.length).map fun t => encN (L.getD t (0, [])) ++ R.getD t [false]).flatten ++
    ((List.range (blocksA A).length).map fun c =>
      natA c ++ ((blocksA A).getD c []).flatMap natA).flatten) ++
    (L.map fun nd => delim (encN nd)).flatten) = _
  rw [map_eq_ofFn_getD L (0, []) (fun nd => natA nd.1),
    map_eq_ofFn_getD L (0, []) (fun nd => delim (encN nd))]
  simp only [map_range_eq_ofFn]
  rfl

end OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2

open OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro m A hm hd hm2 hcov
  let L := (workState A).1
  let R := (workState A).2
  have hi : Inv (3 * m + 3) (rootsA A) (3 * m + 3) (workState A) := alg_inv A hd
  have hr : R.length = L.length := (inv_final _ _ _ hi).1
  obtain ⟨_, hpLen, hp, hn, hrec, hchild, _⟩ := hi
  have h : (blocksA A).length ≤ L.length := by simpa only [rootsA, List.length_map] using hpLen
  have hp' : L.take (blocksA A).length = rootsA A := by simpa only [rootsA, List.length_map] using hp
  have hn' (t : Fin L.length) : NodeOK (L.getD t.1 (0, [])) := hn t.1 t.2
  have hrec' (t : Fin L.length) : RecOK L R t.1 := hrec t.1 (hr.symm ▸ t.2)
  refine ⟨?D, ?valid, ?output⟩
  case D =>
    constructor
    case N => exact L.length
    case r => exact (blocksA A).length
    case sz => exact nodeSz L
    case nd => exact nodeMat L
    case sid => exact rootFin h
    case emb => exact rootEmb h hp'
    case spl =>
      intro t
      refine (cutOption L R t).map (fun s => ?_)
      constructor
      case i1 => exact s.i1
      case i2 => exact s.i2
      case inX => exact s.cut.inX
      case w => exact s.cut.w
      case e1 => exact s.cut.e1
      case w1 => exact s.cut.w1
      case e2 => exact s.cut.e2
      case w2 => exact s.cut.w2
  case valid =>
    refine ⟨?coverage, ?components, ?matrix, ?parents, ?unique, ?diag, ?stops⟩
    case coverage =>
      intro v
      obtain ⟨u, hu, huv⟩ := reps_cover m (sccIn A) (sIn_refl A) (sIn_symm A) (sIn_trans A) v.1 v.2
      obtain ⟨c, hc⟩ := repAt_surjective_on A hu
      exact ⟨c, (rootEmb_range h hp' c v).mpr (by simpa only [hc] using huv)⟩
    case components =>
      classical
      intro c
      have hu := ((mem_repsL m (sccIn A)).mp (repAt_mem A c)).1
      refine ⟨⟨repAt A c, hu⟩, fun v => ?_⟩
      change _ ↔ v ∈ Set.range (rootEmb h hp' c)
      rw [rootEmb_range]
      have he : sccIn A (repAt A c) v.1 = sccMc A ⟨repAt A c, hu⟩ v :=
        sIn_eq A (repAt A c) v.1 hu v.2
      rw [he]
      exact decide_eq_true_iff.symm
    case matrix =>
      exact rootEmb_mat h hp'
    case parents =>
      intro t
      by_cases ht : t.1 < (blocksA A).length
      · exact Or.inl ⟨⟨t.1, ht⟩, Fin.ext rfl⟩
      · have ht' : (rootsA A).length ≤ t.1 := by simpa only [rootsA, List.length_map] using Nat.le_of_not_gt ht
        obtain ⟨p, N, hpN, hps, htN⟩ := hchild t.1 ht' t.2
        let p' : Fin L.length := ⟨p, hr ▸ hpN⟩
        obtain ⟨s, hok, _, hi1, hi2⟩ := cutAt_of_recSplit p' hps
        have htS : t = s.i1 ∨ t = s.i2 := htN.imp (fun he => Fin.ext (he.trans hi1.symm))
          (fun he => Fin.ext (he.trans hi2.symm))
        exact Or.inr ⟨p', s.i1, s.i2, s.cut.inX, s.cut.w, s.cut.e1, s.cut.w1,
          s.cut.e2, s.cut.w2, hok.1, hok.2.1, htS, hok.2.2⟩
    case unique =>
      intro c c' a b hab
      let v := rootEmb h hp' c a
      have hv1 := (rootEmb_range h hp' c v).mp ⟨a, rfl⟩
      have hv2 := (rootEmb_range h hp' c' v).mp ⟨b, hab.symm⟩
      exact repAt_injective A (reps_unique m (sccIn A) (sIn_symm A) (sIn_trans A)
        _ _ v.1 (repAt_mem A c) (repAt_mem A c') v.2 hv1 hv2)
    case diag =>
      exact fun t i => (hn' t).2 i.1 i.2
    case stops =>
      intro t
      rcases hrec' t with ⟨_, hsmall | h2⟩ | ⟨N, hN⟩
      · exact Or.inl hsmall
      · by_cases hsmall : nodeSz L t ≤ 3
        · exact Or.inl hsmall
        · have hlarge : 4 ≤ nodeSz L t := by omega
          exact Or.inr (Or.inl ⟨hlarge, (badPairs_nil_iff _ _).mp h2⟩)
      · obtain ⟨s, hok, hb, _, _⟩ := cutAt_of_recSplit t hN
        obtain ⟨q, hq, hqOK, _⟩ := cutOption_some ⟨s, hok, hb⟩
        refine Or.inr (Or.inr ⟨?child, ?eq, ?valid⟩)
        case child =>
          constructor
          case i1 => exact q.i1
          case i2 => exact q.i2
          case inX => exact q.cut.inX
          case w => exact q.cut.w
          case e1 => exact q.cut.e1
          case w1 => exact q.cut.w1
          case e2 => exact q.cut.e2
          case w2 => exact q.cut.w2
        case eq =>
          change Option.map _ (cutOption L R t) = _
          rw [hq]
          rfl
        case valid => exact hqOK
  case output =>
    have hbits (t : Fin L.length) := cutOption_bits t (hrec' t)
    have henc (t : Fin L.length) := node_encode L t (hn' t)
    have hemb (c : Fin (blocksA A).length) :
        (List.ofFn fun a => natA (rootEmb h hp' c a).1).flatten = (blockAt A c).flatMap natA :=
      listEmb_bits _ _ _ _
    change splitAlg (encodeL A ++ encodeL (sccMc A)) = _
    rw [core_output A]
    change true :: (delim (encodeL A ++ natA L.length ++ natA (blocksA A).length ++
      (List.ofFn fun t : Fin L.length => natA (nodeSz L t)).flatten ++
      (List.ofFn fun t : Fin L.length =>
        encN (L.getD t.1 (0, [])) ++ R.getD t.1 [false]).flatten ++
      (List.ofFn fun c : Fin (blocksA A).length => natA c.1 ++ (blockAt A c).flatMap natA).flatten) ++
      (List.ofFn fun t : Fin L.length => delim (encN (L.getD t.1 (0, [])))).flatten) = _
    simp only [← henc, ← hemb]
    apply congrArg (List.cons true)
    change _ = delim _ ++
      ((List.ofFn fun t : Fin L.length => encodeL (nodeMat L t)).map delim).flatten
    rw [List.map_ofFn]
    apply congrArg (fun ctx => delim ctx ++
      (List.ofFn fun t : Fin L.length => delim (encodeL (nodeMat L t))).flatten)
    change _ = encodeL A ++ natA L.length ++ natA (blocksA A).length ++
      (List.ofFn fun t : Fin L.length => natA (nodeSz L t)).flatten ++
      (List.ofFn fun t : Fin L.length => encodeL (nodeMat L t) ++ _).flatten ++
      (List.ofFn fun c : Fin (blocksA A).length =>
        natA c.1 ++ (List.ofFn fun a => natA (rootEmb h hp' c a).1).flatten).flatten
    apply congrArg (fun xs : List (List Bool) => encodeL A ++ natA L.length ++ natA (blocksA A).length ++
      (List.ofFn fun t : Fin L.length => natA (nodeSz L t)).flatten ++ xs.flatten ++
      (List.ofFn fun c : Fin (blocksA A).length =>
        natA c.1 ++ (List.ofFn fun a => natA (rootEmb h hp' c a).1).flatten).flatten)
    apply congrArg List.ofFn
    funext t
    apply congrArg (fun bits => encodeL (nodeMat L t) ++ bits)
    rw [← hbits t]
    dsimp only
    cases cutOption L R t <;> rfl
