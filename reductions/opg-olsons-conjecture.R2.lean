import OMAStatements.S_opg_olsons_conjecture

-- Reduction opg-olsons-conjecture.R2 of Olson's Conjecture
-- Credit: @a458312

/-! # Ordered product-one subsequences via central extensions

Based on the prime-kernel argument of Guoqing Wang, *A Proof of Olson's
Conjecture on the Erdős–Ginzburg–Ziv Theorem*, Theorem 2.1 and Lemmas
2.2–2.4 (Hexagon 2612.10229v1, December 28, 2026).
Source: https://hexagonmath.org/2612.10229v1

We treat central kernels. This allows one fixed return per short window,
avoiding weighted gaps, inverse sumset theory and any computation. On a
circle with few attainable products, deleting a flexible interval reduces
their number. All terminal circles have the same colour. A suitable
deletion therefore realizes its power in the initial circle. For a kernel
of prime order p, the p-th power equals one. This proves Olson's ordered
conclusion for every finite nilpotent group. No claim about the remaining
groups or the computational parts of the preprint is used.

The remaining obligations all concern centerless groups. Induction on
order allows a sharp quotient bound in each. We isolate normal kernels
of odd prime order, minimal normal elementary abelian kernels of higher
rank, and groups with no nontrivial abelian normal subgroup.
-/

open List

namespace OlsonCentral

variable {A C : Type*}

/-- A change of cut on a circular word. -/
theorem cut {l r : List A} (h : l ~r r) :
    ∃ x y, l = x ++ y ∧ r = y ++ x := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨l.take (i % l.length), l.drop (i % l.length),
    (take_append_drop _ _).symm, rotate_eq_drop_append_take_mod⟩

theorem short_prefix {a b c d : List A} (h : a ++ b = c ++ d)
    (le : a.length ≤ c.length) : ∃ t, c = a ++ t ∧ b = t ++ d := by
  rcases append_eq_append_iff.mp h with yes | ⟨t,rfl,rfl⟩
  · exact yes
  · simp only [length_append] at le
    have e : t = [] := length_eq_zero_iff.mp (by omega)
    subst t
    exact ⟨[], by simp, by simp⟩

/-- Two arcs, one no longer than the other or its complement, are either
disjoint, nested, or meet along one of two possible ends. The factorizations
remember the positions, including when some of the letters are equal. -/
theorem arcs {u v a b : List A} (rot : u ++ v ~r a ++ b)
    (ha : a.length ≤ u.length) (hb : a.length ≤ v.length) :
    (∃ x y, v = x ++ a ++ y ∧ b = y ++ u ++ x) ∨
    (∃ x y, u = x ++ a ++ y ∧ b = y ++ v ++ x) ∨
    (∃ x y z t, y ≠ [] ∧ u = x ++ y ∧ v = z ++ t ∧ a = y ++ z ∧ b = t ++ x) ∨
    (∃ x y z t, y ≠ [] ∧ a = x ++ y ∧ b = z ++ t ∧ u = y ++ z ∧ v = t ++ x) := by
  obtain ⟨l,r,h,g⟩ := cut rot
  rcases append_eq_append_iff.mp h with ⟨m,rfl,rfl⟩ | ⟨m,rfl,rfl⟩
  · rcases append_eq_append_iff.mp g with ⟨t,rfl,rfl⟩ | ⟨t,rfl,ht⟩
    · exact .inl ⟨m,t,by simp [append_assoc],by simp [append_assoc]⟩
    · simp only [length_append] at ha
      obtain ⟨z,rfl,rfl⟩ := short_prefix ht.symm (by omega)
      by_cases er : r = []
      · subst r
        exact .inr (.inl ⟨[],z,by simp,by simp⟩)
      · by_cases et : t = []
        · subst t
          exact .inl ⟨m,[],by simp,by simp⟩
        · exact .inr (.inr (.inr ⟨r,t,z,m,et,rfl,rfl,rfl,rfl⟩))
  · rw [append_assoc] at g
    rcases append_eq_append_iff.mp g with ⟨t,rfl,rfl⟩ | ⟨t,rfl,ht⟩
    · exact .inr (.inl ⟨l,t,by simp [append_assoc],by simp [append_assoc]⟩)
    · simp only [length_append] at hb
      obtain ⟨z,rfl,rfl⟩ := short_prefix ht.symm (by omega)
      by_cases em : m = []
      · subst m
        exact .inl ⟨[],z,by simp,by simp⟩
      · exact .inr (.inr (.inl ⟨l,m,t,z,em,rfl,rfl,rfl,rfl⟩))

end OlsonCentral

namespace OlsonCentral

variable {A C : Type*}

/-- If one can remove a second, disjoint arc after either of two first
moves, the two resulting shorter circles differ only in their cuts. -/
theorem disjoint_moves {P : List A → Prop} {g : List A → C}
    {u v a b : List A} (hu : P u) (ha : P a)
    (hv : ∀ i j, v ~r i ++ j → P i → ∀ t, t ~r j → g v = g t)
    (hb : ∀ i j, b ~r i ++ j → P i → ∀ t, t ~r j → g b = g t)
    (dis : ∃ x y, v = x ++ a ++ y ∧ b = y ++ u ++ x) : g v = g b := by
  obtain ⟨x,y,rfl,rfl⟩ := dis
  have rv : x ++ a ++ y ~r a ++ (y ++ x) := by
    simpa only [append_assoc] using (isRotated_append (l := x) (l' := a ++ y))
  have rb : y ++ u ++ x ~r u ++ (x ++ y) := by
    simpa only [append_assoc] using (isRotated_append (l := y) (l' := u ++ x))
  exact (hv a _ rv ha _ isRotated_append).trans
    (hb u _ rb hu _ (IsRotated.refl _)).symm

/-- A flexible arc cannot be wholly inside a rigid arc. Hence a rigid arc
missing at most s letters of the old circle still covers all but at most
s letters of the shorter circle, possibly after trimming an end. -/
theorem trim_rigid {s : ℕ} {u v a b : List A} (rot : u ++ v ~r a ++ b)
    (hu : u.length = s+1) (ha : a.length ≤ s) (hv : s ≤ v.length)
    (h : ¬ u <:+: b) : ∃ z, z <:+: b ∧ z <:+: v ∧ v.length ≤ z.length + s := by
  rcases arcs rot (by omega) (by omega) with
    ⟨x,y,_,rfl⟩ | ⟨x,y,_,rfl⟩ | ⟨x,y,z,t,hy,rfl,rfl,rfl,rfl⟩ |
    ⟨x,y,z,t,hy,rfl,rfl,rfl,rfl⟩
  · exact (h (infix_append _ _ _)).elim
  · exact ⟨v,infix_append _ _ _,by rfl,by omega⟩
  · refine ⟨t,infix_append_left,infix_append_right,?_⟩
    simp only [length_append] at ha ⊢
    omega
  · refine ⟨t,infix_append_right,infix_append_left,?_⟩
    simp only [length_append] at ha ⊢
    omega

end OlsonCentral

namespace OlsonCentral

variable {A C : Type*}

/-- In the overlapping case, either the common remainder contains a third
move disjoint from both, or it is a long rigid arc in both successors. -/
theorem overlap_moves {s : ℕ} {P : List A → Prop} {g f : List A → C}
    {w x y z t : List A}
    (size : ∀ i, P i → i.length = s+1)
    (hu : P (x ++ y)) (ha : P (y ++ z)) (hy : y ≠ [])
    (r : w ~r (x ++ y) ++ (z ++ t)) (r' : w ~r (y ++ z) ++ (t ++ x))
    (move : ∀ u v, w ~r u ++ v → P u →
      ∀ i j, v ~r i ++ j → P i → ∀ k, k ~r j → g v = g k)
    (rigid : ∀ u v, w ~r u ++ v → P u →
      ∀ a, a <:+: v → v.length ≤ a.length + s →
      (∀ i, i <:+: a → ¬ P i) → g v = f a) :
    g (z ++ t) = g (t ++ x) := by
  by_cases h : ∃ i, i <:+: t ∧ P i
  · obtain ⟨i,⟨l,b,ht⟩,hi⟩ := h
    subst t
    let j := b ++ x ++ y ++ z ++ l
    have rj : w ~r i ++ j := by
      apply r.trans
      simpa only [j,append_assoc] using
        (isRotated_append (l := x ++ y ++ z ++ l) (l' := i ++ b))
    have ev := disjoint_moves hu hi (move _ _ r hu) (move _ _ rj hi)
      ⟨z ++ l,b,by simp [append_assoc],by simp [j,append_assoc]⟩
    have eb := disjoint_moves ha hi (move _ _ r' ha) (move _ _ rj hi)
      ⟨l,b ++ x,by simp [append_assoc],by simp [j,append_assoc]⟩
    exact ev.trans eb.symm
  · have nt : ∀ i, i <:+: t → ¬ P i := fun i ht hi => h ⟨i,ht,hi⟩
    have hx := size _ hu
    have hz := size _ ha
    have hp : 0 < y.length := length_pos_iff.mpr hy
    simp only [length_append] at hx hz
    exact (rigid _ _ r hu t infix_append_right (by rw [length_append];omega) nt).trans
      (rigid _ _ r' ha t infix_append_left (by rw [length_append];omega) nt).symm

theorem agree_moves {s : ℕ} {P : List A → Prop} {g f : List A → C}
    {w u v a b : List A}
    (size : ∀ i, P i → i.length = s+1)
    (bound : ∀ i j, w ~r i ++ j → P i → s+1 ≤ j.length)
    (move : ∀ i j, w ~r i ++ j → P i →
      ∀ e d, j ~r e ++ d → P e → ∀ k, k ~r d → g j = g k)
    (rigid : ∀ i j, w ~r i ++ j → P i →
      ∀ t, t <:+: j → j.length ≤ t.length + s →
      (∀ e, e <:+: t → ¬ P e) → g j = f t)
    (r : w ~r u ++ v) (hu : P u) (r' : w ~r a ++ b) (ha : P a) : g v = g b := by
  have lu := size _ hu
  have la := size _ ha
  have lv := bound _ _ r hu
  rcases arcs (r.symm.trans r') (by omega) (by omega) with
    dis | ⟨x,y,rfl,rfl⟩ | ⟨x,y,z,t,hy,rfl,rfl,rfl,rfl⟩ |
    ⟨x,y,z,t,hy,rfl,rfl,rfl,rfl⟩
  · exact disjoint_moves hu ha (move _ _ r hu) (move _ _ r' ha) dis
  · simp only [length_append] at lu
    have ex : x = [] := length_eq_zero_iff.mp (by omega)
    have ey : y = [] := length_eq_zero_iff.mp (by omega)
    simp [ex,ey]
  · exact overlap_moves size hu ha hy r r' move rigid
  · exact (overlap_moves size ha hu hy r' r move rigid).symm

end OlsonCentral

namespace OlsonCentral

variable {A C : Type*}

/-- Sliding the window through an interval with no change of colour. -/
theorem flat_colour {s : ℕ} {f : List A → C} {w : List A}
    (flat : ∀ i, i <:+: w → ¬ (i.length = s+1 ∧ f (i.take s) ≠ f i.tail))
    {a : List A} (ha : a <:+: w) (la : a.length = s) :
    f (w.take s) = f a := by
  obtain ⟨l,r,rfl⟩ := ha
  induction l with
  | nil =>
    simp only [nil_append]
    rw [take_append_of_le_length (by omega : s ≤ a.length)]
    rw [← la,take_length]
  | cons x l ih =>
    let z := l ++ a ++ r
    have hz : s ≤ z.length := by simp only [z,length_append];omega
    change ∀ i, i <:+: x :: z → _ at flat
    have t : x :: z.take s <:+: x :: z := by
      simpa only [take_succ_cons] using (take_prefix (s+1) (x::z)).isInfix
    have ht := flat _ t
    have lt : (x :: z.take s).length = s+1 := by
      simp only [length_cons,length_take,min_eq_left hz]
    have eq : f ((x :: z.take s).take s) = f (z.take s) :=
      Classical.byContradiction fun neq => ht ⟨lt,neq⟩
    rw [← take_succ_cons, take_take, min_eq_left (by omega)] at eq
    exact eq.trans (ih (fun i hi => flat i (infix_cons hi)))

theorem long_rigid {s : ℕ} {f : List A → C} {w v a b : List A}
    (r : w ++ v ~r a ++ b)
    (hu : w.length = s+1 ∧ f (w.take s) ≠ f w.tail)
    (ha : a.length ≤ s) (hv : s+s ≤ v.length)
    (flat : ∀ i, i <:+: b → ¬ (i.length = s+1 ∧ f (i.take s) ≠ f i.tail))
    {c : C}
    (short : ∀ t, t <:+: v → v.length ≤ t.length + s →
      (∀ i, i <:+: t → ¬ (i.length = s+1 ∧ f (i.take s) ≠ f i.tail)) →
      c = f (t.take s)) : c = f (b.take s) := by
  obtain ⟨t,tb,tv,lv⟩ := trim_rigid r hu.1 ha (by omega) (fun h => flat _ h hu)
  have st : s ≤ t.length := by omega
  have ht := short t tv lv (fun i h => flat i (h.trans tb))
  exact ht.trans (flat_colour flat ((take_prefix s t).isInfix.trans tb)
    (by rw [length_take,min_eq_left st])).symm

end OlsonCentral

namespace OlsonCentral

variable {A C : Type*}

/-- Choose one legal move at a time until the colour of the windows is
constant. The result will not depend on these choices on the words we use. -/
theorem terminal_exists (s : ℕ) (f : List A → C) :
    ∃ g : List A → C, ∀ w,
      (∃ u v, w ~r u ++ v ∧ (u.length = s+1 ∧ f (u.take s) ≠ f u.tail) ∧ g w = g v) ∨
      (g w = f (w.take s) ∧ ∀ u v, w ~r u ++ v →
        ¬ (u.length = s+1 ∧ f (u.take s) ≠ f u.tail)) := by
  classical
  let R := measure (List.length (α := A))
  let legal (w v : List A) := v.length < w.length ∧
    ∃ u, w ~r u ++ v ∧ (u.length = s+1 ∧ f (u.take s) ≠ f u.tail)
  let F : (w : List A) → ((v : List A) → R.rel v w → C) → C :=
    fun w nextStep => if h : ∃ v, legal w v then nextStep h.choose h.choose_spec.1 else f (w.take s)
  let g := R.wf.fix (C := fun _ => C) F
  refine ⟨g,fun w => ?_⟩
  have eq : g w = F w (fun v _ => g v) := WellFounded.fix_eq _ _ _
  dsimp only [F] at eq
  split at eq
  · rename_i h
    obtain ⟨u,r,hu⟩ := h.choose_spec.2
    exact .inl ⟨u,h.choose,r,hu,eq⟩
  · rename_i h
    refine .inr ⟨eq,fun u v r hu => ?_⟩
    have e := r.perm.length_eq
    rw [length_append,hu.1] at e
    exact h ⟨v,by omega,u,r,hu⟩

end OlsonCentral

namespace OlsonCentral

variable {A C : Type*}

/-- Propagation of a condition on the colours, one letter at a time. -/
theorem slide {s : ℕ} {f : List A → C} {w : List A} {P : C → Prop}
    (len : s < w.length) (first : P (f (w.take s)))
    (step : ∀ u v, w ~r u ++ v → u.length = s+1 → P (f (u.take s)) → P (f u.tail))
    {z : List A} (hz : w ~r z) : P (f (z.take s)) := by
  obtain ⟨i,rfl⟩ := hz
  induction i with
  | zero => simpa only [rotate_zero] using first
  | succ i ih =>
    rw [← rotate_rotate w i 1]
    have h : w ~r w.rotate i := ⟨i,rfl⟩
    have le : s < (w.rotate i).length := by simpa only [length_rotate] using len
    generalize w.rotate i = t at *
    rcases t with _|⟨a,l⟩
    · simp at le
    have sl : s ≤ l.length := by simpa using le
    have r : w ~r (a::l.take s) ++ l.drop s := by simpa using h
    have eq : ((a::l.take s).take s) = (a::l).take s := by
      rw [← take_succ_cons,take_take,min_eq_left (by omega)]
    have n : (a::l.take s).length = s+1 := by simp [sl]
    have ht := step _ _ r n (by rw [eq]; exact ih)
    rw [rotate_cons_succ,rotate_zero,take_append_of_le_length sl]
    exact ht

theorem no_move {s : ℕ} {f : List A → C} {w : List A}
    (len : s < w.length)
    (stop : ∀ u v, w ~r u ++ v → ¬ (u.length = s+1 ∧ f (u.take s) ≠ f u.tail))
    {a b : List A} (r : w ~r a ++ b) (hb : s ≤ b.length) :
    f (w.take s) = f (b.take s) := by
  have eq := slide (f := f) (P := fun c => f (w.take s) = c) len rfl
    (fun u v hr hu e => e.trans (Classical.byContradiction fun ne => stop u v hr ⟨hu,ne⟩))
    (r.trans isRotated_append)
  rwa [take_append_of_le_length hb] at eq

end OlsonCentral

namespace OlsonCentral

variable {A C : Type*}

/-- On a class of circles closed under deletion of a flexible arc and
bounded below in length, all possible choices lead to the same colour. -/
theorem confluence {s : ℕ} {f g : List A → C} {R : List A → Prop}
    (term : ∀ w,
      (∃ u v, w ~r u ++ v ∧ (u.length = s+1 ∧ f (u.take s) ≠ f u.tail) ∧ g w = g v) ∨
      (g w = f (w.take s) ∧ ∀ u v, w ~r u ++ v →
        ¬ (u.length = s+1 ∧ f (u.take s) ≠ f u.tail)))
    (bound : ∀ w, R w → s+s+1 ≤ w.length)
    (close : ∀ w, R w → ∀ u v, w ~r u ++ v →
      (u.length = s+1 ∧ f (u.take s) ≠ f u.tail) → R v) (w : List A) (rw' : R w) :
    (∀ i j, w ~r i ++ j → (i.length = s+1 ∧ f (i.take s) ≠ f i.tail) →
      ∀ k, k ~r j → g w = g k) ∧
    (∀ t, t <:+: w → w.length ≤ t.length + s →
      (∀ e, e <:+: t → ¬ (e.length = s+1 ∧ f (e.take s) ≠ f e.tail)) →
      g w = f (t.take s)) ∧ (∀ t, w ~r t → g w = g t) := by
  induction w using (measure (List.length (α := A))).wf.induction with
  | h w ih =>
    let P (i : List A) := i.length = s+1 ∧ f (i.take s) ≠ f i.tail
    have bw := bound w rw'
    have dec : ∀ i j, w ~r i ++ j → P i → j.length < w.length := by
      intro i j r h
      have e := r.perm.length_eq
      rw [length_append,h.1] at e
      omega
    have nxt := fun i j (r : w ~r i ++ j) (h : P i) =>
      ih j (dec i j r h) (close w rw' i j r h)
    have bv := fun i j (r : w ~r i ++ j) (h : P i) =>
      bound j (close w rw' i j r h)
    have agree : ∀ {u v a b}, w ~r u ++ v → P u → w ~r a ++ b → P a → g v = g b :=
      fun {_ _ _ _} => agree_moves (s := s) (P := P) (w := w) (g := g)
      (f := fun t => f (t.take s)) (fun _ h => h.1)
      (fun i j r h => by have := bv i j r h; omega)
      (fun i j r h => (nxt i j r h).1)
      (fun i j r h => (nxt i j r h).2.1)
    have rotRig : ∀ a b, w ~r a ++ b → a.length ≤ s →
        (∀ e, e <:+: b → ¬ P e) → g w = f (b.take s) := by
      intro a b r la flat
      rcases term w with ⟨i,j,rij,hij,eq⟩ | ⟨eq,stop⟩
      · rw [eq]
        exact long_rigid (rij.symm.trans r) hij la (by have := bv i j rij hij;omega)
          flat (nxt i j rij hij).2.1
      · have e := r.perm.length_eq
        rw [length_append] at e
        exact eq.trans (no_move (by omega) stop r (by omega))
    have moves : ∀ i j, w ~r i ++ j → P i → ∀ k, k ~r j → g w = g k := by
      intro i j r h k rk
      rcases term w with ⟨u,v,ru,hu,eq⟩ | ⟨_,stop⟩
      · exact eq.trans ((agree ru hu r h).trans ((nxt i j r h).2.2 k rk.symm))
      · exact (stop i j r h).elim
    refine ⟨moves,?_,?_⟩
    · rintro t ⟨x,y,rfl⟩ lt flat
      have r : x ++ t ++ y ~r (y ++ x) ++ t := by
        simpa only [append_assoc] using (isRotated_append (l := x ++ t) (l' := y))
      exact rotRig _ _ r (by simp only [length_append] at lt ⊢;omega) flat
    · intro t rt
      rcases term t with ⟨u,v,ru,hu,eq⟩ | ⟨eq,stop⟩
      · exact (moves u v (rt.trans ru) hu v (IsRotated.refl _)).trans eq.symm
      · have flat : ∀ i, i <:+: t → ¬ P i := by
          rintro i ⟨x,y,rfl⟩
          apply stop i (y ++ x)
          simpa only [append_assoc] using (isRotated_append (l := x) (l' := i ++ y))
        exact (rotRig [] t (by simpa only [nil_append] using rt) (by simp) flat).trans eq.symm

end OlsonCentral

namespace OlsonCentral

variable {A C : Type*}

/-- If no change of colour crosses a given cut, a window of a
specified colour can be slid off that cut. -/
theorem off_cut {s : ℕ} {f : List A → C} {w : List A}
    (len : s < w.length) (flat : ∀ u v, w ~r u ++ v → v <:+: w →
      u.length = s+1 → f (u.take s) = f u.tail)
    {z : List A} (hz : w ~r z) :
    ∃ t, t <:+: w ∧ t.length = s ∧ f t = f (z.take s) := by
  obtain ⟨a,b,e,rfl⟩ := cut hz
  clear hz
  induction b generalizing a with
  | nil =>
    simp only [append_nil] at e
    subst a
    exact ⟨w.take s,(take_prefix _ _).isInfix,by simp [len.le],by simp⟩
  | cons x b ih =>
    by_cases h : s ≤ b.length+1
    · have h' : s ≤ (x::b).length := h
      rw [take_append_of_le_length h']
      exact ⟨_,(take_prefix _ _).isInfix.trans (e ▸ infix_append_right),
        by rw [length_take,min_eq_left h'],rfl⟩
    have le : s ≤ (b ++ a).length := by
      rw [e,length_append,length_cons] at len
      rw [length_append]
      omega
    let u := x :: (b ++ a).take s
    let v := (b ++ a).drop s
    have hv : v <:+: w := by
      rw [e]
      have hv' : v = a.drop (s - b.length) := by
        simp only [v,drop_append,drop_eq_nil_of_le (by omega : b.length ≤ s),nil_append]
      rw [hv']
      exact (drop_suffix _ _).isInfix.trans infix_append_left
    have r : w ~r u ++ v := by
      rw [e]
      simpa only [u,v,cons_append,take_append_drop] using
        (isRotated_append (l := a) (l' := x::b))
    have step := flat u v r hv (by simp only [u,length_cons,length_take,min_eq_left le])
    have e' : w = (a ++ [x]) ++ b := by simp [e]
    obtain ⟨t,ht,lt,eq⟩ := ih (a ++ [x]) e'
    rw [← append_assoc,take_append_of_le_length le] at eq
    refine ⟨t,ht,lt,eq.trans ?_⟩
    dsimp only [u,tail_cons] at step
    rw [← take_succ_cons,take_take,min_eq_left (by omega)] at step
    exact step.symm

end OlsonCentral

namespace OlsonCentral

variable {A C : Type*}

/-- A linear window of the terminal colour exists at every cut. -/
theorem good_window {s : ℕ} {f g : List A → C} {R : List A → Prop}
    (term : ∀ w,
      (∃ u v, w ~r u ++ v ∧ (u.length = s+1 ∧ f (u.take s) ≠ f u.tail) ∧ g w = g v) ∨
      (g w = f (w.take s) ∧ ∀ u v, w ~r u ++ v →
        ¬ (u.length = s+1 ∧ f (u.take s) ≠ f u.tail)))
    (bound : ∀ w, R w → s+s+1 ≤ w.length)
    (close : ∀ w, R w → ∀ u v, w ~r u ++ v →
      (u.length = s+1 ∧ f (u.take s) ≠ f u.tail) → R v) (w : List A) (rw' : R w) :
    ∃ t, t <:+: w ∧ t.length = s ∧ f t = g w := by
  induction w using (measure (List.length (α := A))).wf.induction with
  | h w ih =>
    have bw := bound w rw'
    have mv := (confluence term bound close w rw').1
    have nextWin : ∀ u v, w ~r u ++ v →
        (u.length = s+1 ∧ f (u.take s) ≠ f u.tail) →
        ∃ t, t <:+: v ∧ t.length = s ∧ f t = g w := by
      intro u v r hu
      have e := r.perm.length_eq
      rw [length_append,hu.1] at e
      rw [mv u v r hu v (IsRotated.refl _)]
      exact ih v (by change v.length < w.length;omega) (close w rw' u v r hu)
    by_cases h : ∃ u v, w ~r u ++ v ∧
        (u.length = s+1 ∧ f (u.take s) ≠ f u.tail) ∧ v <:+: w
    · obtain ⟨u,v,r,hu,hv⟩ := h
      obtain ⟨t,tv,lt,ht⟩ := nextWin u v r hu
      exact ⟨t,tv.trans hv,lt,ht⟩
    have flat : ∀ u v, w ~r u ++ v → v <:+: w →
        u.length = s+1 → f (u.take s) = f u.tail := by
      intro u v r hv lu
      by_contra ne
      exact h ⟨u,v,r,⟨lu,ne⟩,hv⟩
    rcases term w with ⟨u,v,r,hu,_⟩ | ⟨eq,_⟩
    · obtain ⟨t,⟨a,b,rfl⟩,lt,ht⟩ := nextWin u v r hu
      have rt : w ~r t ++ (b ++ u ++ a) := by
        apply r.trans
        simpa only [append_assoc] using (isRotated_append (l := u ++ a) (l' := t ++ b))
      obtain ⟨z,hz,lz,ez⟩ := off_cut (by omega) flat rt
      rw [take_append_of_le_length (by omega : s ≤ t.length),
        show t.take s = t by rw [← lt,take_length]] at ez
      exact ⟨z,hz,lz,ez.trans ht⟩
    · exact ⟨w.take s,(take_prefix _ _).isInfix,by rw [length_take,min_eq_left (by omega)],eq.symm⟩

/-- Either a move starts at a window of colour c, or every window has
colour c. -/
theorem move_or_all {s : ℕ} {f : List A → C} {w : List A} {c : C}
    (len : s < w.length) (good : ∃ t, t <:+: w ∧ t.length = s ∧ f t = c) :
    (∃ u v, w ~r u ++ v ∧ (u.length = s+1 ∧ f (u.take s) ≠ f u.tail) ∧
      f (u.take s) = c) ∨ (∀ t, t <:+: w → t.length = s → f t = c) := by
  apply or_iff_not_imp_left.mpr
  intro no
  obtain ⟨a,⟨l,r,rfl⟩,la,ea⟩ := good
  let z := a ++ (r ++ l)
  have rz : l ++ a ++ r ~r z := by
    simpa only [z,append_assoc] using (isRotated_append (l := l) (l' := a ++ r))
  have start : f (z.take s) = c := by
    dsimp only [z]
    rw [← la,take_append_of_le_length le_rfl,take_length,ea]
  have nextStep : ∀ u v, z ~r u ++ v → u.length = s+1 →
      f (u.take s) = c → f u.tail = c := by
    intro u v h lu e
    by_contra neq
    exact no ⟨u,v,rz.trans h,⟨lu,fun ne => neq (ne.symm.trans e)⟩,e⟩
  intro t ht lt
  obtain ⟨x,y,h⟩ := ht
  have rt : z ~r t ++ (y ++ x) := by
    apply rz.symm.trans
    rw [← h]
    simpa only [append_assoc] using (isRotated_append (l := x) (l' := t ++ y))
  have lz : s < z.length := by rwa [← rz.perm.length_eq]
  have e := slide (P := fun d => d = c) (f := f) lz start nextStep rt
  rwa [← lt,take_append_of_le_length le_rfl,take_length] at e

end OlsonCentral

namespace OlsonCentral

variable {A C : Type*}

variable [Group C] [Finite C]

/-- Two distinct translates of a nonempty set in a prime order group
force strict growth unless they already cover the entire group. -/
theorem grow {S T : Set C} {a b : C}
    (prime : (Nat.card C).Prime) (ne : a ≠ b) (hs : S.Nonempty)
    (bound : T.ncard < Nat.card C)
    (aa : ∀ x ∈ S, a*x ∈ T) (bb : ∀ x ∈ S, b*x ∈ T) :
    S.ncard < T.ncard := by
  let U := (fun x => a*x) '' S
  have card : U.ncard = S.ncard := Set.ncard_image_of_injective S
    (fun _ _ h => mul_left_cancel h)
  have incl : U ⊆ T := by
    rintro _ ⟨x,hx,rfl⟩
    exact aa _ hx
  rw [← card]
  refine Set.ncard_lt_ncard ⟨incl,?_⟩
  intro rev
  let z := a⁻¹*b
  have iter : ∀ x ∈ S, z*x ∈ S := by
    intro x hx
    obtain ⟨y,hy,e⟩ := rev (bb x hx)
    have h : z*x = y := by
      change a*y = b*x at e
      rw [show z = a⁻¹*b from rfl, mul_assoc,← e,inv_mul_cancel_left]
    exact h.symm ▸ hy
  obtain ⟨x,hx⟩ := hs
  have allPow (n : ℕ) : z^n*x ∈ S := by
    induction n with
    | zero => simpa only [pow_zero,one_mul] using hx
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact iter _ ih
  have zne : z ≠ 1 := fun h => ne (inv_mul_eq_one.mp h)
  let : Fact (Nat.card C).Prime := ⟨prime⟩
  have ord : orderOf z = Nat.card C := orderOf_eq_prime pow_card_eq_one' zne
  have h := Set.ncard_le_ncard_of_injOn (s := (Set.univ : Set (Fin (orderOf z))))
    (t := S) (fun i => z^i.val*x) (fun i _ => allPow i.val)
    (fun i _ j _ e => Fin.ext (pow_injOn_Iio_orderOf (x := z) i.isLt j.isLt
      (mul_right_cancel e)))
  rw [Set.ncard_univ,Nat.card_fin,ord] at h
  have hu := Set.ncard_le_ncard incl
  omega

end OlsonCentral

namespace OlsonCentral

variable {A C : Type*}

variable [Group C]

/-- Fill successive nonoverlapping blocks in a linear reading. -/
theorem fill {s : ℕ} {f : List A → C}
    {B : ℕ → List A → Set C}
    (unit : ∀ w, 1 ∈ B 0 w)
    (join : ∀ q u v x y, x <:+: u → x.length = s → y ∈ B q v →
      f x * y ∈ B (q+1) (u ++ v))
    {q : ℕ} {w : List A} (len : q*s ≤ w.length) :
    (B q w).Nonempty ∧
    ∀ c, (∀ t, t <:+: w → t.length = s → f t = c) → c^q ∈ B q w := by
  induction q generalizing w with
  | zero => exact ⟨⟨1,unit w⟩,fun c _ => by rw [pow_zero];exact unit w⟩
  | succ q ih =>
    rw [Nat.succ_mul] at len
    let x := w.take s
    let v := w.drop s
    have lx : x.length = s := by simp only [x,length_take,min_eq_left (by omega : s ≤ w.length)]
    have lv : q*s ≤ v.length := by simp only [v,length_drop]; omega
    obtain ⟨⟨y,hy⟩,hv⟩ := ih lv
    have introY : ∀ y, y ∈ B q v → f x * y ∈ B (q+1) w := by
      intro b hb
      have h := join q x v x b (by rfl) lx hb
      have e : x ++ v = w := take_append_drop _ _
      rwa [e] at h
    refine ⟨⟨_,introY _ hy⟩,fun c flat => ?_⟩
    have eq := flat x (take_prefix _ _).isInfix lx
    have h := introY _ (hv c (fun t ht => flat t (ht.trans (drop_suffix _ _).isInfix)))
    rwa [eq,← pow_succ'] at h

variable [Finite C]

/-- On a circle with too few products, the complement of any flexible
arc has strictly fewer products. -/
theorem decrease {s : ℕ} {f : List A → C}
    {B : ℕ → List A → Set C}
    (unit : ∀ w, 1 ∈ B 0 w)
    (join : ∀ q u v x y, x <:+: u → x.length = s → y ∈ B q v →
      f x * y ∈ B (q+1) (u ++ v))
    (rot : ∀ q u v, u ~r v → B q u = B q v)
    (prime : (Nat.card C).Prime)
    {q : ℕ} {w u v : List A} (len : w.length+1 = (q+1)*(s+1))
    (lim : (B (q+1) w).ncard < Nat.card C) (r : w ~r u ++ v)
    (hu : u.length = s+1 ∧ f (u.take s) ≠ f u.tail) :
    v.length+1 = q*(s+1) ∧ (B q v).ncard < (B (q+1) w).ncard := by
  have lr := r.perm.length_eq
  rw [length_append,hu.1] at lr
  rw [Nat.succ_mul] at len
  have lv : v.length+1 = q*(s+1) := by omega
  have qs : q*s ≤ v.length := by
    rw [mul_add,mul_one] at lv
    by_cases h : q = 0
    · simp [h]
    · omega
  refine ⟨lv,grow prime hu.2 (fill unit join qs).1 lim ?_ ?_⟩
  · intro y hy
    rw [rot _ _ _ r]
    exact join q u v _ y (take_prefix _ _).isInfix
      (by rw [length_take,hu.1,min_eq_left (by omega)]) hy
  · intro y hy
    rw [rot _ _ _ r]
    exact join q u v _ y (tail_suffix _).isInfix (by rw [length_tail,hu.1];omega) hy

end OlsonCentral

namespace OlsonCentral

variable {A C : Type*}

variable [Group C] [Finite C]

/-- Abstract form of the central case. A length-s window supplies a
colour. B q w contains all products attainable by taking q blocks in
order, and is invariant under rotation of the ambient word. -/
theorem prime_circle {s : ℕ} {f : List A → C}
    {B : ℕ → List A → Set C}
    (unit : ∀ w, 1 ∈ B 0 w)
    (join : ∀ q u v x y, x <:+: u → x.length = s → y ∈ B q v →
      f x * y ∈ B (q+1) (u ++ v))
    (rot : ∀ q u v, u ~r v → B q u = B q v)
    (prime : (Nat.card C).Prime)
    (w : List A) (len : w.length+1 = Nat.card C*(s+1)) :
    1 ∈ B (Nat.card C) w := by
  let R (v : List A) := ∃ q, q ≤ Nat.card C ∧ v.length+1 = q*(s+1) ∧ (B q v).ncard < q
  have enough : ∀ q (v : List A), v.length+1 = q*(s+1) → q*s ≤ v.length := by
    intro q v h
    rw [mul_add,mul_one] at h
    by_cases hq : q = 0
    · simp [hq]
    · omega
  have bound : ∀ v, R v → s+s+1 ≤ v.length := by
    rintro v ⟨q,_,h,small⟩
    have ne := (fill unit join (enough q v h)).1
    have pos := (Set.ncard_pos (Set.toFinite _)).mpr ne
    have big := Nat.mul_le_mul_right (s+1) (show 2 ≤ q by omega)
    omega
  have close : ∀ l, R l → ∀ u v, l ~r u ++ v →
      (u.length = s+1 ∧ f (u.take s) ≠ f u.tail) → R v := by
    rintro l ⟨q,cap,h,small⟩ u v r hu
    cases q with
    | zero => omega
    | succ q =>
      obtain ⟨lv,lt⟩ := decrease unit join rot prime h (lt_of_lt_of_le small cap) r hu
      exact ⟨q,by omega,lv,by omega⟩
  obtain ⟨g,term⟩ := terminal_exists s f
  have claim : ∀ q, q ≤ Nat.card C → ∀ v : List A, v.length+1 = q*(s+1) →
      (B q v).ncard < q → g v ^ q ∈ B q v := by
    intro q
    induction q with
    | zero => intros;omega
    | succ q ih =>
      intro cap v hv small
      have rv : R v := ⟨_,cap,hv,small⟩
      have lenV := bound v rv
      have good := good_window term bound close v rv
      rcases move_or_all (by omega) good with ⟨u,t,r,hu,eq⟩ | flat
      · obtain ⟨ht,lt⟩ := decrease unit join rot prime hv (lt_of_lt_of_le small cap) r hu
        have gg := (confluence term bound close v rv).1 u t r hu t (IsRotated.refl _)
        have possible := ih (by omega) t ht (by omega)
        have h := join q u t (u.take s) _ (take_prefix _ _).isInfix
          (by rw [length_take,hu.1,min_eq_left (by omega)]) possible
        rw [eq,← gg,← pow_succ',← rot _ _ _ r] at h
        exact h
      · exact (fill unit join (enough _ _ hv)).2 _ flat
  by_contra miss
  have sub : B (Nat.card C) w ⊂ Set.univ :=
    ⟨Set.subset_univ _,fun h => miss (h (Set.mem_univ _))⟩
  have small := Set.ncard_lt_ncard sub
  rw [Set.ncard_univ] at small
  have found := claim _ le_rfl w len small
  rw [pow_card_eq_one'] at found
  exact miss found

end OlsonCentral

namespace OlsonCentral

variable {A C : Type*}

variable {G : Type*} [Group G]

/-- A central product is unchanged when the word is cut elsewhere.
The selected terms before the new cut are moved to the end. -/
theorem rotate_return {x : G} (cx : x ∈ Subgroup.center G)
    {w z : List G} (r : w ~r z) {n : ℕ}
    (h : ∃ t, t <+ w ∧ t.length = n ∧ t.prod = x) :
    ∃ t, t <+ z ∧ t.length = n ∧ t.prod = x := by
  obtain ⟨l,m,rfl,rfl⟩ := cut r
  obtain ⟨t,ht,lt,et⟩ := h
  obtain ⟨a,b,rfl,ha,hb⟩ := sublist_append_iff.mp ht
  rw [length_append,add_comm] at lt
  rw [prod_append] at et
  refine ⟨b ++ a,hb.append ha,by rwa [length_append],?_⟩
  rw [prod_append]
  apply mul_left_cancel (a := a.prod)
  rw [← mul_assoc,et,Subgroup.mem_center_iff.mp cx]

/-- If every s consecutive letters supply an m-term product in a central
subgroup of prime order p, then p(s+1)-1 letters supply pm terms of product
one. The order of the letters is preserved. -/
theorem central_blocks (K : Subgroup G) [Finite K]
    (hc : K ≤ Subgroup.center G) (hp : (Nat.card K).Prime) (s m : ℕ)
    (win : ∀ x : List G, x.length = s → ∃ t, t <+ x ∧ t.length = m ∧ t.prod ∈ K)
    (w : List G) (len : w.length+1 = Nat.card K*(s+1)) :
    ∃ t, t <+ w ∧ t.length = Nat.card K*m ∧ t.prod = 1 := by
  classical
  have pick : ∀ x : List G, ∃ c : K, x.length = s →
      ∃ t, t <+ x ∧ t.length = m ∧ t.prod = (c : G) := by
    intro x
    by_cases h : x.length = s
    · obtain ⟨t,ht,lt,et⟩ := win _ h
      exact ⟨⟨t.prod,et⟩,fun _ => ⟨t,ht,lt,rfl⟩⟩
    · exact ⟨1,fun e => (h e).elim⟩
  choose f hf using pick
  let B (q : ℕ) (v : List G) : Set K :=
    {c | ∃ t, t <+ v ∧ t.length = q*m ∧ t.prod = (c : G)}
  have unit : ∀ v, 1 ∈ B 0 v := by
    intro v
    exact ⟨[],nil_sublist _,by simp,by simp⟩
  have join : ∀ q u v x y, x <:+: u → x.length = s → y ∈ B q v →
      f x * y ∈ B (q+1) (u ++ v) := by
    rintro q u v x y hx lx ⟨t,ht,lt,et⟩
    obtain ⟨a,ha,la,ea⟩ := hf _ lx
    refine ⟨a ++ t,(ha.trans hx.sublist).append ht,?_,?_⟩
    · rw [length_append,la,lt,Nat.succ_mul,add_comm]
    · rw [prod_append,ea,et]
      rfl
  have rot : ∀ q u v, u ~r v → B q u = B q v := by
    intro q u v r
    ext x
    exact ⟨rotate_return (hc x.property) r,rotate_return (hc x.property) r.symm⟩
  exact prime_circle unit join rot hp w len

end OlsonCentral

namespace OlsonCentral

variable {A C : Type*}

variable {G : Type*} [Group G] [Finite G]

/-- Lift the sharp ordered bound through a central prime-order kernel. -/
theorem lift_prime (K : Subgroup G) [K.Normal]
    (hc : K ≤ Subgroup.center G) (hp : (Nat.card K).Prime)
    (ih : ∀ l : List (G ⧸ K), l.length+1 = 2*Nat.card (G ⧸ K) →
      ∃ t, t <+ l ∧ t.length = Nat.card (G ⧸ K) ∧ t.prod = 1) :
    ∀ w : List G, w.length+1 = 2*Nat.card G →
      ∃ t, t <+ w ∧ t.length = Nat.card G ∧ t.prod = 1 := by
  intro w len
  let m := Nat.card (G ⧸ K)
  have mp : 0 < m := Nat.card_pos
  have n : Nat.card G = Nat.card K*m := by
    rw [K.card_eq_card_quotient_mul_card_subgroup,mul_comm]
  have win : ∀ x : List G, x.length = 2*m-1 →
      ∃ t, t <+ x ∧ t.length = m ∧ t.prod ∈ K := by
    intro x hx
    let π := QuotientGroup.mk' K
    have e : (x.map π).length+1 = 2*m := by rw [length_map,hx];omega
    obtain ⟨y,hy,ly,ey⟩ := ih _ e
    obtain ⟨t,ht,rfl⟩ := sublist_map_iff.mp hy
    rw [length_map] at ly
    refine ⟨t,ht,ly,(QuotientGroup.eq_one_iff _).mp ?_⟩
    change π t.prod = 1
    rwa [map_list_prod]
  rw [n]
  refine central_blocks K hc hp _ _ win w ?_
  rw [len,n,show 2*m-1+1 = 2*m by omega]
  ring

theorem central_prime {G : Type*} [Group G] [Finite G] (h : Subgroup.center G ≠ ⊥) :
    ∃ K : Subgroup G, K ≤ Subgroup.center G ∧
      (Nat.card K).Prime ∧ ∃ _ : K.Normal, Nat.card (G ⧸ K) < Nat.card G := by
  classical
  let _ := Fintype.ofFinite (Subgroup.center G)
  have nt := (Subgroup.center G).nontrivial_iff_ne_bot.mpr h
  obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd
    (ne_of_gt (Fintype.one_lt_card (α := Subgroup.center G)))
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card p dvd
  let K := Subgroup.zpowers (z : G)
  have hk : K ≤ Subgroup.center G := Subgroup.zpowers_le.mpr z.property
  have hn : K.Normal := by
    refine ⟨fun x hx y => ?_⟩
    rwa [Subgroup.mem_center_iff.mp (hk hx) y,mul_inv_cancel_right]
  have ep : Nat.card K = p := by
    rw [show K = Subgroup.zpowers (z : G) from rfl, Nat.card_zpowers,
      orderOf_submonoid (H := (Subgroup.center G).toSubmonoid) z,hz]
  refine ⟨K,hk,ep.symm ▸ hp,hn,?_⟩
  rw [K.card_eq_card_quotient_mul_card_subgroup,ep]
  exact lt_mul_of_one_lt_right Nat.card_pos hp.one_lt

end OlsonCentral

namespace OlsonCentral

variable {A C : Type*}

universe u

theorem trivial_word (G : Type u) [Group G] [Finite G] [Subsingleton G] :
    ∀ w : List G, w.length+1 = 2*Nat.card G →
      ∃ t, t <+ w ∧ t.length = Nat.card G ∧ t.prod = 1 := by
  intro w h
  have one : Nat.card G = 1 := Nat.card_eq_one_iff_unique.mpr
    ⟨inferInstance,inferInstance⟩
  exact ⟨w,by rfl,by omega,Subsingleton.elim _ _⟩

/-- The full ordered theorem for all finite nilpotent groups, with no
hypotheses on the word and no global conjecture assumed. -/
theorem nilpotent (G : Type u) [Group G] [Finite G] [Group.IsNilpotent G] :
    ∀ w : List G, w.length+1 = 2*Nat.card G →
      ∃ t, t <+ w ∧ t.length = Nat.card G ∧ t.prod = 1 := by
  induction n : Nat.card G using Nat.strong_induction_on generalizing G with
  | h n ih =>
    subst n
    cases subsingleton_or_nontrivial G with
    | inl h => exact trivial_word G
    | inr h =>
      have nc : Subgroup.center G ≠ ⊥ := Group.IsNilpotent.center_ne_bot G
      obtain ⟨K,hc,hp,hn,lt⟩ := central_prime nc
      exact lift_prime K hc hp (ih _ lt (G ⧸ K) rfl)

theorem ordered_indices {G : Type u} [Group G] [Fintype G]
    (good : ∀ w : List G, w.length+1 = 2*Nat.card G →
      ∃ t, t <+ w ∧ t.length = Nat.card G ∧ t.prod = 1)
    (a : Fin (2*Fintype.card G-1) → G) :
    ∃ j : Fin (Fintype.card G) → Fin (2*Fintype.card G-1),
      StrictMono j ∧ (List.ofFn fun i => a (j i)).prod = 1 := by
  have h : (List.ofFn a).length+1 = 2*Nat.card G := by
    rw [length_ofFn,Nat.card_eq_fintype_card]
    have := Fintype.card_pos (α := G)
    omega
  obtain ⟨t,ht,lt,et⟩ := good _ h
  rw [Nat.card_eq_fintype_card] at lt
  obtain ⟨e,he⟩ := sublist_iff_exists_fin_orderEmbedding_get_eq.mp ht
  let j : Fin (Fintype.card G) ↪o Fin (2*Fintype.card G-1) := ((Fin.castOrderIso lt.symm).toOrderEmbedding.trans e).trans
    (Fin.castOrderIso (List.length_ofFn (f := a))).toOrderEmbedding
  refine ⟨j,j.strictMono,?_⟩
  have eq : (List.ofFn fun i => a (j i)) = t := by
    apply List.ext_get
    · simp [lt]
    intro i hi hi'
    rw [get_ofFn,he,get_ofFn]
    rfl
  rwa [eq]

theorem nilpotent_ordered (G : Type u) [Group G] [Fintype G] [Group.IsNilpotent G]
    (a : Fin (2*Fintype.card G-1) → G) :
    ∃ j : Fin (Fintype.card G) → Fin (2*Fintype.card G-1),
      StrictMono j ∧ (List.ofFn fun i => a (j i)).prod = 1 :=
  ordered_indices (nilpotent G) a

theorem prime_power_ordered (G : Type u) [Group G] [Fintype G]
    (p k : ℕ) (hp : p.Prime) (card : Fintype.card G = p ^ k)
    (a : Fin (2*Fintype.card G-1) → G) :
    ∃ j : Fin (Fintype.card G) → Fin (2*Fintype.card G-1),
      StrictMono j ∧ (List.ofFn fun i => a (j i)).prod = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have pg : IsPGroup p G := IsPGroup.iff_card.mpr
    ⟨k,by rw [Nat.card_eq_fintype_card,card]⟩
  have nil := pg.isNilpotent
  exact nilpotent_ordered G a

end OlsonCentral

namespace OlsonCentral

variable {A C : Type*}

variable {G : Type*} [Group G] [Finite G]

/-- A nontrivial abelian normal subgroup contains a minimal normal
subgroup of prime exponent. -/
theorem elementary (N : Subgroup G) (hn : N.Normal) (ne : N ≠ ⊥)
    (comm : ∀ x ∈ N, ∀ y ∈ N, x*y = y*x) :
    ∃ (K : Subgroup G) (p : ℕ), K.Normal ∧ K ≠ ⊥ ∧ p.Prime ∧ p ∣ Nat.card K ∧
      (∀ L : Subgroup G, L.Normal → L ≠ ⊥ → L ≤ K → K ≤ L) ∧
      (∀ x ∈ K, ∀ y ∈ K, x*y = y*x) ∧ ∀ x ∈ K, x^p = 1 := by
  classical
  obtain ⟨K,kn,⟨normal,kne⟩,minimal⟩ := exists_minimal_le_of_wellFoundedLT
    (fun L : Subgroup G => L.Normal ∧ L ≠ ⊥) N ⟨hn,ne⟩
  have large := K.one_lt_card_iff_ne_bot.mpr kne
  obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd (ne_of_gt large)
  let : Fact p.Prime := ⟨hp⟩
  have ck : ∀ x ∈ K, ∀ y ∈ K, x*y = y*x :=
    fun x hx y hy => comm x (kn hx) y (kn hy)
  refine ⟨K,p,normal,kne,hp,dvd,fun L n e l => minimal ⟨n,e⟩ l,ck,?_⟩
  let T : Subgroup G :=
    { carrier := {x | x ∈ K ∧ x^p = 1}
      one_mem' := ⟨K.one_mem,one_pow _⟩
      mul_mem' := by
        rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
        have hxy : Commute x y := ck _ hx _ hy
        refine ⟨K.mul_mem hx hy,?_⟩
        rw [hxy.mul_pow,ex,ey,one_mul]
      inv_mem' := by
        rintro x ⟨hx,ex⟩
        exact ⟨K.inv_mem hx,by rw [inv_pow,ex,inv_one]⟩ }
  have tn : T.Normal := by
    refine ⟨?_⟩
    rintro x ⟨hx,ex⟩ y
    exact ⟨normal.conj_mem _ hx y,by simp [ex]⟩
  have te : T ≠ ⊥ := by
    let _ := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card] at dvd
    obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card p dvd
    have e : orderOf (z : G) = p :=
      (orderOf_submonoid (H := K.toSubmonoid) z).trans hz
    have mem : (z : G) ∈ T := ⟨z.property,by rw [← e,pow_orderOf_eq_one]⟩
    intro ht
    rw [ht,Subgroup.mem_bot] at mem
    rw [mem,orderOf_one] at e
    exact hp.ne_one e.symm
  have le : K ≤ T := minimal ⟨tn,te⟩ (fun _ hx => hx.1)
  exact fun _ hx => (le hx).2

end OlsonCentral

namespace OlsonCentral

variable {A C : Type*}

theorem exclude_two {G : Type*} [Group G] (K : Subgroup G) [N : K.Normal]
    (hc : Subgroup.center G = ⊥) : Nat.card K ≠ 2 := by
  intro card
  obtain ⟨z,hz,uniq⟩ := (Nat.card_eq_two_iff' (1 : K)).mp card
  have cz : (z : G) ∈ Subgroup.center G := by
    refine Subgroup.mem_center_iff.mpr (fun x => ?_)
    let y : K := ⟨x * z.val * x⁻¹, N.conj_mem _ z.property x⟩
    have ne : y ≠ 1 := by
      intro ey
      have ex : x * z.val * x⁻¹ = 1 := congrArg Subtype.val ey
      apply hz
      apply Subtype.ext
      apply mul_left_cancel (a := x)
      simpa only [one_mul,Subgroup.coe_one,mul_one] using (mul_inv_eq_iff_eq_mul.mp ex)
    have e : x * z.val * x⁻¹ = z.val := congrArg Subtype.val (uniq y ne)
    exact mul_inv_eq_iff_eq_mul.mp e
  rw [hc,Subgroup.mem_bot] at cz
  exact hz (Subtype.ext cz)

/-- Transport a statement on finite groups in Type 0 to a finite group
in any universe, without renumbering the positions of the word. -/
theorem resize (small : ∀ (H : Type) [Group H] [Finite H],
    ∀ w : List H, w.length+1 = 2*Nat.card H →
      ∃ t, t <+ w ∧ t.length = Nat.card H ∧ t.prod = 1)
    (G : Type*) [Group G] [Fintype G] :
    ∀ w : List G, w.length+1 = 2*Nat.card G →
      ∃ t, t <+ w ∧ t.length = Nat.card G ∧ t.prod = 1 := by
  intro w len
  let e : G ≃* Shrink.{0} G := Shrink.mulEquiv.symm
  have card : Nat.card G = Nat.card (Shrink.{0} G) := Nat.card_congr e.toEquiv
  obtain ⟨s,hs,ls,es⟩ := small _ (w.map e) (by rwa [length_map,← card])
  obtain ⟨t,ht,rfl⟩ := sublist_map_iff.mp hs
  rw [length_map,← card] at ls
  refine ⟨t,ht,ls,e.injective ?_⟩
  rwa [map_one,map_list_prod]

end OlsonCentral

open OlsonCentral

namespace OMA.R_opg_olsons_conjecture_R2

/-- In a centerless group, lift the ordered conclusion through a normal
subgroup of odd prime order. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (K : Subgroup G) [K.Normal],
    Subgroup.center G = ⊥ → (Nat.card K).Prime → 2 < Nat.card K →
    (∀ v : List (G ⧸ K), v.length+1 = 2*Nat.card (G ⧸ K) →
      ∃ t, t <+ v ∧ t.length = Nat.card (G ⧸ K) ∧ t.prod = 1) →
    ∀ w : List G, w.length+1 = 2*Nat.card G →
      ∃ t, t <+ w ∧ t.length = Nat.card G ∧ t.prod = 1

/-- Lift through a minimal normal elementary abelian subgroup of rank
at least two in a centerless group. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (K : Subgroup G) [K.Normal] (p : ℕ),
    Subgroup.center G = ⊥ → p.Prime → p < Nat.card K →
    (∀ L : Subgroup G, L.Normal → L ≠ ⊥ → L ≤ K → K ≤ L) →
    (∀ x ∈ K, ∀ y ∈ K, x*y = y*x) → (∀ x ∈ K, x^p = 1) →
    (∀ v : List (G ⧸ K), v.length+1 = 2*Nat.card (G ⧸ K) →
      ∃ t, t <+ v ∧ t.length = Nat.card (G ⧸ K) ∧ t.prod = 1) →
    ∀ w : List G, w.length+1 = 2*Nat.card G →
      ∃ t, t <+ w ∧ t.length = Nat.card G ∧ t.prod = 1

/-- The remaining groups have no nontrivial abelian normal subgroup.
We may assume the sharp conclusion for every proper quotient. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [Nontrivial G],
    Subgroup.center G = ⊥ →
    (∀ N : Subgroup G, N.Normal → (∀ x ∈ N, ∀ y ∈ N, x*y = y*x) → N = ⊥) →
    (∀ (K : Subgroup G) [K.Normal], K ≠ ⊥ →
      ∀ v : List (G ⧸ K), v.length+1 = 2*Nat.card (G ⧸ K) →
      ∃ t, t <+ v ∧ t.length = Nat.card (G ⧸ K) ∧ t.prod = 1) →
    ∀ w : List G, w.length+1 = 2*Nat.card G →
      ∃ t, t <+ w ∧ t.length = Nat.card G ∧ t.prod = 1

theorem reduce_order (h1 : H1) (h2 : H2) (h3 : H3) (G : Type) [Group G] [Finite G] :
    ∀ w : List G, w.length+1 = 2*Nat.card G →
      ∃ t, t <+ w ∧ t.length = Nat.card G ∧ t.prod = 1 := by
  induction n : Nat.card G using Nat.strong_induction_on generalizing G with
  | h n ih =>
    subst n
    by_cases hc : Subgroup.center G = ⊥
    · have quot : ∀ (K : Subgroup G) [K.Normal], K ≠ ⊥ →
          ∀ v : List (G ⧸ K), v.length+1 = 2*Nat.card (G ⧸ K) →
      ∃ t, t <+ v ∧ t.length = Nat.card (G ⧸ K) ∧ t.prod = 1 := by
        intro K _ kne
        have lt : Nat.card (G ⧸ K) < Nat.card G := by
          rw [K.card_eq_card_quotient_mul_card_subgroup]
          exact lt_mul_of_one_lt_right Nat.card_pos (K.one_lt_card_iff_ne_bot.mpr kne)
        exact ih _ lt (G ⧸ K) rfl
      by_cases existsN : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧
          ∀ x ∈ N, ∀ y ∈ N, x*y = y*x
      · obtain ⟨N,hn,ne,cc⟩ := existsN
        obtain ⟨K,p,hk,kne,hp,dvd,minK,ck,expK⟩ := elementary N hn ne cc
        have le := Nat.le_of_dvd Nat.card_pos dvd
        rcases le.eq_or_lt with e|lt
        · have prime : (Nat.card K).Prime := e ▸ hp
          have two := exclude_two K hc
          exact h1 G K hc prime (by have := prime.two_le;omega) (quot K kne)
        · exact h2 G K p hc hp lt minK ck expK (quot K kne)
      · cases subsingleton_or_nontrivial G with
        | inl h => exact trivial_word G
        | inr h =>
          apply h3 G hc _ quot
          intro N hn cc
          by_contra ne
          exact existsN ⟨N,hn,ne,cc⟩
    · obtain ⟨K,hk,hp,hn,lt⟩ := central_prime hc
      exact lift_prime K hk hp (ih _ lt (G ⧸ K) rfl)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_olsons_conjecture.main := by
  intro h1 h2 h3 G _ _ a
  exact ordered_indices (resize (reduce_order h1 h2 h3) G) a

end OMA.R_opg_olsons_conjecture_R2
