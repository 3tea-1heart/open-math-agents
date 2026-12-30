import OMAStatements.S_mo_483436
-- Earlier partial proof by: claude-opus-5-6
namespace Oca
open OMA.S_mo_483436

/-- The automaton started from an arbitrary row. -/
def evol (f : Rule) (x : ℤ → Letter) : ℕ → ℤ → Letter
  | 0, i => x i
  | t+1, i => f (evol f x t i) (evol f x t (i+1))

lemma cell_eq (f : Rule) (s : Seed) (t : ℕ) (i : ℤ) : cell f s t i = evol f (start s) t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => simp only [cell, evol, ih]

lemma cell_fun (f : Rule) (s : Seed) (t : ℕ) : cell f s t = evol f (start s) t :=
  funext (cell_eq f s t)

lemma evol_add (f : Rule) (x : ℤ → Letter) (a t : ℕ) (i : ℤ) :
    evol f x (a + t) i = evol f (evol f x a) t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    change f (evol f x (a + t) i) (evol f x (a + t) (i+1)) = _
    rw [ih, ih]; rfl

/-- Light cone: the letter at `i` after `t` steps depends only on the row on `[i, i+t]`. -/
theorem evol_congr (f : Rule) {x y : ℤ → Letter} (t : ℕ) (i : ℤ)
    (h : ∀ j : ℤ, i ≤ j → j ≤ i + t → x j = y j) : evol f x t i = evol f y t i := by
  induction t generalizing i with
  | zero => exact h i le_rfl (by omega)
  | succ t ih =>
    have h1 := ih i (fun j h1 h2 => h j h1 (by omega))
    have h2 := ih (i+1) (fun j h1 h2 => h j (by omega) (by omega))
    simp only [evol, h1, h2]

/-- Shift invariance. -/
theorem evol_shift (f : Rule) (x : ℤ → Letter) (k : ℤ) (t : ℕ) (i : ℤ) :
    evol f (fun j => x (j + k)) t i = evol f x t (i + k) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    change f (evol f (fun j => x (j + k)) t i) (evol f (fun j => x (j + k)) t (i+1)) =
      f (evol f x t (i + k)) (evol f x t (i + k + 1))
    rw [ih, ih, add_right_comm i 1 k]

/-- Equal windows, anywhere, have equal futures. -/
theorem evol_copy (f : Rule) {x y : ℤ → Letter} (t : ℕ) (i i' : ℤ)
    (h : ∀ j : ℤ, 0 ≤ j → j ≤ t → x (i + j) = y (i' + j)) : evol f x t i = evol f y t i' := by
  have := evol_congr f (x := fun j => x (j + i)) (y := fun j => y (j + i')) t 0
    (fun j h1 h2 => by
      rw [add_comm j i, add_comm j i']
      exact h j h1 (by omega))
  rwa [evol_shift, evol_shift, zero_add, zero_add] at this

theorem cell_light_cone (f : Rule) {s s' : Seed} (t : ℕ) (i : ℤ)
    (h : ∀ j : ℤ, i ≤ j → j ≤ i + t → start s j = start s' j) : cell f s t i = cell f s' t i := by
  rw [cell_eq, cell_eq]; exact evol_congr f t i h

theorem cell_shift (f : Rule) {s s' : Seed} {k : ℤ} (h : ∀ i, start s' i = start s (i + k))
    (t : ℕ) (i : ℤ) : cell f s' t i = cell f s t (i + k) := by
  rw [cell_eq, cell_eq]
  exact (evol_congr f (y := fun j => start s (j + k)) t i fun j _ _ => h j).trans
    (evol_shift f (start s) k t i)

/-- Equal windows in two space-time diagrams (or two places of one) have equal futures. -/
theorem cell_copy (f : Rule) {s s' : Seed} {a a' : ℕ} {i i' : ℤ} (t : ℕ)
    (h : ∀ j : ℤ, 0 ≤ j → j ≤ t → cell f s a (i + j) = cell f s' a' (i' + j)) :
    cell f s (a + t) i = cell f s' (a' + t) i' := by
  rw [cell_eq, cell_eq, evol_add, evol_add]
  exact evol_copy f t i i' fun j h1 h2 => by simpa only [cell_eq] using h j h1 h2

/-! Finite windows, so that single reactions become kernel computations. -/

/-- The row `x` shows the word `w` from position `i` on. -/
def Reads (x : ℤ → Letter) (i : ℤ) (w : List Letter) : Prop :=
  ∀ (j : ℕ) (h : j < w.length), x (i + j) = w[j]

/-- One step on a finite window, which loses its last letter. -/
def stepW (f : Rule) : List Letter → List Letter
  | a :: b :: w => f a b :: stepW f (b :: w)
  | _ => []

lemma reads_nil (x : ℤ → Letter) (i : ℤ) : Reads x i [] := fun _ h => absurd h (Nat.not_lt_zero _)

lemma reads_cons {x : ℤ → Letter} {i : ℤ} {a : Letter} {w : List Letter} :
    Reads x i (a :: w) ↔ x i = a ∧ Reads x (i+1) w := by
  constructor
  · intro h
    have h0 := h 0 (Nat.succ_pos _)
    rw [Nat.cast_zero, add_zero] at h0
    refine ⟨h0, fun j hj => ?_⟩
    have h1 := h (j+1) (by simpa using hj)
    have e : i + 1 + (j:ℤ) = i + ((j+1 : ℕ) : ℤ) := by omega
    rw [e]; exact h1
  · rintro ⟨h1, h2⟩ j hj
    cases j with
    | zero => simpa using h1
    | succ j =>
      have h3 := h2 j (by simpa using hj)
      have e : i + ((j+1 : ℕ) : ℤ) = i + 1 + (j:ℤ) := by omega
      rw [e]; exact h3

lemma reads_append {x : ℤ → Letter} {i : ℤ} {u v : List Letter} :
    Reads x i (u ++ v) ↔ Reads x i u ∧ Reads x (i + u.length) v := by
  induction u generalizing i with
  | nil => simp [reads_nil]
  | cons a u ih =>
    have e : i + ((a :: u).length : ℤ) = i + 1 + (u.length : ℤ) := by
      rw [List.length_cons]; omega
    rw [List.cons_append, reads_cons, reads_cons, ih, e, and_assoc]

lemma reads_step {f : Rule} {x : ℤ → Letter} {i : ℤ} {w : List Letter} (h : Reads x i w) :
    Reads (fun j => f (x j) (x (j+1))) i (stepW f w) := by
  induction w generalizing i with
  | nil => exact reads_nil _ _
  | cons a w ih =>
    cases w with
    | nil => exact reads_nil _ _
    | cons b w =>
      obtain ⟨h1, h2⟩ := reads_cons.1 h
      have h3 := (reads_cons.1 h2).1
      refine reads_cons.2 ⟨?_, ih h2⟩
      rw [h1, h3]

theorem reads_evol {f : Rule} {x : ℤ → Letter} {i : ℤ} {w : List Letter} (h : Reads x i w)
    (t : ℕ) : Reads (evol f x t) i ((stepW f)^[t] w) := by
  induction t with
  | zero => exact h
  | succ t ih => rw [Function.iterate_succ_apply']; exact reads_step ih

theorem reads_cell {f : Rule} {s : Seed} {a : ℕ} {i : ℤ} {w : List Letter}
    (h : Reads (cell f s a) i w) (t : ℕ) : Reads (cell f s (a + t)) i ((stepW f)^[t] w) := by
  have e : cell f s (a + t) = evol f (cell f s a) t := by
    rw [cell_fun, cell_fun]; exact funext (evol_add f (start s) a t)
  rw [e]; exact reads_evol h t

theorem occurs_iff_reads {f : Rule} {s : Seed} {w : List Letter} :
    occurs f s w ↔ ∃ (t : ℕ) (i : ℤ), Reads (cell f s t) i w :=
  ⟨fun ⟨t, i, h⟩ => ⟨t, i, fun j hj => h ⟨j, hj⟩⟩, fun ⟨t, i, h⟩ => ⟨t, i, fun j => h j.1 j.2⟩⟩

/-! The slope-1 form: tapes are read from right to left along a line of slope one, and each letter
that arrives from the right runs through the whole tape like through a transducer. -/

def act (f : Rule) : Letter → List Letter → List Letter
  | _, [] => []
  | s, a :: w => f a s :: act f (f a s) w

/-- The letter that leaves the tape `w` on the left when `s` enters on the right. -/
def last (f : Rule) (s : Letter) (w : List Letter) : Letter := w.foldl (fun s a => f a s) s

/-- A stream of letters acting on a tape. -/
def acts (f : Rule) : List Letter → List Letter → List Letter
  | [], w => w
  | s :: ss, w => acts f ss (act f s w)

/-- The stream that leaves the tape. -/
def thru (f : Rule) : List Letter → List Letter → List Letter
  | [], _ => []
  | s :: ss, w => last f s w :: thru f ss (act f s w)

lemma act_length (f : Rule) (s : Letter) (w : List Letter) : (act f s w).length = w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact congrArg (· + 1) (ih (f a s))

lemma acts_length (f : Rule) (ss w : List Letter) : (acts f ss w).length = w.length := by
  induction ss generalizing w with
  | nil => rfl
  | cons s ss ih => exact (ih _).trans (act_length f s w)

lemma thru_length (f : Rule) (ss w : List Letter) : (thru f ss w).length = ss.length := by
  induction ss generalizing w with
  | nil => rfl
  | cons s ss ih => exact congrArg (· + 1) (ih _)

lemma last_append (f : Rule) (s : Letter) (u v : List Letter) :
    last f s (u ++ v) = last f (last f s u) v := List.foldl_append

lemma act_append (f : Rule) (s : Letter) (u v : List Letter) :
    act f s (u ++ v) = act f s u ++ act f (last f s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => exact congrArg (List.cons (f a s)) (ih (f a s))

theorem acts_append_tape (f : Rule) (ss u v : List Letter) :
    acts f ss (u ++ v) = acts f ss u ++ acts f (thru f ss u) v := by
  induction ss generalizing u v with
  | nil => rfl
  | cons s ss ih =>
    change acts f ss (act f s (u ++ v)) =
      acts f ss (act f s u) ++ acts f (thru f ss (act f s u)) (act f (last f s u) v)
    rw [act_append, ih]

theorem thru_append_tape (f : Rule) (ss u v : List Letter) :
    thru f ss (u ++ v) = thru f (thru f ss u) v := by
  induction ss generalizing u v with
  | nil => rfl
  | cons s ss ih =>
    change last f s (u ++ v) :: thru f ss (act f s (u ++ v)) =
      last f (last f s u) v :: thru f (thru f ss (act f s u)) (act f (last f s u) v)
    rw [act_append, ih, last_append]

theorem acts_append_stream (f : Rule) (r ss w : List Letter) :
    acts f (r ++ ss) w = acts f ss (acts f r w) := by
  induction r generalizing w with
  | nil => rfl
  | cons s r ih => exact ih _

theorem thru_append_stream (f : Rule) (r ss w : List Letter) :
    thru f (r ++ ss) w = thru f r w ++ thru f ss (acts f r w) := by
  induction r generalizing w with
  | nil => rfl
  | cons s r ih => exact congrArg (List.cons (last f s w)) (ih _)

/-- The `n` letters at times `c, c+1, ..` and positions `i, i-1, ..`. -/
def diag (f : Rule) (x : ℤ → Letter) : ℕ → ℕ → ℤ → List Letter
  | 0, _, _ => []
  | n+1, c, i => evol f x c i :: diag f x n (c+1) (i-1)

/-- The `m` letters of column `i` from time `c` on. -/
def col (f : Rule) (x : ℤ → Letter) : ℕ → ℕ → ℤ → List Letter
  | 0, _, _ => []
  | m+1, c, i => evol f x c i :: col f x m (c+1) i

/-- The `n` letters of the row `x` from position `i` to the left. -/
def rowl (x : ℤ → Letter) : ℕ → ℤ → List Letter
  | 0, _ => []
  | n+1, i => x i :: rowl x n (i-1)

/-- From a row (read to the left) to the tape on the line of slope one. -/
def skew (f : Rule) : List Letter → List Letter
  | [] => []
  | a :: w => a :: act f a (skew f w)

theorem diag_get (f : Rule) (x : ℤ → Letter) (n c k : ℕ) (i : ℤ) (hk : k < n) :
    (diag f x n c i)[k]? = some (evol f x (c + k) (i - k)) := by
  induction n generalizing c k i with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [diag]
    | succ k =>
      have h := ih (c+1) k (i-1) (by omega)
      have e1 : c + 1 + k = c + (k+1) := by omega
      have e2 : i - 1 - (k:ℤ) = i - ((k+1 : ℕ) : ℤ) := by omega
      rw [e1, e2] at h
      exact h

/-- One letter `s` of column `i+1` moves the tape on by one step of time. -/
theorem diag_act (f : Rule) (x : ℤ → Letter) (n c : ℕ) (i : ℤ) :
    diag f x n (c+1) i = act f (evol f x c (i+1)) (diag f x n c i) := by
  induction n generalizing c i with
  | zero => rfl
  | succ n ih =>
    have h := ih (c+1) (i-1)
    rw [sub_add_cancel] at h
    exact congrArg (List.cons (evol f x (c+1) i)) h

theorem evol_last (f : Rule) (x : ℤ → Letter) (n c : ℕ) (i : ℤ) :
    evol f x (c+n) (i+1-n) = last f (evol f x c (i+1)) (diag f x n c i) := by
  induction n generalizing c i with
  | zero => simp [diag, last]
  | succ n ih =>
    have h := ih (c+1) (i-1)
    have e1 : c + 1 + n = c + (n+1) := by omega
    have e2 : i - 1 + 1 - (n:ℤ) = i + 1 - ((n+1 : ℕ) : ℤ) := by omega
    rw [e1, e2, sub_add_cancel] at h
    exact h

/-- Column `i+1` is the stream that acts on the tape. -/
theorem diag_acts (f : Rule) (x : ℤ → Letter) (n m c : ℕ) (i : ℤ) :
    diag f x n (c+m) i = acts f (col f x m c (i+1)) (diag f x n c i) := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih =>
    have h := ih (c+1)
    have e : c + 1 + m = c + (m+1) := by omega
    rw [diag_act f x n c, e] at h
    exact h

/-- What leaves the tape is the column on its left. -/
theorem col_thru (f : Rule) (x : ℤ → Letter) (n m c : ℕ) (i : ℤ) :
    col f x m (c+n) (i+1-n) = thru f (col f x m c (i+1)) (diag f x n c i) := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih =>
    have h := ih (c+1)
    have e : c + 1 + n = c + n + 1 := by omega
    rw [diag_act f x n c, e] at h
    exact congrArg₂ List.cons (evol_last f x n c i) h

theorem diag_zero (f : Rule) (x : ℤ → Letter) (n : ℕ) (i : ℤ) :
    diag f x n 0 i = skew f (rowl x n i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have h := diag_act f x n 0 (i-1)
    rw [sub_add_cancel, ih] at h
    exact congrArg (List.cons (x i)) h

/-- The whole automaton in slope-1 form: tape from the first row, stream from column `i+1`. -/
theorem diag_eq (f : Rule) (x : ℤ → Letter) (n m : ℕ) (i : ℤ) :
    diag f x n m i = acts f (col f x m 0 (i+1)) (skew f (rowl x n i)) := by
  rw [← diag_zero, ← diag_acts, Nat.zero_add]

/-! Periodic tails. -/

theorem right_tail (f : Rule) {x : ℤ → Letter} {p a : ℤ} (h : ∀ i, a ≤ i → x (i + p) = x i)
    (t : ℕ) (i : ℤ) (hi : a ≤ i) : evol f x t (i + p) = evol f x t i :=
  evol_copy f t (i + p) i fun j h1 _ => by
    rw [add_right_comm i p j]; exact h _ (by omega)

theorem left_tail (f : Rule) {x : ℤ → Letter} {p b : ℤ} (h : ∀ i, i ≤ b → x (i - p) = x i)
    (t : ℕ) (i : ℤ) (hi : i + t ≤ b) : evol f x t (i - p) = evol f x t i :=
  evol_copy f t (i - p) i fun j _ h2 => by
    rw [sub_add_eq_add_sub]; exact h _ (by omega)

/-- If the periodic right tail repeats after `T` steps, shifted by `d`, on one period, then it
does so everywhere and for ever. -/
theorem right_tail_time (f : Rule) {x : ℤ → Letter} {p d a : ℤ} {T : ℕ} (hp : 0 < p) (hd : 0 ≤ d)
    (h : ∀ i, a ≤ i → x (i + p) = x i)
    (hT : ∀ i, a ≤ i → i < a + p → evol f x T i = x (i + d)) (t : ℕ) (i : ℤ) (hi : a ≤ i) :
    evol f x (T + t) i = evol f x t (i + d) := by
  have hall : ∀ (n : ℕ) (i : ℤ), a ≤ i → i ≤ a + n → evol f x T i = x (i + d) := by
    intro n
    induction n with
    | zero => exact fun i h1 h2 => hT i h1 (by omega)
    | succ n ih =>
      intro i h1 h2
      by_cases h3 : i < a + p
      · exact hT i h1 h3
      · have k0 := ih (i - p) (by omega) (by omega)
        have k1 := right_tail f h T (i - p) (by omega)
        have k2 := h (i - p + d) (by omega)
        have e : i - p + d + p = i + d := by omega
        rw [sub_add_cancel] at k1
        rw [e] at k2
        rw [k1, k0, k2]
  rw [evol_add]
  exact evol_copy f t i (i + d) fun j h1 _ => by
    rw [add_right_comm i d j]
    exact hall (i + j - a).toNat (i + j) (by omega) (by omega)

lemma start_right (s : Seed) (i : ℤ) (hi : (s.2.1.length : ℤ) ≤ i) :
    start s (i + s.2.2.length) = start s i := by
  have e : (i + (s.2.2.length : ℤ)).toNat - s.2.1.length
      = (i.toNat - s.2.1.length) + s.2.2.length := by omega
  unfold start
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), e,
    Nat.add_mod_right]

lemma start_left (s : Seed) (i : ℤ) (hi : i < 0) : start s (i - s.1.length) = start s i := by
  have e : (-(i - (s.1.length : ℤ)) - 1).toNat = (-i - 1).toNat + s.1.length := by omega
  unfold start
  rw [if_pos (by omega), if_pos (by omega), e, Nat.add_mod_right]

/-- The centre of the seed is read from position 0. -/
lemma start_centre (s : Seed) : Reads (start s) 0 s.2.1 := by
  intro j hj
  unfold start
  rw [if_neg (by omega), if_pos (by omega)]
  have e : (0 + (j:ℤ)).toNat = j := by omega
  rw [e, List.getElem?_eq_getElem hj]; rfl

theorem cell_right_tail (f : Rule) (s : Seed) (t : ℕ) (i : ℤ) (hi : (s.2.1.length : ℤ) ≤ i) :
    cell f s t (i + s.2.2.length) = cell f s t i := by
  rw [cell_fun]
  exact right_tail f (fun i hi => start_right s i hi) t i hi

theorem cell_left_tail (f : Rule) (s : Seed) (t : ℕ) (i : ℤ) (hi : i + t < 0) :
    cell f s t (i - s.1.length) = cell f s t i := by
  rw [cell_fun]
  exact left_tail f (b := -1) (fun i hi => start_left s i (by omega)) t i (by omega)

/-! The seed, window by window. -/

lemma rowl_of_reads {x : ℤ → Letter} {i : ℤ} {w : List Letter} (h : Reads x i w) :
    rowl x w.length (i + w.length - 1) = w.reverse := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    obtain ⟨h1, h2⟩ := reads_append.1 h
    have h3 := (reads_cons.1 h2).1
    have e : i + (((w ++ [a]).length : ℕ) : ℤ) - 1 = i + w.length := by
      rw [List.length_append, List.length_singleton]; omega
    rw [e, List.length_append, List.length_singleton, List.reverse_append]
    change x (i + w.length) :: rowl x w.length (i + w.length - 1) = a :: w.reverse
    rw [h3, ih h1]

lemma start_reads_right (s : Seed) (k : ℕ) :
    Reads (start s) ((s.2.1.length + s.2.2.length * k : ℕ) : ℤ) s.2.2 := by
  intro j hj
  have e : (((s.2.1.length + s.2.2.length * k : ℕ) : ℤ) + j).toNat - s.2.1.length
      = j + s.2.2.length * k := by
    generalize s.2.2.length * k = z; omega
  have c1 : ¬ ((s.2.1.length + s.2.2.length * k : ℕ) : ℤ) + j < 0 := by
    generalize s.2.2.length * k = z; omega
  have c2 : ¬ (((s.2.1.length + s.2.2.length * k : ℕ) : ℤ) + j).toNat < s.2.1.length := by
    generalize s.2.2.length * k = z; omega
  unfold start
  rw [if_neg c1, if_neg c2, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj,
    List.getElem?_eq_getElem hj]
  rfl

lemma start_reads_left (s : Seed) (k : ℕ) :
    Reads (start s) (-((s.1.length * k + s.1.length : ℕ) : ℤ)) s.1.reverse := by
  intro j hj
  have hj' : j < s.1.length := by rwa [List.length_reverse] at hj
  have e : (-(-((s.1.length * k + s.1.length : ℕ) : ℤ) + j) - 1).toNat
      = (s.1.length - 1 - j) + s.1.length * k := by
    generalize s.1.length * k = z; omega
  have c1 : -((s.1.length * k + s.1.length : ℕ) : ℤ) + j < 0 := by
    generalize s.1.length * k = z; omega
  have hl : s.1.length - 1 - j < s.1.length := by omega
  unfold start
  rw [if_pos c1, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl,
    List.getElem?_eq_getElem hl, List.getElem_reverse]
  rfl

lemma flat_len (k : ℕ) (u : List Letter) :
    (List.replicate k u).flatten.length = u.length * k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, List.length_append, ih,
      Nat.mul_add_one, Nat.add_comm]

lemma start_reads_rights (s : Seed) (k : ℕ) :
    Reads (start s) (s.2.1.length : ℤ) (List.replicate k s.2.2).flatten := by
  induction k with
  | zero => exact reads_nil _ _
  | succ k ih =>
    have e : [s.2.2].flatten = s.2.2 := by simp
    rw [List.replicate_succ', List.flatten_append, reads_append, e, flat_len, ← Nat.cast_add]
    exact ⟨ih, start_reads_right s k⟩

lemma start_reads_lefts (s : Seed) (k : ℕ) :
    Reads (start s) (-((s.1.length * k : ℕ) : ℤ)) (List.replicate k s.1.reverse).flatten := by
  induction k with
  | zero => exact reads_nil _ _
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, reads_append, Nat.mul_add_one]
    refine ⟨start_reads_left s k, ?_⟩
    have e : -((s.1.length * k + s.1.length : ℕ) : ℤ) + (s.1.reverse.length : ℤ)
        = -((s.1.length * k : ℕ) : ℤ) := by
      rw [List.length_reverse]; generalize s.1.length * k = z; omega
    rw [e]; exact ih

/-- The first row: `k` left periods (read outwards, hence reversed), the centre, `k'` right
periods. -/
theorem start_window (s : Seed) (k k' : ℕ) :
    Reads (start s) (-((s.1.length * k : ℕ) : ℤ)) ((List.replicate k s.1.reverse).flatten ++
      (s.2.1 ++ (List.replicate k' s.2.2).flatten)) := by
  rw [reads_append, reads_append, flat_len, List.length_reverse]
  have e : -((s.1.length * k : ℕ) : ℤ) + ((s.1.length * k : ℕ) : ℤ) = 0 := by omega
  rw [e, zero_add]
  exact ⟨start_reads_lefts s k, start_centre s, start_reads_rights s k'⟩

/-! Gates: the stream `ss` enters the tape `u` on the right, `ss'` leaves on the left, and the tape
becomes `u'`. Gates compose in both directions, so a simulation reduces to finitely many of them. -/

def Gate (f : Rule) (ss u ss' u' : List Letter) : Prop := thru f ss u = ss' ∧ acts f ss u = u'

instance (f : Rule) (ss u ss' u' : List Letter) : Decidable (Gate f ss u ss' u') :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem Gate.tape {f : Rule} {a b c u v u' v' : List Letter} (h1 : Gate f a u b u')
    (h2 : Gate f b v c v') : Gate f a (u ++ v) c (u' ++ v') :=
  ⟨by rw [thru_append_tape, h1.1, h2.1], by rw [acts_append_tape, h1.1, h1.2, h2.2]⟩

theorem Gate.stream {f : Rule} {a b a' b' u v w : List Letter} (h1 : Gate f a u a' v)
    (h2 : Gate f b v b' w) : Gate f (a ++ b) u (a' ++ b') w :=
  ⟨by rw [thru_append_stream, h1.1, h1.2, h2.1], by rw [acts_append_stream, h1.2, h2.2]⟩

lemma gate_nil_tape (f : Rule) (a : List Letter) : Gate f a [] a [] := by
  induction a with
  | nil => exact ⟨rfl, rfl⟩
  | cons s a ih => exact ⟨congrArg (List.cons s) ih.1, ih.2⟩

lemma gate_nil_stream (f : Rule) (u : List Letter) : Gate f [] u [] u := ⟨rfl, rfl⟩

theorem Gate.tapes {f : Rule} {a u u' : List Letter} (h : Gate f a u a u') (k : ℕ) :
    Gate f a (List.replicate k u).flatten a (List.replicate k u').flatten := by
  induction k with
  | zero => exact gate_nil_tape f a
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, List.flatten_cons]
    exact h.tape ih

theorem Gate.streams {f : Rule} {a a' u : List Letter} (h : Gate f a u a' u) (k : ℕ) :
    Gate f (List.replicate k a).flatten u (List.replicate k a').flatten u := by
  induction k with
  | zero => exact gate_nil_stream f u
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, List.flatten_cons]
    exact h.stream ih

/-- Every rectangle of the space-time diagram is a gate. -/
theorem gate_evol (f : Rule) (x : ℤ → Letter) (n m c : ℕ) (i : ℤ) :
    Gate f (col f x m c (i+1)) (diag f x n c i) (col f x m (c+n) (i+1-n)) (diag f x n (c+m) i) :=
  ⟨(col_thru f x n m c i).symm, (diag_acts f x n m c i).symm⟩

/-- Single letters of the diagram from the tape and the stream. -/
theorem evol_get (f : Rule) (x : ℤ → Letter) (n m c k : ℕ) (i : ℤ) (hk : k < n) :
    (acts f (col f x m c (i+1)) (diag f x n c i))[k]? = some (evol f x (c + m + k) (i - k)) := by
  rw [← diag_acts]; exact diag_get f x n (c+m) k i hk

/-! Words that never occur: a set of windows closed under the rule. -/

def win (x : ℤ → Letter) : ℕ → ℤ → List Letter
  | 0, _ => []
  | n+1, i => x i :: win x n (i+1)

lemma win_len (x : ℤ → Letter) (n : ℕ) (i : ℤ) : (win x n i).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) (ih _)

lemma reads_win (x : ℤ → Letter) (n : ℕ) (i : ℤ) : Reads x i (win x n i) := by
  induction n generalizing i with
  | zero => exact reads_nil _ _
  | succ n ih => exact reads_cons.2 ⟨rfl, ih _⟩

lemma win_of_reads {x : ℤ → Letter} {i : ℤ} {w : List Letter} (h : Reads x i w) :
    win x w.length i = w := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨h1, h2⟩ := reads_cons.1 h
    exact congrArg₂ List.cons h1 (ih h2)

lemma win_last (x : ℤ → Letter) (n : ℕ) (i : ℤ) : win x (n+1) i = win x n i ++ [x (i+n)] := by
  induction n generalizing i with
  | zero => simp [win]
  | succ n ih =>
    have h := ih (i+1)
    have e : i + 1 + (n:ℤ) = i + ((n+1 : ℕ) : ℤ) := by omega
    rw [e] at h
    exact congrArg (List.cons (x i)) h

lemma win_step (f : Rule) (x : ℤ → Letter) (n t : ℕ) (i : ℤ) :
    win (evol f x (t+1)) n i = stepW f (win (evol f x t) (n+1) i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons (evol f x (t+1) i)) (ih (i+1))

theorem win_closed (f : Rule) (x : ℤ → Letter) (n : ℕ) (S : List Letter → Prop)
    (h0 : ∀ i, S (win x (n+1) i))
    (hS : ∀ (a b : Letter) (u : List Letter), u.length = n → S (a :: u) → S (u ++ [b]) →
      S (stepW f (a :: (u ++ [b])))) (t : ℕ) (i : ℤ) : S (win (evol f x t) (n+1) i) := by
  induction t generalizing i with
  | zero => exact h0 i
  | succ t ih =>
    have h1 := ih i
    have h2 := ih (i+1)
    rw [win_last] at h2
    rw [win_step]
    change S (stepW f (evol f x t i :: win (evol f x t) (n+1) (i+1)))
    rw [win_last]
    exact hS _ _ _ (win_len _ _ _) h1 h2

theorem not_occurs (f : Rule) (s : Seed) (n : ℕ) (S : List Letter → Prop)
    (h0 : ∀ i, S (win (start s) (n+1) i))
    (hS : ∀ (a b : Letter) (u : List Letter), u.length = n → S (a :: u) → S (u ++ [b]) →
      S (stepW f (a :: (u ++ [b])))) {w : List Letter} (hw : w.length = n+1) (hn : ¬ S w) :
    ¬ occurs f s w := by
  rw [occurs_iff_reads]
  rintro ⟨t, i, h⟩
  apply hn
  rw [← win_of_reads h, hw, cell_fun]
  exact win_closed f (start s) n S h0 hS t i

/-! From the seed to the tape, block by block. -/

/-- The stream that leaves `skew f u` while the row `u` is turned into a tape. -/
def edge (f : Rule) : List Letter → List Letter
  | [] => []
  | a :: u => edge f u ++ [last f a (skew f u)]

theorem skew_append (f : Rule) (u v : List Letter) :
    skew f (u ++ v) = skew f u ++ acts f (edge f u) (skew f v) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change a :: act f a (skew f (u ++ v)) =
      a :: (act f a (skew f u) ++ acts f (edge f u ++ [last f a (skew f u)]) (skew f v))
    rw [ih, act_append, acts_append_stream]
    rfl

/-- The tape over a window of the first row. -/
theorem diag_of_reads (f : Rule) {x : ℤ → Letter} {i : ℤ} {w : List Letter} (h : Reads x i w) :
    diag f x w.length 0 (i + w.length - 1) = skew f w.reverse := by
  rw [diag_zero, rowl_of_reads h]

/-- In the right tail, columns repeat after `T` steps up to the shift `d`. -/
theorem col_time (f : Rule) {x : ℤ → Letter} {p d a : ℤ} {T : ℕ} (hp : 0 < p) (hd : 0 ≤ d)
    (h : ∀ i, a ≤ i → x (i + p) = x i)
    (hT : ∀ i, a ≤ i → i < a + p → evol f x T i = x (i + d)) (m c : ℕ) (i : ℤ) (hi : a ≤ i) :
    col f x m (T + c) i = col f x m c (i + d) := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih => exact congrArg₂ List.cons (right_tail_time f hp hd h hT c i hi) (ih (c+1))

/-! Tiles: a finite table of gates makes the automaton run a Mealy machine `δ` on blocks. Tape
symbols `A` are coded by words `t a`, stream symbols `B` by words `s b`; `Ok b a` marks the pairs
for which the gate has been checked. -/

section Tiles
variable {A B : Type} (δ : B → A → B × A) (Ok : B → A → Prop)

def mact : B → List A → List A
  | _, [] => []
  | b, a :: w => (δ b a).2 :: mact (δ b a).1 w

def mlast : B → List A → B
  | b, [] => b
  | b, a :: w => mlast (δ b a).1 w

def macts : List B → List A → List A
  | [], w => w
  | b :: bs, w => macts bs (mact δ b w)

def mthru : List B → List A → List B
  | [], _ => []
  | b :: bs, w => mlast δ b w :: mthru bs (mact δ b w)

def okTape : B → List A → Prop
  | _, [] => True
  | b, a :: w => Ok b a ∧ okTape (δ b a).1 w

def okRun : List B → List A → Prop
  | [], _ => True
  | b :: bs, w => okTape δ Ok b w ∧ okRun bs (mact δ b w)

variable {δ Ok} {f : Rule} {s : B → List Letter} {t : A → List Letter}

lemma gate_row (hg : ∀ b a, Ok b a → Gate f (s b) (t a) (s (δ b a).1) (t (δ b a).2)) (b : B)
    (w : List A) (h : okTape δ Ok b w) :
    Gate f (s b) (w.flatMap t) (s (mlast δ b w)) ((mact δ b w).flatMap t) := by
  induction w generalizing b with
  | nil => exact gate_nil_tape f (s b)
  | cons a w ih =>
    change Gate f (s b) (t a ++ w.flatMap t) (s (mlast δ (δ b a).1 w))
      (t (δ b a).2 ++ (mact δ (δ b a).1 w).flatMap t)
    exact (hg b a h.1).tape (ih _ h.2)

theorem gate_tiles (hg : ∀ b a, Ok b a → Gate f (s b) (t a) (s (δ b a).1) (t (δ b a).2))
    (bs : List B) (w : List A) (h : okRun δ Ok bs w) :
    Gate f (bs.flatMap s) (w.flatMap t) ((mthru δ bs w).flatMap s) ((macts δ bs w).flatMap t) := by
  induction bs generalizing w with
  | nil => exact gate_nil_stream f _
  | cons b bs ih =>
    change Gate f (s b ++ bs.flatMap s) (w.flatMap t)
      (s (mlast δ b w) ++ (mthru δ bs (mact δ b w)).flatMap s)
      ((macts δ bs (mact δ b w)).flatMap t)
    exact (gate_row hg b w h.1).stream (ih _ h.2)

/-- The space-time diagram follows the Mealy machine. -/
theorem tiles_evol (hg : ∀ b a, Ok b a → Gate f (s b) (t a) (s (δ b a).1) (t (δ b a).2))
    (x : ℤ → Letter) (bs : List B) (w : List A) (h : okRun δ Ok bs w) (c : ℕ) (i : ℤ)
    (hd : diag f x (w.flatMap t).length c i = w.flatMap t)
    (hc : col f x (bs.flatMap s).length c (i+1) = bs.flatMap s) :
    diag f x (w.flatMap t).length (c + (bs.flatMap s).length) i = (macts δ bs w).flatMap t ∧
    col f x (bs.flatMap s).length (c + (w.flatMap t).length) (i + 1 - (w.flatMap t).length)
      = (mthru δ bs w).flatMap s := by
  obtain ⟨h1, h2⟩ := gate_tiles hg bs w h
  have g1 := col_thru f x (w.flatMap t).length (bs.flatMap s).length c i
  have g2 := diag_acts f x (w.flatMap t).length (bs.flatMap s).length c i
  rw [hd, hc] at g1 g2
  exact ⟨g2.trans h2, g1.trans h1⟩

end Tiles

end Oca

namespace Oca
open OMA.S_mo_483436
/-- The rule 002102121. -/
def R3 : Rule := fun a b => match a, b with
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 2
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 2
  | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 1

/-- `k` copies of the word `u`. -/
def rp (k : ℕ) (u : List Letter) : List Letter := (List.replicate k u).flatten

/-- Null stream. -/
def nul (k : ℕ) : List Letter := rp k [2,2,1]
/-- Blank tape. -/
def gap (k : ℕ) : List Letter := rp k [0,1]

lemma rp_succ (k : ℕ) (u : List Letter) : rp (k+1) u = u ++ rp k u := by
  rw [rp, List.replicate_succ, List.flatten_cons, rp]

lemma rp_add (a b : ℕ) (u : List Letter) : rp (a+b) u = rp a u ++ rp b u := by
  rw [rp, List.replicate_add, List.flatten_append, rp, rp]

lemma rp_conj {x u u' : List Letter} (h : x ++ u = u' ++ x) (k : ℕ) :
    x ++ rp k u = rp k u' ++ x := by
  induction k with
  | zero => exact List.append_nil x
  | succ k ih =>
    rw [rp_succ, rp_succ, ← List.append_assoc, h, List.append_assoc, ih, List.append_assoc]

lemma rp_comm (k : ℕ) (u : List Letter) : u ++ rp k u = rp k u ++ u := rp_conj rfl k

lemma lt (s u s' u' : List Letter) (h : Gate R3 s u s' u') : Gate R3 s u s' u' := h

end Oca
namespace Asm
open OMA.S_mo_483436 Oca
lemma col_add (f : Rule) (x : ℤ → Letter) (a m c : ℕ) (i : ℤ) :
    col f x (a+m) c i = col f x a c i ++ col f x m (c+a) i := by
  induction a generalizing c with
  | zero => rw [Nat.zero_add, Nat.add_zero]; rfl
  | succ a ih =>
    rw [show a + 1 + m = (a+m) + 1 by omega]
    change evol f x c i :: col f x (a+m) (c+1) i
      = evol f x c i :: (col f x a (c+1) i ++ col f x m (c+(a+1)) i)
    rw [ih, show c + 1 + a = c + (a+1) by omega]

lemma diag_add (f : Rule) (x : ℤ → Letter) (a n c : ℕ) (i : ℤ) :
    diag f x (a+n) c i = diag f x a c i ++ diag f x n (c+a) (i-a) := by
  induction a generalizing c i with
  | zero => rw [Nat.zero_add, Nat.add_zero, Nat.cast_zero, sub_zero]; rfl
  | succ a ih =>
    rw [show a + 1 + n = (a+n) + 1 by omega]
    change evol f x c i :: diag f x (a+n) (c+1) (i-1)
      = evol f x c i :: (diag f x a (c+1) (i-1) ++ diag f x n (c+(a+1)) (i-((a+1 : ℕ) : ℤ)))
    rw [ih, show c + 1 + a = c + (a+1) by omega,
      show i - 1 - (a:ℤ) = i - ((a+1 : ℕ) : ℤ) by omega]


end Asm

namespace Train
open OMA.S_mo_483436 Oca Asm
abbrev Word := List Letter
abbrev Row := ℤ → Letter
abbrev F := Oca.R3

def Shows (x : Row) (i : ℤ) (t : ℕ) (v : Word) : Prop :=
  col F x v.length t i = v

lemma col_len (x : Row) (n t : ℕ) (i : ℤ) : (col F x n t i).length = n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) (ih (t+1))

lemma shows_append {x : Row} {i : ℤ} {t : ℕ} {a b : Word} :
    Shows x i t (a ++ b) ↔ Shows x i t a ∧ Shows x i (t+a.length) b := by
  unfold Shows
  rw [List.length_append, col_add]
  exact ⟨fun h => List.append_inj h (col_len _ _ _ _), fun h => congrArg₂ _ h.1 h.2⟩

lemma Shows.pre {x : Row} {i : ℤ} {t : ℕ} {a b : Word} (h : Shows x i t b)
    (p : a <+: b) : Shows x i t a := by
  obtain ⟨c, rfl⟩ := p
  exact (shows_append.1 h).1

lemma shows_nil (x : Row) (i : ℤ) (t : ℕ) : Shows x i t [] := rfl

lemma diag_end (x : Row) (n t : ℕ) (i : ℤ) : diag F x (n+1) t i =
    diag F x n t i ++ [evol F x (t+n) (i-n)] := by
  rw [diag_add]
  rfl

/-- The lower two edges of an initial row segment in skew coordinates. -/
structure Tile (r outp u : Word) : Prop where
  wc : outp.length = r.length
  wd : u.length = r.length
  run : ∀ x i, Reads x i r →
    col F x r.length 0 i = outp ∧ diag F x r.length 0 (i+r.length-1) = u

lemma Tile.pass {r s u a b v : Word} (h : Tile r s u) {x : Row} {i : ℤ}
    (hr : Reads x i r) (ha : Shows x (i+r.length) 0 a) (hg : Gate F a u b v) :
    Shows x i 0 (s ++ b) := by
  apply shows_append.2
  obtain ⟨h1,h2⟩ := h.run x i hr
  constructor
  · unfold Shows; rw [h.wc, h1]
  · have hb : b.length = a.length := hg.1 ▸ thru_length F a u
    have hh := col_thru F x r.length a.length 0 (i+r.length-1)
    unfold Shows at ha ⊢
    rw [sub_add_cancel, add_sub_cancel_right, h2, ha, hg.1] at hh
    rw [h.wc, hb]; exact hh

lemma act_one (a b : Letter) (u : Word) :
    act F a (u ++ [b]) = act F a u ++ [last F a (u ++ [b])] := by
  rw [act_append, last_append]
  rfl

/-- A square gate yields a horizontal row by taking the anti-diagonal through it. -/
theorem tile_exists (s u : Word) (he : s.length = u.length) :
    ∃ r, Tile r (thru F s u) (acts F s u) := by
  induction s generalizing u with
  | nil =>
    have hu : u = [] := List.eq_nil_of_length_eq_zero he.symm
    subst hu; exact ⟨[],rfl,rfl,fun _ _ _ => ⟨rfl,rfl⟩⟩
  | cons a s ih =>
    cases u using List.reverseRecOn with
    | nil => simp at he
    | append_singleton u b =>
      rw [List.length_cons, List.length_append, List.length_singleton] at he
      obtain ⟨r,h⟩ := ih (act F a u) (by rw [act_length]; omega)
      let c := last F a (u ++ [b])
      have er : s.length = r.length := (thru_length F s _).symm.trans h.wc
      refine ⟨c :: r, ?_, ?_, ?_⟩
      · rw [thru_length, List.length_cons, List.length_cons, er]
      · rw [acts_length, List.length_append, List.length_singleton, List.length_cons]; omega
      · intro x i hr
        obtain ⟨hc,hrr⟩ := reads_cons.1 hr
        obtain ⟨h1,h2⟩ := h.run x (i+1) hrr
        have h3 := col_thru F x 1 r.length 0 i
        have h4 := diag_acts F x 1 r.length 0 i
        have hx : diag F x 1 0 i = [c] := congrArg (fun y => [y]) hc
        rw [Nat.cast_one, add_sub_cancel_right, h1, hx] at h3
        rw [h1, hx] at h4
        constructor
        · change x i :: col F x r.length (0+1) i = c :: thru F s (act F a (u ++ [b]))
          rw [hc, h3, act_one, thru_append_tape]
        · rw [List.length_cons, diag_end,
            show i + ((r.length + 1 : ℕ) : ℤ) - 1 = i+1+r.length-1 by omega,
            show i + 1 + (r.length:ℤ) - 1 - r.length = i by omega, h2]
          change _ ++ diag F x 1 (0+r.length) i = acts F s (act F a (u ++ [b]))
          rw [h4, act_one, acts_append_tape]

lemma tile_gate {s u b v : Word} (he : s.length = u.length) (h : Gate F s u b v) :
    ∃ r, Tile r b v := by
  rw [← h.1, ← h.2]
  exact tile_exists s u he

def M : Word := [0,2,2,1,1,1]
def mu : Word := [0,2,2,0,1,0]

lemma mu_tile : Tile mu M (gap 3) := by
  refine ⟨rfl,rfl,?_⟩
  intro x i hr
  have h0 := hr 0 (by decide)
  have h1 := hr 1 (by decide)
  have h2 := hr 2 (by decide)
  have h3 := hr 3 (by decide)
  have h4 := hr 4 (by decide)
  have h5 := hr 5 (by decide)
  simp only [mu, List.length_cons, List.length_nil, col, diag, evol] at *
  norm_num at h0 h1 h2 h3 h4 h5 ⊢
  ring_nf at *
  rw [h0,h1,h2,h3,h4,h5]
  constructor <;> rfl

end Train
namespace Oca
open OMA.S_mo_483436
lemma rt (s u u' : List Letter) (h : Gate R3 s u s u') (k : ℕ) :
    Gate R3 s (rp k u) s (rp k u') := h.tapes k

lemma rs {s s' u : List Letter} (h : Gate R3 s u s' u) (k : ℕ) :
    Gate R3 (rp k s) u (rp k s') u := h.streams k

/-- A front `D` which every null moves by one unit through a run. -/
lemma front {M m m1 m' P X D Y R : List Letter} (hP : Gate R3 M P m P) (hX : Gate R3 m X m X)
    (hD : Gate R3 m (D ++ Y) m1 (X ++ D)) (hY : Gate R3 m1 Y m1 Y) (hR : Gate R3 m1 R m' R) :
    ∀ i j : ℕ, Gate R3 (rp i M) (P ++ (rp j X ++ (D ++ (rp i Y ++ R)))) (rp i m')
      (P ++ (rp (j+i) X ++ (D ++ R))) := by
  intro i
  induction i with
  | zero => intro j; exact gate_nil_stream R3 _
  | succ i ih =>
    intro j
    have h : Gate R3 M (P ++ (rp j X ++ (D ++ (rp (i+1) Y ++ R)))) m'
        (P ++ (rp (j+1) X ++ (D ++ (rp i Y ++ R)))) := by
      have e1 : D ++ (rp (i+1) Y ++ R) = (D ++ Y) ++ (rp i Y ++ R) := by
        rw [rp_succ, List.append_assoc, List.append_assoc]
      have e2 : rp (j+1) X ++ (D ++ (rp i Y ++ R)) = rp j X ++ ((X ++ D) ++ (rp i Y ++ R)) := by
        rw [rp_add, List.append_assoc, List.append_assoc]
        exact congrArg (fun z => rp j X ++ (z ++ (D ++ (rp i Y ++ R)))) (List.append_nil X)
      rw [e1, e2]
      exact hP.tape ((rt _ _ _ hX j).tape (hD.tape ((rt _ _ _ hY i).tape hR)))
    have := h.stream (ih (j+1))
    rw [rp_succ, rp_succ, show j + (i+1) = j + 1 + i by omega]
    exact this

/-- Equality of two words with the same runs, first form. -/
lemma eqa {L L' x u u' T T' : List Letter} (k : ℕ) (h1 : L = L' ++ x) (h2 : x ++ u = u' ++ x)
    (h3 : x ++ T = T') : L ++ (rp k u ++ T) = L' ++ (rp k u' ++ T') := by
  rw [h1, ← h3, List.append_assoc, ← List.append_assoc x, rp_conj h2, List.append_assoc]

/-- A queue symbol: six statics (one letter each) and its gaps; `g1` holds the bit. -/
def sym (g1 g2 g3 g4 g5 g6 : ℕ) : List Letter :=
  [2] ++ (rp g1 [1,2] ++ ([2] ++ (rp g2 [2,2] ++ ([1] ++ (gap g3 ++
    ([2] ++ (rp g4 [1,2] ++ ([2] ++ (rp g5 [2,2] ++ ([1] ++ gap g6))))))))))

/-- Carrier: bit 1 for `a = 1`, bit 0 for larger `a`. -/
def car (a b : ℕ) : List Letter := [1,1] ++ (nul a ++ ([1,1] ++ (nul b ++ [1,1])))

/-- The header. -/
def hdr (a b c d : ℕ) : List Letter :=
  [1] ++ (rp a [2,1,0] ++ (rp b [0,2,1] ++ ([0,2,2,1,2,1,0,0] ++ (nul c ++
    ([1,1,1] ++ (rp d [2,1,0] ++ nul 1))))))

theorem nul_gap (k n : ℕ) : Gate R3 (nul k) (gap n) (nul k) (gap n) :=
  rs (rt [2,2,1] [0,1] [0,1] (by decide) n) k

theorem one_gap (n : ℕ) : Gate R3 [1] (gap n) [1] (gap n) := rt [1] [0,1] [0,1] (by decide) n

theorem nul_sym (k g1 g2 g3 g4 g5 g6 : ℕ) :
    Gate R3 (nul k) (sym g1 g2 g3 g4 g5 g6) (nul k) (sym g1 g2 g3 g4 g5 g6) :=
  rs ((lt [2,2,1] [2] [1,2,2] [2] (by decide)).tape ((rt [1,2,2] [1,2] [1,2] (by decide) g1).tape
    ((lt [1,2,2] [2] [2,1,2] [2] (by decide)).tape ((rt [2,1,2] [2,2] [2,2] (by decide) g2).tape
    ((lt [2,1,2] [1] [2,2,1] [1] (by decide)).tape ((rt [2,2,1] [0,1] [0,1] (by decide) g3).tape
    ((lt [2,2,1] [2] [1,2,2] [2] (by decide)).tape ((rt [1,2,2] [1,2] [1,2] (by decide) g4).tape
    ((lt [1,2,2] [2] [2,1,2] [2] (by decide)).tape ((rt [2,1,2] [2,2] [2,2] (by decide) g5).tape
    ((lt [2,1,2] [1] [2,2,1] [1] (by decide)).tape (rt [2,2,1] [0,1] [0,1] (by decide) g6)))))))))))) k

lemma hdr_unit (a b c d : ℕ) :
    Gate R3 (hdr (a+1) b (c+1) d) [0,1] (hdr (a+1) b (c+1) d) [0,1] := by
  have h1 : Gate R3 [1,2,1,0] [0,1] [1,2,1,0] [1,0] := by decide
  have h2 : Gate R3 (rp a [2,1,0]) [1,0] (rp a [2,1,0]) [1,0] := rs (by decide) a
  have h3 : Gate R3 (rp b [0,2,1] ++ [0,2,2,1,2,1,0,0,2,2,1]) [1,0]
      (rp b [0,2,1] ++ [0,2,2,1,2,1,0,0,2,2,1]) [0,1] := by
    rcases b with _ | b
    · exact lt [0,2,2,1,2,1,0,0,2,2,1] [1,0] [0,2,2,1,2,1,0,0,2,2,1] [0,1] (by decide)
    · have h : Gate R3 (rp b [0,2,1]) [2,1] (rp b [0,2,1]) [2,1] := rs (by decide) b
      exact (lt [0,2,1] [1,0] [0,2,1] [2,1] (by decide)).stream (h.stream
        (lt [0,2,2,1,2,1,0,0,2,2,1] [2,1] [0,2,2,1,2,1,0,0,2,2,1] [0,1] (by decide)))
  have h4 : Gate R3 (nul c) [0,1] (nul c) [0,1] := rs (by decide) c
  have h5 : Gate R3 ([1,1,1] ++ (rp d [2,1,0] ++ [2,2,1])) [0,1]
      ([1,1,1] ++ (rp d [2,1,0] ++ [2,2,1])) [0,1] := by
    rcases d with _ | d
    · exact lt [1,1,1,2,2,1] [0,1] [1,1,1,2,2,1] [0,1] (by decide)
    · have h : Gate R3 (rp d [2,1,0]) [1,0] (rp d [2,1,0]) [1,0] := rs (by decide) d
      exact (lt [1,1,1,2,1,0] [0,1] [1,1,1,2,1,0] [1,0] (by decide)).stream (h.stream
        (lt [2,2,1] [1,0] [2,2,1] [0,1] (by decide)))
  have h := h1.stream (h2.stream (h3.stream (h4.stream h5)))
  have e : hdr (a+1) b (c+1) d = [1,2,1,0] ++ (rp a [2,1,0] ++
      ((rp b [0,2,1] ++ [0,2,2,1,2,1,0,0,2,2,1]) ++ (nul c ++
        ([1,1,1] ++ (rp d [2,1,0] ++ [2,2,1]))))) := by
    rw [List.append_assoc (rp b [0,2,1])]; rfl
  rw [e]; exact h

theorem hdr_gap (a b c d n : ℕ) :
    Gate R3 (hdr (a+1) b (c+1) d) (gap n) (hdr (a+1) b (c+1) d) (gap n) :=
  rt _ _ _ (hdr_unit a b c d) n
lemma carry4_aux (v1 v2 v3 v4 v5 v6 : ℕ) : Gate R3 [1,1,2,2,1,2,2,1,2,2,1]
    ([2,1,2,1,2] ++ (rp v1 [1,2] ++ ([2,2,2,2,2] ++ (rp v2 [2,2] ++ ([1,0,1,0,1] ++ (rp v3 [0,1] ++ ([2,1,2,1,2] ++ (rp v4 [1,2] ++ ([2,2,2,2,2] ++ (rp v5 [2,2] ++ ([1,0,1,0,1] ++ (rp v6 [0,1]))))))))))))
    [2,2,1,2,2,1,1,1,2,2,1]
    ([2,1,2,1,2] ++ (rp v1 [1,2] ++ ([2,2,2,2,2] ++ (rp v2 [2,2] ++ ([1,0,1,0,1] ++ (rp v3 [0,1] ++ ([2,1,2,1,2] ++ (rp v4 [1,2] ++ ([2,2,2,2,2] ++ (rp v5 [2,2] ++ ([1,0,1,0,1] ++ (rp v6 [0,1])))))))))))) :=
  ((lt [1,1,2,2,1,2,2,1,2,2,1] [2,1,2,1,2] [1,1,1,2,2,1,2,2,1,2,2] [2,1,2,1,2] (by decide)).tape
    ((rt [1,1,1,2,2,1,2,2,1,2,2] [1,2] [1,2] (by decide) v1).tape
    ((lt [1,1,1,2,2,1,2,2,1,2,2] [2,2,2,2,2] [2,1,1,1,2,2,1,2,2,1,2] [2,2,2,2,2] (by decide)).tape
    ((rt [2,1,1,1,2,2,1,2,2,1,2] [2,2] [2,2] (by decide) v2).tape
    ((lt [2,1,1,1,2,2,1,2,2,1,2] [1,0,1,0,1] [2,2,1,1,1,2,2,1,2,2,1] [1,0,1,0,1] (by decide)).tape
    ((rt [2,2,1,1,1,2,2,1,2,2,1] [0,1] [0,1] (by decide) v3).tape
    ((lt [2,2,1,1,1,2,2,1,2,2,1] [2,1,2,1,2] [1,2,2,1,1,1,2,2,1,2,2] [2,1,2,1,2] (by decide)).tape
    ((rt [1,2,2,1,1,1,2,2,1,2,2] [1,2] [1,2] (by decide) v4).tape
    ((lt [1,2,2,1,1,1,2,2,1,2,2] [2,2,2,2,2] [2,1,2,2,1,1,1,2,2,1,2] [2,2,2,2,2] (by decide)).tape
    ((rt [2,1,2,2,1,1,1,2,2,1,2] [2,2] [2,2] (by decide) v5).tape
    ((lt [2,1,2,2,1,1,1,2,2,1,2] [1,0,1,0,1] [2,2,1,2,2,1,1,1,2,2,1] [1,0,1,0,1] (by decide)).tape
    (rt [2,2,1,2,2,1,1,1,2,2,1] [0,1] [0,1] (by decide) v6))))))))))))

lemma carry85_aux (v1 v2 v3 v4 v5 v6 : ℕ) : Gate R3 [1,1,2,2,1,1,1,2,2,1,2,2,1,2,2,1]
    ([2,1,2,1,2] ++ (rp v1 [1,2] ++ ([2,2,2,2,2] ++ (rp v2 [2,2] ++ ([1,0,1,0,1] ++ (rp v3 [0,1] ++ ([2,1,2,1,2] ++ (rp v4 [1,2] ++ ([2,2,2,2,2] ++ (rp v5 [2,2] ++ ([1,0,1,0,1] ++ (rp v6 [0,1]))))))))))))
    [2,2,1,2,2,1,1,1,2,2,1,1,1,2,2,1]
    ([2,1,2,1,2] ++ (rp v1 [1,2] ++ ([2,2,2,2,2] ++ (rp v2 [2,2] ++ ([1,0,1,0,1] ++ (rp v3 [0,1] ++ ([2,1,2,1,2] ++ (rp v4 [1,2] ++ ([2,2,2,2,2] ++ (rp v5 [2,2] ++ ([1,0,1,0,1] ++ (rp v6 [0,1])))))))))))) :=
  ((lt [1,1,2,2,1,1,1,2,2,1,2,2,1,2,2,1] [2,1,2,1,2] [1,1,1,2,2,1,1,1,2,2,1,2,2,1,2,2] [2,1,2,1,2] (by decide)).tape
    ((rt [1,1,1,2,2,1,1,1,2,2,1,2,2,1,2,2] [1,2] [1,2] (by decide) v1).tape
    ((lt [1,1,1,2,2,1,1,1,2,2,1,2,2,1,2,2] [2,2,2,2,2] [2,1,1,1,2,2,1,1,1,2,2,1,2,2,1,2] [2,2,2,2,2] (by decide)).tape
    ((rt [2,1,1,1,2,2,1,1,1,2,2,1,2,2,1,2] [2,2] [2,2] (by decide) v2).tape
    ((lt [2,1,1,1,2,2,1,1,1,2,2,1,2,2,1,2] [1,0,1,0,1] [2,2,1,1,1,2,2,1,1,1,2,2,1,2,2,1] [1,0,1,0,1] (by decide)).tape
    ((rt [2,2,1,1,1,2,2,1,1,1,2,2,1,2,2,1] [0,1] [0,1] (by decide) v3).tape
    ((lt [2,2,1,1,1,2,2,1,1,1,2,2,1,2,2,1] [2,1,2,1,2] [1,2,2,1,1,1,2,2,1,1,1,2,2,1,2,2] [2,1,2,1,2] (by decide)).tape
    ((rt [1,2,2,1,1,1,2,2,1,1,1,2,2,1,2,2] [1,2] [1,2] (by decide) v4).tape
    ((lt [1,2,2,1,1,1,2,2,1,1,1,2,2,1,2,2] [2,2,2,2,2] [2,1,2,2,1,1,1,2,2,1,1,1,2,2,1,2] [2,2,2,2,2] (by decide)).tape
    ((rt [2,1,2,2,1,1,1,2,2,1,1,1,2,2,1,2] [2,2] [2,2] (by decide) v5).tape
    ((lt [2,1,2,2,1,1,1,2,2,1,1,1,2,2,1,2] [1,0,1,0,1] [2,2,1,2,2,1,1,1,2,2,1,1,1,2,2,1] [1,0,1,0,1] (by decide)).tape
    (rt [2,2,1,2,2,1,1,1,2,2,1,1,1,2,2,1] [0,1] [0,1] (by decide) v6))))))))))))

/-- One mover 4 crosses a symbol. -/
theorem four_sym (k v1 v2 v3 v4 v5 v6 : ℕ) :
    Gate R3 ([1,1] ++ nul (k+3)) (sym (v1+2) (v2+2) (v3+2) (v4+2) (v5+2) (v6+2))
      (nul 2 ++ ([1,1] ++ nul (k+1))) (sym (v1+2) (v2+2) (v3+2) (v4+2) (v5+2) (v6+2)) :=
  Gate.stream (f := R3) (a := [1,1,2,2,1,2,2,1,2,2,1]) (a' := [2,2,1,2,2,1,1,1,2,2,1])
    (carry4_aux v1 v2 v3 v4 v5 v6) (nul_sym k (v1+2) (v2+2) (v3+2) (v4+2) (v5+2) (v6+2))

/-- Two movers one null apart cross a symbol. -/
theorem pair_sym (k v1 v2 v3 v4 v5 v6 : ℕ) :
    Gate R3 ([1,1,2,2,1,1,1] ++ nul (k+3)) (sym (v1+2) (v2+2) (v3+2) (v4+2) (v5+2) (v6+2))
      (nul 2 ++ ([1,1,2,2,1,1,1] ++ nul (k+1))) (sym (v1+2) (v2+2) (v3+2) (v4+2) (v5+2) (v6+2)) :=
  Gate.stream (f := R3) (a := [1,1,2,2,1,1,1,2,2,1,2,2,1,2,2,1]) (a' := [2,2,1,2,2,1,1,1,2,2,1,1,1,2,2,1])
    (carry85_aux v1 v2 v3 v4 v5 v6) (nul_sym k (v1+2) (v2+2) (v3+2) (v4+2) (v5+2) (v6+2))

lemma nul_shift (k : ℕ) (w : List Letter) : nul (k+1) ++ (nul 2 ++ w) = nul (k+3) ++ w := by
  rw [← List.append_assoc]; exact congrArg (· ++ w) (rp_add (k+1) 2 [2,2,1]).symm

/-- Carrier 4,4,4 (bit 0) crosses a symbol: two nulls more in front, two less behind. -/
theorem carry0 (a b k v1 v2 v3 v4 v5 v6 : ℕ) :
    Gate R3 (car (a+3) (b+3) ++ nul (k+3)) (sym (v1+2) (v2+2) (v3+2) (v4+2) (v5+2) (v6+2))
      (nul 2 ++ (car (a+3) (b+3) ++ nul (k+1))) (sym (v1+2) (v2+2) (v3+2) (v4+2) (v5+2) (v6+2)) := by
  have h := (four_sym a v1 v2 v3 v4 v5 v6).stream ((four_sym b v1 v2 v3 v4 v5 v6).stream
    (four_sym k v1 v2 v3 v4 v5 v6))
  simp only [List.append_assoc, nul_shift] at h
  simp only [car, List.append_assoc]
  exact h

/-- Carrier 85,4 (bit 1) crosses a symbol. -/
theorem carry1 (b k v1 v2 v3 v4 v5 v6 : ℕ) :
    Gate R3 (car 1 (b+3) ++ nul (k+3)) (sym (v1+2) (v2+2) (v3+2) (v4+2) (v5+2) (v6+2))
      (nul 2 ++ (car 1 (b+3) ++ nul (k+1))) (sym (v1+2) (v2+2) (v3+2) (v4+2) (v5+2) (v6+2)) := by
  have h := (pair_sym b v1 v2 v3 v4 v5 v6).stream (four_sym k v1 v2 v3 v4 v5 v6)
  simp only [List.append_assoc, nul_shift] at h
  simp only [car, List.append_assoc]
  exact h

lemma near1 (v1 v2 v3 v4 v5 v6 : ℕ) : Gate R3 [1,2,1,0]
    ([2,1,2,1,2,1,2] ++ (rp v1 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v2 [2,2] ++ ([1,0,1,0,1,0,1] ++ (rp v3 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v4 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v5 [2,2] ++ ([1,0,1,0,1,0,1] ++ (rp v6 [0,1]))))))))))))
    [2,2,1,2]
    ([0,1,2,2,1,0,1] ++ (rp v1 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v2 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v3 [2,2] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v5 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v6 [2,2])))))))))))) :=
  ((lt [1,2,1,0] [2,1,2,1,2,1,2] [1,2,2,1] [0,1,2,2,1,0,1] (by decide)).tape
    ((rt [1,2,2,1] [1,2] [0,1] (by decide) v1).tape
    ((lt [1,2,2,1] [2,2,2,2,2,2,2] [2,1,2,2] [2,1,2,1,2,1,2] (by decide)).tape
    ((rt [2,1,2,2] [2,2] [1,2] (by decide) v2).tape
    ((lt [2,1,2,2] [1,0,1,0,1,0,1] [2,2,1,2] [2,2,2,2,2,2,2] (by decide)).tape
    ((rt [2,2,1,2] [0,1] [2,2] (by decide) v3).tape
    ((lt [2,2,1,2] [2,1,2,1,2,1,2] [1,2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [1,2,2,1] [1,2] [0,1] (by decide) v4).tape
    ((lt [1,2,2,1] [2,2,2,2,2,2,2] [2,1,2,2] [2,1,2,1,2,1,2] (by decide)).tape
    ((rt [2,1,2,2] [2,2] [1,2] (by decide) v5).tape
    ((lt [2,1,2,2] [1,0,1,0,1,0,1] [2,2,1,2] [2,2,2,2,2,2,2] (by decide)).tape
    (rt [2,2,1,2] [0,1] [2,2] (by decide) v6))))))))))))

lemma near2 (v1 v2 v3 v4 v5 v6 : ℕ) : Gate R3 (rp v1 [2,1,0])
    ([0,1,2,2,1,0,1] ++ (rp v1 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v2 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v3 [2,2] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v5 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v6 [2,2]))))))))))))
    (rp v1 [2,1,2])
    ([] ++ (rp v1 [1,0] ++ ([0,1,2,2,1,0,1,2,1,2,1,2,1,2] ++ (rp v2 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v3 [2,2] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v5 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v6 [2,2])))))))))))) := by
  have h := front (M := [2,1,0]) (m := [2,1,0]) (m1 := [2,2,1]) (m' := [2,1,2]) (P := []) (X := [1,0]) (D := [0,1,2,2,1,0,1]) (Y := [0,1])
    (by decide) (by decide) (by decide) (by decide)
    (((lt [2,2,1] [2,1,2,1,2,1,2] [1,2,2] [2,1,2,1,2,1,2] (by decide)).tape
    ((rt [1,2,2] [1,2] [1,2] (by decide) v2).tape
    ((lt [1,2,2] [2,2,2,2,2,2,2] [2,1,2] [2,2,2,2,2,2,2] (by decide)).tape
    ((rt [2,1,2] [2,2] [2,2] (by decide) v3).tape
    ((lt [2,1,2] [1,0,1,0,1,0,1] [2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [2,2,1] [0,1] [0,1] (by decide) v4).tape
    ((lt [2,2,1] [2,1,2,1,2,1,2] [1,2,2] [2,1,2,1,2,1,2] (by decide)).tape
    ((rt [1,2,2] [1,2] [1,2] (by decide) v5).tape
    ((lt [1,2,2] [2,2,2,2,2,2,2] [2,1,2] [2,2,2,2,2,2,2] (by decide)).tape
    (rt [2,1,2] [2,2] [2,2] (by decide) v6))))))))))) v1 0
  rw [Nat.zero_add] at h
  exact h

lemma near3 (v1 v2 v3 v4 v5 v6 : ℕ) : Gate R3 [2,1,0,2,1,0,2,1,0,2,1,0]
    ([] ++ (rp v1 [1,0] ++ ([0,1,2,2,1,0,1,2,1,2,1,2,1,2] ++ (rp v2 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v3 [2,2] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v5 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v6 [2,2]))))))))))))
    [2,1,2,2,1,2,2,1,2,2,1,2]
    ([] ++ (rp v1 [1,0] ++ ([1,0,1,0,1,0,1,0,1,0,1,0,1,0] ++ (rp v2 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v3 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v4 [1,2] ++ ([2,1,2,1,2,1,2] ++ (rp v5 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v6 [2,2])))))))))))) :=
  ((lt [2,1,0,2,1,0,2,1,0,2,1,0] [] [2,1,0,2,1,0,2,1,0,2,1,0] [] (by decide)).tape
    ((rt [2,1,0,2,1,0,2,1,0,2,1,0] [1,0] [1,0] (by decide) v1).tape
    ((lt [2,1,0,2,1,0,2,1,0,2,1,0] [0,1,2,2,1,0,1,2,1,2,1,2,1,2] [1,2,2,1,2,1,0,0,0,2,1,0] [1,0,1,0,1,0,1,0,1,0,1,0,1,0] (by decide)).tape
    ((rt [1,2,2,1,2,1,0,0,0,2,1,0] [1,2] [1,0] (by decide) v2).tape
    ((lt [1,2,2,1,2,1,0,0,0,2,1,0] [2,2,2,2,2,2,2] [2,1,2,2,1,1,1,1,1,2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [2,1,2,2,1,1,1,1,1,2,2,1] [2,2] [0,1] (by decide) v3).tape
    ((lt [2,1,2,2,1,1,1,1,1,2,2,1] [1,0,1,0,1,0,1] [2,2,1,2,2,1,1,2,2,1,2,2] [2,1,2,1,2,1,2] (by decide)).tape
    ((rt [2,2,1,2,2,1,1,2,2,1,2,2] [0,1] [1,2] (by decide) v4).tape
    ((lt [2,2,1,2,2,1,1,2,2,1,2,2] [2,1,2,1,2,1,2] [1,2,2,1,2,2,1,2,2,1,2,2] [2,1,2,1,2,1,2] (by decide)).tape
    ((rt [1,2,2,1,2,2,1,2,2,1,2,2] [1,2] [1,2] (by decide) v5).tape
    ((lt [1,2,2,1,2,2,1,2,2,1,2,2] [2,2,2,2,2,2,2] [2,1,2,2,1,2,2,1,2,2,1,2] [2,2,2,2,2,2,2] (by decide)).tape
    (rt [2,1,2,2,1,2,2,1,2,2,1,2] [2,2] [2,2] (by decide) v6))))))))))))

lemma near4 (v1 v2 v3 v4 v5 v6 a : ℕ) : Gate R3 (rp a [2,1,0])
    ([] ++ (rp v1 [1,0] ++ ([1,0,1,0,1,0,1,0,1,0,1,0,1,0] ++ (rp v2 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v3 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v4 [1,2] ++ ([2,1,2,1,2,1,2] ++ (rp v5 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v6 [2,2]))))))))))))
    (rp a [2,1,2])
    ([] ++ (rp v1 [1,0] ++ ([1,0,1,0,1,0,1,0,1,0,1,0,1,0] ++ (rp v2 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v3 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v4 [1,2] ++ ([2,1,2,1,2,1,2] ++ (rp v5 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v6 [2,2])))))))))))) :=
  rs ((lt [2,1,0] [] [2,1,0] [] (by decide)).tape
    ((rt [2,1,0] [1,0] [1,0] (by decide) v1).tape
    ((lt [2,1,0] [1,0,1,0,1,0,1,0,1,0,1,0,1,0] [2,1,0] [1,0,1,0,1,0,1,0,1,0,1,0,1,0] (by decide)).tape
    ((rt [2,1,0] [1,0] [1,0] (by decide) v2).tape
    ((lt [2,1,0] [1,0,1,0,1,0,1] [2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [2,2,1] [0,1] [0,1] (by decide) v3).tape
    ((lt [2,2,1] [2,1,2,1,2,1,2] [1,2,2] [2,1,2,1,2,1,2] (by decide)).tape
    ((rt [1,2,2] [1,2] [1,2] (by decide) v4).tape
    ((lt [1,2,2] [2,1,2,1,2,1,2] [1,2,2] [2,1,2,1,2,1,2] (by decide)).tape
    ((rt [1,2,2] [1,2] [1,2] (by decide) v5).tape
    ((lt [1,2,2] [2,2,2,2,2,2,2] [2,1,2] [2,2,2,2,2,2,2] (by decide)).tape
    (rt [2,1,2] [2,2] [2,2] (by decide) v6)))))))))))) a

lemma near5 (v1 v2 v3 v4 v5 v6 : ℕ) : Gate R3 [0,2,1]
    ([] ++ (rp v1 [1,0] ++ ([1,0,1,0,1,0,1,0,1,0,1,0,1,0] ++ (rp v2 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v3 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v4 [1,2] ++ ([2,1,2,1,2,1,2] ++ (rp v5 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v6 [2,2]))))))))))))
    [2,1,2]
    ([] ++ (rp v1 [2,1] ++ ([2,1,2,1,2,1,2,1,2,1,2,1,2,1] ++ (rp v2 [2,1] ++ ([2,1,2,1,2,1,2] ++ (rp v3 [1,2] ++ ([2,1,2,1,2,1,2] ++ (rp v4 [1,2] ++ ([2,1,2,1,2,1,2] ++ (rp v5 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v6 [2,2])))))))))))) :=
  ((lt [0,2,1] [] [0,2,1] [] (by decide)).tape
    ((rt [0,2,1] [1,0] [2,1] (by decide) v1).tape
    ((lt [0,2,1] [1,0,1,0,1,0,1,0,1,0,1,0,1,0] [0,2,1] [2,1,2,1,2,1,2,1,2,1,2,1,2,1] (by decide)).tape
    ((rt [0,2,1] [1,0] [2,1] (by decide) v2).tape
    ((lt [0,2,1] [1,0,1,0,1,0,1] [1,2,2] [2,1,2,1,2,1,2] (by decide)).tape
    ((rt [1,2,2] [0,1] [1,2] (by decide) v3).tape
    ((lt [1,2,2] [2,1,2,1,2,1,2] [1,2,2] [2,1,2,1,2,1,2] (by decide)).tape
    ((rt [1,2,2] [1,2] [1,2] (by decide) v4).tape
    ((lt [1,2,2] [2,1,2,1,2,1,2] [1,2,2] [2,1,2,1,2,1,2] (by decide)).tape
    ((rt [1,2,2] [1,2] [1,2] (by decide) v5).tape
    ((lt [1,2,2] [2,2,2,2,2,2,2] [2,1,2] [2,2,2,2,2,2,2] (by decide)).tape
    (rt [2,1,2] [2,2] [2,2] (by decide) v6))))))))))))

lemma near6 (v1 v2 v3 v4 v5 v6 b : ℕ) : Gate R3 (rp b [0,2,1])
    ([] ++ (rp v1 [2,1] ++ ([2,1,2,1,2,1,2,1,2,1,2,1,2,1] ++ (rp v2 [2,1] ++ ([2,1,2,1,2,1,2] ++ (rp v3 [1,2] ++ ([2,1,2,1,2,1,2] ++ (rp v4 [1,2] ++ ([2,1,2,1,2,1,2] ++ (rp v5 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v6 [2,2]))))))))))))
    (rp b [2,1,2])
    ([] ++ (rp v1 [2,1] ++ ([2,1,2,1,2,1,2,1,2,1,2,1,2,1] ++ (rp v2 [2,1] ++ ([2,1,2,1,2,1,2] ++ (rp v3 [1,2] ++ ([2,1,2,1,2,1,2] ++ (rp v4 [1,2] ++ ([2,1,2,1,2,1,2] ++ (rp v5 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v6 [2,2])))))))))))) :=
  rs ((lt [0,2,1] [] [0,2,1] [] (by decide)).tape
    ((rt [0,2,1] [2,1] [2,1] (by decide) v1).tape
    ((lt [0,2,1] [2,1,2,1,2,1,2,1,2,1,2,1,2,1] [0,2,1] [2,1,2,1,2,1,2,1,2,1,2,1,2,1] (by decide)).tape
    ((rt [0,2,1] [2,1] [2,1] (by decide) v2).tape
    ((lt [0,2,1] [2,1,2,1,2,1,2] [1,2,2] [2,1,2,1,2,1,2] (by decide)).tape
    ((rt [1,2,2] [1,2] [1,2] (by decide) v3).tape
    ((lt [1,2,2] [2,1,2,1,2,1,2] [1,2,2] [2,1,2,1,2,1,2] (by decide)).tape
    ((rt [1,2,2] [1,2] [1,2] (by decide) v4).tape
    ((lt [1,2,2] [2,1,2,1,2,1,2] [1,2,2] [2,1,2,1,2,1,2] (by decide)).tape
    ((rt [1,2,2] [1,2] [1,2] (by decide) v5).tape
    ((lt [1,2,2] [2,2,2,2,2,2,2] [2,1,2] [2,2,2,2,2,2,2] (by decide)).tape
    (rt [2,1,2] [2,2] [2,2] (by decide) v6)))))))))))) b

lemma near7 (v1 v2 v3 v4 v5 v6 : ℕ) : Gate R3 [0,2,2,1,2,1,0,0,2,2,1,2,2,1]
    ([] ++ (rp v1 [2,1] ++ ([2,1,2,1,2,1,2,1,2,1,2,1,2,1] ++ (rp v2 [2,1] ++ ([2,1,2,1,2,1,2] ++ (rp v3 [1,2] ++ ([2,1,2,1,2,1,2] ++ (rp v4 [1,2] ++ ([2,1,2,1,2,1,2] ++ (rp v5 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v6 [2,2]))))))))))))
    [2,1,2,2,1,2,2,1,2,2,1,2,2,1]
    ([] ++ (rp v1 [0,1] ++ ([0,1,0,1,0,1,0,1,0,1,0,1,0,1] ++ (rp v2 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v3 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([2,2,1,0,1,0,1] ++ (rp v5 [0,1] ++ ([2,2,1,0,1,0,1] ++ (rp v6 [0,1])))))))))))) :=
  ((lt [0,2,2,1,2,1,0,0,2,2,1,2,2,1] [] [0,2,2,1,2,1,0,0,2,2,1,2,2,1] [] (by decide)).tape
    ((rt [0,2,2,1,2,1,0,0,2,2,1,2,2,1] [2,1] [0,1] (by decide) v1).tape
    ((lt [0,2,2,1,2,1,0,0,2,2,1,2,2,1] [2,1,2,1,2,1,2,1,2,1,2,1,2,1] [0,2,2,1,2,1,0,0,2,2,1,2,2,1] [0,1,0,1,0,1,0,1,0,1,0,1,0,1] (by decide)).tape
    ((rt [0,2,2,1,2,1,0,0,2,2,1,2,2,1] [2,1] [0,1] (by decide) v2).tape
    ((lt [0,2,2,1,2,1,0,0,2,2,1,2,2,1] [2,1,2,1,2,1,2] [1,2,1,0,2,2,1,1,2,1,0,2,1,0] [0,1,0,1,0,1,0] (by decide)).tape
    ((rt [1,2,1,0,2,2,1,1,2,1,0,2,1,0] [1,2] [1,0] (by decide) v3).tape
    ((lt [1,2,1,0,2,2,1,1,2,1,0,2,1,0] [2,1,2,1,2,1,2] [1,2,2,1,2,2,1,1,1,1,1,2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [1,2,2,1,2,2,1,1,1,1,1,2,2,1] [1,2] [0,1] (by decide) v4).tape
    ((lt [1,2,2,1,2,2,1,1,1,1,1,2,2,1] [2,1,2,1,2,1,2] [1,2,2,1,2,2,1,1,2,2,1,2,2,1] [2,2,1,0,1,0,1] (by decide)).tape
    ((rt [1,2,2,1,2,2,1,1,2,2,1,2,2,1] [1,2] [0,1] (by decide) v5).tape
    ((lt [1,2,2,1,2,2,1,1,2,2,1,2,2,1] [2,2,2,2,2,2,2] [2,1,2,2,1,2,2,1,2,2,1,2,2,1] [2,2,1,0,1,0,1] (by decide)).tape
    (rt [2,1,2,2,1,2,2,1,2,2,1,2,2,1] [2,2] [0,1] (by decide) v6))))))))))))

lemma near8 (v1 v2 v3 v4 v5 v6 c : ℕ) : Gate R3 (rp c [2,2,1])
    ([] ++ (rp v1 [0,1] ++ ([0,1,0,1,0,1,0,1,0,1,0,1,0,1] ++ (rp v2 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v3 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([2,2,1,0,1,0,1] ++ (rp v5 [0,1] ++ ([2,2,1,0,1,0,1] ++ (rp v6 [0,1]))))))))))))
    (rp c [2,2,1])
    ([] ++ (rp v1 [0,1] ++ ([0,1,0,1,0,1,0,1,0,1,0,1,0,1] ++ (rp v2 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v3 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([2,2,1,0,1,0,1] ++ (rp v5 [0,1] ++ ([2,2,1,0,1,0,1] ++ (rp v6 [0,1])))))))))))) :=
  rs ((lt [2,2,1] [] [2,2,1] [] (by decide)).tape
    ((rt [2,2,1] [0,1] [0,1] (by decide) v1).tape
    ((lt [2,2,1] [0,1,0,1,0,1,0,1,0,1,0,1,0,1] [2,2,1] [0,1,0,1,0,1,0,1,0,1,0,1,0,1] (by decide)).tape
    ((rt [2,2,1] [0,1] [0,1] (by decide) v2).tape
    ((lt [2,2,1] [0,1,0,1,0,1,0] [2,1,0] [0,1,0,1,0,1,0] (by decide)).tape
    ((rt [2,1,0] [1,0] [1,0] (by decide) v3).tape
    ((lt [2,1,0] [1,0,1,0,1,0,1] [2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [2,2,1] [0,1] [0,1] (by decide) v4).tape
    ((lt [2,2,1] [2,2,1,0,1,0,1] [2,2,1] [2,2,1,0,1,0,1] (by decide)).tape
    ((rt [2,2,1] [0,1] [0,1] (by decide) v5).tape
    ((lt [2,2,1] [2,2,1,0,1,0,1] [2,2,1] [2,2,1,0,1,0,1] (by decide)).tape
    (rt [2,2,1] [0,1] [0,1] (by decide) v6)))))))))))) c

lemma near9 (v1 v2 v3 v4 v5 v6 : ℕ) : Gate R3 [1,1,1,2,1,0,2,1,0]
    ([] ++ (rp v1 [0,1] ++ ([0,1,0,1,0,1,0,1,0,1,0,1,0,1] ++ (rp v2 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v3 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([2,2,1,0,1,0,1] ++ (rp v5 [0,1] ++ ([2,2,1,0,1,0,1] ++ (rp v6 [0,1]))))))))))))
    [1,1,2,2,1,1,1,2,2]
    ([] ++ (rp v1 [1,0] ++ ([1,0,1,0,1,0,1,0,1,0,1,0,1,0] ++ (rp v2 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v3 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v4 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v5 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v6 [1,2])))))))))))) :=
  ((lt [1,1,1,2,1,0,2,1,0] [] [1,1,1,2,1,0,2,1,0] [] (by decide)).tape
    ((rt [1,1,1,2,1,0,2,1,0] [0,1] [1,0] (by decide) v1).tape
    ((lt [1,1,1,2,1,0,2,1,0] [0,1,0,1,0,1,0,1,0,1,0,1,0,1] [1,1,1,2,1,0,2,1,0] [1,0,1,0,1,0,1,0,1,0,1,0,1,0] (by decide)).tape
    ((rt [1,1,1,2,1,0,2,1,0] [0,1] [1,0] (by decide) v2).tape
    ((lt [1,1,1,2,1,0,2,1,0] [0,1,0,1,0,1,0] [0,0,0,2,2,1,2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [0,0,0,2,2,1,2,2,1] [1,0] [0,1] (by decide) v3).tape
    ((lt [0,0,0,2,2,1,2,2,1] [1,0,1,0,1,0,1] [1,1,1,2,1,0,2,1,0] [0,1,0,1,0,1,0] (by decide)).tape
    ((rt [1,1,1,2,1,0,2,1,0] [0,1] [1,0] (by decide) v4).tape
    ((lt [1,1,1,2,1,0,2,1,0] [2,2,1,0,1,0,1] [1,2,2,1,1,1,2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [1,2,2,1,1,1,2,2,1] [0,1] [0,1] (by decide) v5).tape
    ((lt [1,2,2,1,1,1,2,2,1] [2,2,1,0,1,0,1] [1,1,2,2,1,1,1,2,2] [2,1,2,1,2,1,2] (by decide)).tape
    (rt [1,1,2,2,1,1,1,2,2] [0,1] [1,2] (by decide) v6))))))))))))

lemma near10 (v1 v2 v3 v4 v5 v6 d : ℕ) : Gate R3 (rp d [2,1,0])
    ([] ++ (rp v1 [1,0] ++ ([1,0,1,0,1,0,1,0,1,0,1,0,1,0] ++ (rp v2 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v3 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v4 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v5 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v6 [1,2]))))))))))))
    (rp d [1,2,2])
    ([] ++ (rp v1 [1,0] ++ ([1,0,1,0,1,0,1,0,1,0,1,0,1,0] ++ (rp v2 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v3 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v4 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v5 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v6 [1,2])))))))))))) :=
  rs ((lt [2,1,0] [] [2,1,0] [] (by decide)).tape
    ((rt [2,1,0] [1,0] [1,0] (by decide) v1).tape
    ((lt [2,1,0] [1,0,1,0,1,0,1,0,1,0,1,0,1,0] [2,1,0] [1,0,1,0,1,0,1,0,1,0,1,0,1,0] (by decide)).tape
    ((rt [2,1,0] [1,0] [1,0] (by decide) v2).tape
    ((lt [2,1,0] [1,0,1,0,1,0,1] [2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [2,2,1] [0,1] [0,1] (by decide) v3).tape
    ((lt [2,2,1] [0,1,0,1,0,1,0] [2,1,0] [0,1,0,1,0,1,0] (by decide)).tape
    ((rt [2,1,0] [1,0] [1,0] (by decide) v4).tape
    ((lt [2,1,0] [1,0,1,0,1,0,1] [2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [2,2,1] [0,1] [0,1] (by decide) v5).tape
    ((lt [2,2,1] [2,1,2,1,2,1,2] [1,2,2] [2,1,2,1,2,1,2] (by decide)).tape
    (rt [1,2,2] [1,2] [1,2] (by decide) v6)))))))))))) d

lemma near11 (v1 v2 v3 v4 v5 v6 : ℕ) : Gate R3 [2,2,1,2,2,1]
    ([] ++ (rp v1 [1,0] ++ ([1,0,1,0,1,0,1,0,1,0,1,0,1,0] ++ (rp v2 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v3 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v4 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v5 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v6 [1,2]))))))))))))
    [1,1,1,2,2,1]
    ([] ++ (rp v1 [0,1] ++ ([0,1,0,1,0,1,0,1,0,1,0,1,0,1] ++ (rp v2 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v3 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v5 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v6 [0,1])))))))))))) :=
  ((lt [2,2,1,2,2,1] [] [2,2,1,2,2,1] [] (by decide)).tape
    ((rt [2,2,1,2,2,1] [1,0] [0,1] (by decide) v1).tape
    ((lt [2,2,1,2,2,1] [1,0,1,0,1,0,1,0,1,0,1,0,1,0] [2,2,1,2,2,1] [0,1,0,1,0,1,0,1,0,1,0,1,0,1] (by decide)).tape
    ((rt [2,2,1,2,2,1] [1,0] [0,1] (by decide) v2).tape
    ((lt [2,2,1,2,2,1] [1,0,1,0,1,0,1] [2,1,0,2,1,0] [0,1,0,1,0,1,0] (by decide)).tape
    ((rt [2,1,0,2,1,0] [0,1] [1,0] (by decide) v3).tape
    ((lt [2,1,0,2,1,0] [0,1,0,1,0,1,0] [2,2,1,2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [2,2,1,2,2,1] [1,0] [0,1] (by decide) v4).tape
    ((lt [2,2,1,2,2,1] [1,0,1,0,1,0,1] [2,1,0,2,1,0] [0,1,0,1,0,1,0] (by decide)).tape
    ((rt [2,1,0,2,1,0] [0,1] [1,0] (by decide) v5).tape
    ((lt [2,1,0,2,1,0] [2,1,2,1,2,1,2] [1,1,1,2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    (rt [1,1,1,2,2,1] [1,2] [0,1] (by decide) v6))))))))))))

lemma near12 (v1 v2 v3 v4 v5 v6 e : ℕ) : Gate R3 (rp e [2,2,1])
    ([] ++ (rp v1 [0,1] ++ ([0,1,0,1,0,1,0,1,0,1,0,1,0,1] ++ (rp v2 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v3 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v5 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v6 [0,1]))))))))))))
    (rp e [2,2,1])
    ([] ++ (rp v1 [0,1] ++ ([0,1,0,1,0,1,0,1,0,1,0,1,0,1] ++ (rp v2 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v3 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v5 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v6 [0,1])))))))))))) :=
  rs ((lt [2,2,1] [] [2,2,1] [] (by decide)).tape
    ((rt [2,2,1] [0,1] [0,1] (by decide) v1).tape
    ((lt [2,2,1] [0,1,0,1,0,1,0,1,0,1,0,1,0,1] [2,2,1] [0,1,0,1,0,1,0,1,0,1,0,1,0,1] (by decide)).tape
    ((rt [2,2,1] [0,1] [0,1] (by decide) v2).tape
    ((lt [2,2,1] [0,1,0,1,0,1,0] [2,1,0] [0,1,0,1,0,1,0] (by decide)).tape
    ((rt [2,1,0] [1,0] [1,0] (by decide) v3).tape
    ((lt [2,1,0] [1,0,1,0,1,0,1] [2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [2,2,1] [0,1] [0,1] (by decide) v4).tape
    ((lt [2,2,1] [0,1,0,1,0,1,0] [2,1,0] [0,1,0,1,0,1,0] (by decide)).tape
    ((rt [2,1,0] [1,0] [1,0] (by decide) v5).tape
    ((lt [2,1,0] [1,0,1,0,1,0,1] [2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    (rt [2,2,1] [0,1] [0,1] (by decide) v6)))))))))))) e

/-- Header on a front symbol with a small first gap (bit 1). -/
theorem read_near_aux (a b c d e v1 v2 v3 v4 v5 v6 : ℕ) :
    Gate R3 (hdr (v1+5+a) (b+1) (c+2) (d+2) ++ nul (e+1))
      (sym (v1+3) (v2+3) (v3+3) (v4+3) (v5+3) (v6+3))
      (nul (v1+a+b+c+11) ++ (car 1 (d+1) ++ nul (e+1)))
      (gap (v1 + v2 + v3 + v4 + v5 + v6 + 21)) := by
  have h := ((near1 v1 v2 v3 v4 v5 v6).stream
    ((near2 v1 v2 v3 v4 v5 v6).stream
    ((near3 v1 v2 v3 v4 v5 v6).stream
    ((near4 v1 v2 v3 v4 v5 v6 a).stream
    ((near5 v1 v2 v3 v4 v5 v6).stream
    ((near6 v1 v2 v3 v4 v5 v6 b).stream
    ((near7 v1 v2 v3 v4 v5 v6).stream
    ((near8 v1 v2 v3 v4 v5 v6 c).stream
    ((near9 v1 v2 v3 v4 v5 v6).stream
    ((near10 v1 v2 v3 v4 v5 v6 d).stream
    ((near11 v1 v2 v3 v4 v5 v6).stream
    (near12 v1 v2 v3 v4 v5 v6 e))))))))))))
  have e1 : hdr (v1+5+a) (b+1) (c+2) (d+2) ++ nul (e+1) =
      [1,2,1,0] ++ (rp v1 [2,1,0] ++ ([2,1,0,2,1,0,2,1,0,2,1,0] ++ (rp a [2,1,0] ++ ([0,2,1] ++ (rp b [0,2,1] ++ ([0,2,2,1,2,1,0,0,2,2,1,2,2,1] ++ (rp c [2,2,1] ++ ([1,1,1,2,1,0,2,1,0] ++ (rp d [2,1,0] ++ ([2,2,1,2,2,1] ++ (rp e [2,2,1]))))))))))) := by
    rw [show v1+5+a = 1+(v1+(4+a)) by omega, show b+1 = 1+b by omega, show c+2 = 2+c by omega,
      show d+2 = 2+d by omega, show e+1 = 1+e by omega]
    simp only [hdr, nul, rp_add, List.append_assoc]
    rfl
  have e2 : sym (v1+3) (v2+3) (v3+3) (v4+3) (v5+3) (v6+3) =
      [2,1,2,1,2,1,2] ++ (rp v1 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v2 [2,2] ++ ([1,0,1,0,1,0,1] ++ (rp v3 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v4 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v5 [2,2] ++ ([1,0,1,0,1,0,1] ++ (rp v6 [0,1]))))))))))) := by
    rfl
  have e3 : [2,2,1,2] ++ (rp v1 [2,1,2] ++ ([2,1,2,2,1,2,2,1,2,2,1,2] ++ (rp a [2,1,2] ++ ([2,1,2] ++ (rp b [2,1,2] ++ ([2,1,2,2,1,2,2,1,2,2,1,2,2,1] ++ (rp c [2,2,1] ++ ([1,1,2,2,1,1,1,2,2] ++ (rp d [1,2,2] ++ ([1,1,1,2,2,1] ++ (rp e [2,2,1]))))))))))) =
      [2,2,1] ++ (rp v1 [2,2,1] ++ ([2,2,1,2,2,1,2,2,1,2,2,1] ++ (rp a [2,2,1] ++ ([2,2,1] ++ (rp b [2,2,1] ++ ([2,2,1,2,2,1,2,2,1,2,2,1,2,2,1] ++ (rp c [2,2,1] ++ ([1,1,2,2,1,1,1] ++ (rp d [2,2,1] ++ ([2,2,1,1,1,2,2,1] ++ (rp e [2,2,1]))))))))))) :=
    (eqa (L := [2,2,1,2]) (L' := [2,2,1]) (x := [2]) (u := [2,1,2]) (u' := [2,2,1]) v1 rfl rfl
    (eqa (L := [2,2,1,2,2,1,2,2,1,2,2,1,2]) (L' := [2,2,1,2,2,1,2,2,1,2,2,1]) (x := [2]) (u := [2,1,2]) (u' := [2,2,1]) a rfl rfl
    (eqa (L := [2,2,1,2]) (L' := [2,2,1]) (x := [2]) (u := [2,1,2]) (u' := [2,2,1]) b rfl rfl
    (eqa (L := [2,2,1,2,2,1,2,2,1,2,2,1,2,2,1]) (L' := [2,2,1,2,2,1,2,2,1,2,2,1,2,2,1]) (x := []) (u := [2,2,1]) (u' := [2,2,1]) c rfl rfl
    (eqa (L := [1,1,2,2,1,1,1,2,2]) (L' := [1,1,2,2,1,1,1]) (x := [2,2]) (u := [1,2,2]) (u' := [2,2,1]) d rfl rfl
    rfl)))))
  have e4 : [] ++ (rp v1 [0,1] ++ ([0,1,0,1,0,1,0,1,0,1,0,1,0,1] ++ (rp v2 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v3 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v5 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v6 [0,1]))))))))))) =
      [] ++ (rp v1 [0,1] ++ ([0,1,0,1,0,1,0,1,0,1,0,1,0,1] ++ (rp v2 [0,1] ++ ([0,1,0,1,0,1] ++ (rp v3 [0,1] ++ ([0,1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([0,1,0,1,0,1] ++ (rp v5 [0,1] ++ ([0,1,0,1,0,1,0,1] ++ (rp v6 [0,1]))))))))))) :=
    (eqa (L := []) (L' := []) (x := []) (u := [0,1]) (u' := [0,1]) v1 rfl rfl
    (eqa (L := [0,1,0,1,0,1,0,1,0,1,0,1,0,1]) (L' := [0,1,0,1,0,1,0,1,0,1,0,1,0,1]) (x := []) (u := [0,1]) (u' := [0,1]) v2 rfl rfl
    (eqa (L := [0,1,0,1,0,1,0]) (L' := [0,1,0,1,0,1]) (x := [0]) (u := [1,0]) (u' := [0,1]) v3 rfl rfl
    (eqa (L := [0,1,0,1,0,1,0,1]) (L' := [0,1,0,1,0,1,0,1]) (x := []) (u := [0,1]) (u' := [0,1]) v4 rfl rfl
    (eqa (L := [0,1,0,1,0,1,0]) (L' := [0,1,0,1,0,1]) (x := [0]) (u := [1,0]) (u' := [0,1]) v5 rfl rfl
    rfl)))))
  have e5 : nul (v1+a+b+c+11) ++ (car 1 (d+1) ++ nul (e+1)) = [2,2,1] ++ (rp v1 [2,2,1] ++ ([2,2,1,2,2,1,2,2,1,2,2,1] ++ (rp a [2,2,1] ++ ([2,2,1] ++ (rp b [2,2,1] ++ ([2,2,1,2,2,1,2,2,1,2,2,1,2,2,1] ++ (rp c [2,2,1] ++ ([1,1,2,2,1,1,1] ++ (rp d [2,2,1] ++ ([2,2,1,1,1,2,2,1] ++ (rp e [2,2,1]))))))))))) := by
    rw [show v1+a+b+c+11 = 1+(v1+(4+(a+(1+(b+(5+c)))))) by omega, show e+1 = 1+e by omega]
    simp only [car, nul, rp_add, List.append_assoc]
    rfl
  have e6 : gap (v1 + v2 + v3 + v4 + v5 + v6 + 21) = [] ++ (rp v1 [0,1] ++ ([0,1,0,1,0,1,0,1,0,1,0,1,0,1] ++ (rp v2 [0,1] ++ ([0,1,0,1,0,1] ++ (rp v3 [0,1] ++ ([0,1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([0,1,0,1,0,1] ++ (rp v5 [0,1] ++ ([0,1,0,1,0,1,0,1] ++ (rp v6 [0,1]))))))))))) := by
    rw [show v1 + v2 + v3 + v4 + v5 + v6 + 21 = v1 + (7 + (v2 + (3 + (v3 + (4 + (v4 + (3 + (v5 + (4 + v6))))))))) by omega]
    simp only [gap, rp_add]
    rfl
  rw [e1, e2, e5, ← e3, e6, ← e4]
  exact h

lemma far1 (a v1 v2 v3 v4 v5 v6 : ℕ) : Gate R3 [1,2,1,0]
    ([2,1,2,1,2,1,2] ++ (rp a [1,2] ++ ([1,2] ++ (rp v1 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v2 [2,2] ++ ([1,0,1,0,1,0,1] ++ (rp v3 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v4 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v5 [2,2] ++ ([1,0,1,0,1,0,1] ++ (rp v6 [0,1]))))))))))))))
    [2,2,1,2]
    ([0,1,2,2,1,0,1] ++ (rp a [0,1] ++ ([0,1] ++ (rp v1 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v2 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v3 [2,2] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v5 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v6 [2,2])))))))))))))) :=
  ((lt [1,2,1,0] [2,1,2,1,2,1,2] [1,2,2,1] [0,1,2,2,1,0,1] (by decide)).tape
    ((rt [1,2,2,1] [1,2] [0,1] (by decide) a).tape
    ((lt [1,2,2,1] [1,2] [1,2,2,1] [0,1] (by decide)).tape
    ((rt [1,2,2,1] [1,2] [0,1] (by decide) v1).tape
    ((lt [1,2,2,1] [2,2,2,2,2,2,2] [2,1,2,2] [2,1,2,1,2,1,2] (by decide)).tape
    ((rt [2,1,2,2] [2,2] [1,2] (by decide) v2).tape
    ((lt [2,1,2,2] [1,0,1,0,1,0,1] [2,2,1,2] [2,2,2,2,2,2,2] (by decide)).tape
    ((rt [2,2,1,2] [0,1] [2,2] (by decide) v3).tape
    ((lt [2,2,1,2] [2,1,2,1,2,1,2] [1,2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [1,2,2,1] [1,2] [0,1] (by decide) v4).tape
    ((lt [1,2,2,1] [2,2,2,2,2,2,2] [2,1,2,2] [2,1,2,1,2,1,2] (by decide)).tape
    ((rt [2,1,2,2] [2,2] [1,2] (by decide) v5).tape
    ((lt [2,1,2,2] [1,0,1,0,1,0,1] [2,2,1,2] [2,2,2,2,2,2,2] (by decide)).tape
    (rt [2,2,1,2] [0,1] [2,2] (by decide) v6))))))))))))))

lemma far2 (a v1 v2 v3 v4 v5 v6 : ℕ) : Gate R3 (rp a [2,1,0])
    ([0,1,2,2,1,0,1] ++ (rp a [0,1] ++ ([0,1] ++ (rp v1 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v2 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v3 [2,2] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v5 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v6 [2,2]))))))))))))))
    (rp a [2,1,2])
    ([] ++ (rp a [1,0] ++ ([0,1,2,2,1,0,1,0,1] ++ (rp v1 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v2 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v3 [2,2] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v5 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v6 [2,2])))))))))))))) := by
  have h := front (M := [2,1,0]) (m := [2,1,0]) (m1 := [2,2,1]) (m' := [2,1,2]) (P := []) (X := [1,0]) (D := [0,1,2,2,1,0,1]) (Y := [0,1])
    (by decide) (by decide) (by decide) (by decide)
    (((lt [2,2,1] [0,1] [2,2,1] [0,1] (by decide)).tape
    ((rt [2,2,1] [0,1] [0,1] (by decide) v1).tape
    ((lt [2,2,1] [2,1,2,1,2,1,2] [1,2,2] [2,1,2,1,2,1,2] (by decide)).tape
    ((rt [1,2,2] [1,2] [1,2] (by decide) v2).tape
    ((lt [1,2,2] [2,2,2,2,2,2,2] [2,1,2] [2,2,2,2,2,2,2] (by decide)).tape
    ((rt [2,1,2] [2,2] [2,2] (by decide) v3).tape
    ((lt [2,1,2] [1,0,1,0,1,0,1] [2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [2,2,1] [0,1] [0,1] (by decide) v4).tape
    ((lt [2,2,1] [2,1,2,1,2,1,2] [1,2,2] [2,1,2,1,2,1,2] (by decide)).tape
    ((rt [1,2,2] [1,2] [1,2] (by decide) v5).tape
    ((lt [1,2,2] [2,2,2,2,2,2,2] [2,1,2] [2,2,2,2,2,2,2] (by decide)).tape
    (rt [2,1,2] [2,2] [2,2] (by decide) v6))))))))))))) a 0
  rw [Nat.zero_add] at h
  exact h

lemma far3 (a v1 v2 v3 v4 v5 v6 : ℕ) : Gate R3 [0,2,1,0,2,1]
    ([] ++ (rp a [1,0] ++ ([0,1,2,2,1,0,1,0,1] ++ (rp v1 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v2 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v3 [2,2] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v5 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v6 [2,2]))))))))))))))
    [2,1,2,2,1,2]
    ([] ++ (rp a [2,1] ++ ([2,1,2,1,2,1,2,1,2] ++ (rp v1 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v2 [2,2] ++ ([1,2,2,2,2,2,2] ++ (rp v3 [2,2] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v5 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v6 [2,2])))))))))))))) :=
  ((lt [0,2,1,0,2,1] [] [0,2,1,0,2,1] [] (by decide)).tape
    ((rt [0,2,1,0,2,1] [1,0] [2,1] (by decide) a).tape
    ((lt [0,2,1,0,2,1] [0,1,2,2,1,0,1,0,1] [1,1,1,1,2,2] [2,1,2,1,2,1,2,1,2] (by decide)).tape
    ((rt [1,1,1,1,2,2] [0,1] [1,2] (by decide) v1).tape
    ((lt [1,1,1,1,2,2] [2,1,2,1,2,1,2] [1,1,2,2,1,2] [2,2,2,2,2,2,2] (by decide)).tape
    ((rt [1,1,2,2,1,2] [1,2] [2,2] (by decide) v2).tape
    ((lt [1,1,2,2,1,2] [2,2,2,2,2,2,2] [2,1,2,2,1,2] [1,2,2,2,2,2,2] (by decide)).tape
    ((rt [2,1,2,2,1,2] [2,2] [2,2] (by decide) v3).tape
    ((lt [2,1,2,2,1,2] [1,0,1,0,1,0,1] [2,2,1,2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [2,2,1,2,2,1] [0,1] [0,1] (by decide) v4).tape
    ((lt [2,2,1,2,2,1] [2,1,2,1,2,1,2] [1,2,2,1,2,2] [2,1,2,1,2,1,2] (by decide)).tape
    ((rt [1,2,2,1,2,2] [1,2] [1,2] (by decide) v5).tape
    ((lt [1,2,2,1,2,2] [2,2,2,2,2,2,2] [2,1,2,2,1,2] [2,2,2,2,2,2,2] (by decide)).tape
    (rt [2,1,2,2,1,2] [2,2] [2,2] (by decide) v6))))))))))))))

lemma far4 (a v1 v2 v3 v4 v5 v6 b : ℕ) : Gate R3 (rp b [0,2,1])
    ([] ++ (rp a [2,1] ++ ([2,1,2,1,2,1,2,1,2] ++ (rp v1 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v2 [2,2] ++ ([1,2,2,2,2,2,2] ++ (rp v3 [2,2] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v5 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v6 [2,2]))))))))))))))
    (rp b [2,1,2])
    ([] ++ (rp a [2,1] ++ ([2,1,2,1,2,1,2,1,2] ++ (rp v1 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v2 [2,2] ++ ([1,2,2,2,2,2,2] ++ (rp v3 [2,2] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v5 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v6 [2,2])))))))))))))) :=
  rs ((lt [0,2,1] [] [0,2,1] [] (by decide)).tape
    ((rt [0,2,1] [2,1] [2,1] (by decide) a).tape
    ((lt [0,2,1] [2,1,2,1,2,1,2,1,2] [1,2,2] [2,1,2,1,2,1,2,1,2] (by decide)).tape
    ((rt [1,2,2] [1,2] [1,2] (by decide) v1).tape
    ((lt [1,2,2] [2,2,2,2,2,2,2] [2,1,2] [2,2,2,2,2,2,2] (by decide)).tape
    ((rt [2,1,2] [2,2] [2,2] (by decide) v2).tape
    ((lt [2,1,2] [1,2,2,2,2,2,2] [2,1,2] [1,2,2,2,2,2,2] (by decide)).tape
    ((rt [2,1,2] [2,2] [2,2] (by decide) v3).tape
    ((lt [2,1,2] [1,0,1,0,1,0,1] [2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [2,2,1] [0,1] [0,1] (by decide) v4).tape
    ((lt [2,2,1] [2,1,2,1,2,1,2] [1,2,2] [2,1,2,1,2,1,2] (by decide)).tape
    ((rt [1,2,2] [1,2] [1,2] (by decide) v5).tape
    ((lt [1,2,2] [2,2,2,2,2,2,2] [2,1,2] [2,2,2,2,2,2,2] (by decide)).tape
    (rt [2,1,2] [2,2] [2,2] (by decide) v6)))))))))))))) b

lemma far5 (a v1 v2 v3 v4 v5 v6 : ℕ) : Gate R3 [0,2,2,1,2,1,0,0,2,2,1,2,2,1]
    ([] ++ (rp a [2,1] ++ ([2,1,2,1,2,1,2,1,2] ++ (rp v1 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v2 [2,2] ++ ([1,2,2,2,2,2,2] ++ (rp v3 [2,2] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v5 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v6 [2,2]))))))))))))))
    [2,1,2,2,1,2,2,1,2,2,1,1,1,2]
    ([] ++ (rp a [0,1] ++ ([0,1,0,1,0,1,0,1,0] ++ (rp v1 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v2 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v3 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([0,1,2,1,2,1,2] ++ (rp v5 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v6 [2,2])))))))))))))) :=
  ((lt [0,2,2,1,2,1,0,0,2,2,1,2,2,1] [] [0,2,2,1,2,1,0,0,2,2,1,2,2,1] [] (by decide)).tape
    ((rt [0,2,2,1,2,1,0,0,2,2,1,2,2,1] [2,1] [0,1] (by decide) a).tape
    ((lt [0,2,2,1,2,1,0,0,2,2,1,2,2,1] [2,1,2,1,2,1,2,1,2] [1,2,1,0,2,2,1,1,2,1,0,2,1,0] [0,1,0,1,0,1,0,1,0] (by decide)).tape
    ((rt [1,2,1,0,2,2,1,1,2,1,0,2,1,0] [1,2] [1,0] (by decide) v1).tape
    ((lt [1,2,1,0,2,2,1,1,2,1,0,2,1,0] [2,2,2,2,2,2,2] [2,1,1,1,2,1,0,0,2,2,1,2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [2,1,1,1,2,1,0,0,2,2,1,2,2,1] [2,2] [0,1] (by decide) v2).tape
    ((lt [2,1,1,1,2,1,0,0,2,2,1,2,2,1] [1,2,2,2,2,2,2] [2,1,1,2,1,0,0,0,2,1,0,2,1,0] [0,1,0,1,0,1,0] (by decide)).tape
    ((rt [2,1,1,2,1,0,0,0,2,1,0,2,1,0] [2,2] [1,0] (by decide) v3).tape
    ((lt [2,1,1,2,1,0,0,0,2,1,0,2,1,0] [1,0,1,0,1,0,1] [2,2,1,2,2,1,1,2,1,0,0,2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [2,2,1,2,2,1,1,2,1,0,0,2,2,1] [0,1] [0,1] (by decide) v4).tape
    ((lt [2,2,1,2,2,1,1,2,1,0,0,2,2,1] [2,1,2,1,2,1,2] [1,2,2,1,2,2,1,2,2,1,1,1,2,2] [0,1,2,1,2,1,2] (by decide)).tape
    ((rt [1,2,2,1,2,2,1,2,2,1,1,1,2,2] [1,2] [1,2] (by decide) v5).tape
    ((lt [1,2,2,1,2,2,1,2,2,1,1,1,2,2] [2,2,2,2,2,2,2] [2,1,2,2,1,2,2,1,2,2,1,1,1,2] [2,2,2,2,2,2,2] (by decide)).tape
    (rt [2,1,2,2,1,2,2,1,2,2,1,1,1,2] [2,2] [2,2] (by decide) v6))))))))))))))

lemma far6 (a v1 v2 v3 v4 v5 v6 c : ℕ) : Gate R3 (rp c [2,2,1])
    ([] ++ (rp a [0,1] ++ ([0,1,0,1,0,1,0,1,0] ++ (rp v1 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v2 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v3 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([0,1,2,1,2,1,2] ++ (rp v5 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v6 [2,2]))))))))))))))
    (rp c [2,1,2])
    ([] ++ (rp a [0,1] ++ ([0,1,0,1,0,1,0,1,0] ++ (rp v1 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v2 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v3 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([0,1,2,1,2,1,2] ++ (rp v5 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v6 [2,2])))))))))))))) :=
  rs ((lt [2,2,1] [] [2,2,1] [] (by decide)).tape
    ((rt [2,2,1] [0,1] [0,1] (by decide) a).tape
    ((lt [2,2,1] [0,1,0,1,0,1,0,1,0] [2,1,0] [0,1,0,1,0,1,0,1,0] (by decide)).tape
    ((rt [2,1,0] [1,0] [1,0] (by decide) v1).tape
    ((lt [2,1,0] [1,0,1,0,1,0,1] [2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [2,2,1] [0,1] [0,1] (by decide) v2).tape
    ((lt [2,2,1] [0,1,0,1,0,1,0] [2,1,0] [0,1,0,1,0,1,0] (by decide)).tape
    ((rt [2,1,0] [1,0] [1,0] (by decide) v3).tape
    ((lt [2,1,0] [1,0,1,0,1,0,1] [2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [2,2,1] [0,1] [0,1] (by decide) v4).tape
    ((lt [2,2,1] [0,1,2,1,2,1,2] [1,2,2] [0,1,2,1,2,1,2] (by decide)).tape
    ((rt [1,2,2] [1,2] [1,2] (by decide) v5).tape
    ((lt [1,2,2] [2,2,2,2,2,2,2] [2,1,2] [2,2,2,2,2,2,2] (by decide)).tape
    (rt [2,1,2] [2,2] [2,2] (by decide) v6)))))))))))))) c

lemma far7 (a v1 v2 v3 v4 v5 v6 : ℕ) : Gate R3 [1,1,1,2,1,0,2,1,0]
    ([] ++ (rp a [0,1] ++ ([0,1,0,1,0,1,0,1,0] ++ (rp v1 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v2 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v3 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([0,1,2,1,2,1,2] ++ (rp v5 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v6 [2,2]))))))))))))))
    [2,1,2,2,1,1,1,2,2]
    ([] ++ (rp a [1,0] ++ ([1,0,1,0,1,0,1,0,1] ++ (rp v1 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v2 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v3 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v4 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v5 [0,1] ++ ([0,1,2,1,2,1,2] ++ (rp v6 [1,2])))))))))))))) :=
  ((lt [1,1,1,2,1,0,2,1,0] [] [1,1,1,2,1,0,2,1,0] [] (by decide)).tape
    ((rt [1,1,1,2,1,0,2,1,0] [0,1] [1,0] (by decide) a).tape
    ((lt [1,1,1,2,1,0,2,1,0] [0,1,0,1,0,1,0,1,0] [0,0,0,2,2,1,2,2,1] [1,0,1,0,1,0,1,0,1] (by decide)).tape
    ((rt [0,0,0,2,2,1,2,2,1] [1,0] [0,1] (by decide) v1).tape
    ((lt [0,0,0,2,2,1,2,2,1] [1,0,1,0,1,0,1] [1,1,1,2,1,0,2,1,0] [0,1,0,1,0,1,0] (by decide)).tape
    ((rt [1,1,1,2,1,0,2,1,0] [0,1] [1,0] (by decide) v2).tape
    ((lt [1,1,1,2,1,0,2,1,0] [0,1,0,1,0,1,0] [0,0,0,2,2,1,2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [0,0,0,2,2,1,2,2,1] [1,0] [0,1] (by decide) v3).tape
    ((lt [0,0,0,2,2,1,2,2,1] [1,0,1,0,1,0,1] [1,1,1,2,1,0,2,1,0] [0,1,0,1,0,1,0] (by decide)).tape
    ((rt [1,1,1,2,1,0,2,1,0] [0,1] [1,0] (by decide) v4).tape
    ((lt [1,1,1,2,1,0,2,1,0] [0,1,2,1,2,1,2] [1,1,2,1,0,0,2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [1,1,2,1,0,0,2,2,1] [1,2] [0,1] (by decide) v5).tape
    ((lt [1,1,2,1,0,0,2,2,1] [2,2,2,2,2,2,2] [2,1,2,2,1,1,1,2,2] [0,1,2,1,2,1,2] (by decide)).tape
    (rt [2,1,2,2,1,1,1,2,2] [2,2] [1,2] (by decide) v6))))))))))))))

lemma far8 (a v1 v2 v3 v4 v5 v6 d : ℕ) : Gate R3 (rp d [2,1,0])
    ([] ++ (rp a [1,0] ++ ([1,0,1,0,1,0,1,0,1] ++ (rp v1 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v2 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v3 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v4 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v5 [0,1] ++ ([0,1,2,1,2,1,2] ++ (rp v6 [1,2]))))))))))))))
    (rp d [1,2,2])
    ([] ++ (rp a [1,0] ++ ([1,0,1,0,1,0,1,0,1] ++ (rp v1 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v2 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v3 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v4 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v5 [0,1] ++ ([0,1,2,1,2,1,2] ++ (rp v6 [1,2])))))))))))))) :=
  rs ((lt [2,1,0] [] [2,1,0] [] (by decide)).tape
    ((rt [2,1,0] [1,0] [1,0] (by decide) a).tape
    ((lt [2,1,0] [1,0,1,0,1,0,1,0,1] [2,2,1] [1,0,1,0,1,0,1,0,1] (by decide)).tape
    ((rt [2,2,1] [0,1] [0,1] (by decide) v1).tape
    ((lt [2,2,1] [0,1,0,1,0,1,0] [2,1,0] [0,1,0,1,0,1,0] (by decide)).tape
    ((rt [2,1,0] [1,0] [1,0] (by decide) v2).tape
    ((lt [2,1,0] [1,0,1,0,1,0,1] [2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [2,2,1] [0,1] [0,1] (by decide) v3).tape
    ((lt [2,2,1] [0,1,0,1,0,1,0] [2,1,0] [0,1,0,1,0,1,0] (by decide)).tape
    ((rt [2,1,0] [1,0] [1,0] (by decide) v4).tape
    ((lt [2,1,0] [1,0,1,0,1,0,1] [2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [2,2,1] [0,1] [0,1] (by decide) v5).tape
    ((lt [2,2,1] [0,1,2,1,2,1,2] [1,2,2] [0,1,2,1,2,1,2] (by decide)).tape
    (rt [1,2,2] [1,2] [1,2] (by decide) v6)))))))))))))) d

lemma far9 (a v1 v2 v3 v4 v5 v6 : ℕ) : Gate R3 [2,2,1,2,2,1]
    ([] ++ (rp a [1,0] ++ ([1,0,1,0,1,0,1,0,1] ++ (rp v1 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v2 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v3 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v4 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v5 [0,1] ++ ([0,1,2,1,2,1,2] ++ (rp v6 [1,2]))))))))))))))
    [1,1,1,2,2,1]
    ([] ++ (rp a [0,1] ++ ([0,1,0,1,0,1,0,1,0] ++ (rp v1 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v2 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v3 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v5 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v6 [0,1])))))))))))))) :=
  ((lt [2,2,1,2,2,1] [] [2,2,1,2,2,1] [] (by decide)).tape
    ((rt [2,2,1,2,2,1] [1,0] [0,1] (by decide) a).tape
    ((lt [2,2,1,2,2,1] [1,0,1,0,1,0,1,0,1] [2,1,0,2,1,0] [0,1,0,1,0,1,0,1,0] (by decide)).tape
    ((rt [2,1,0,2,1,0] [0,1] [1,0] (by decide) v1).tape
    ((lt [2,1,0,2,1,0] [0,1,0,1,0,1,0] [2,2,1,2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [2,2,1,2,2,1] [1,0] [0,1] (by decide) v2).tape
    ((lt [2,2,1,2,2,1] [1,0,1,0,1,0,1] [2,1,0,2,1,0] [0,1,0,1,0,1,0] (by decide)).tape
    ((rt [2,1,0,2,1,0] [0,1] [1,0] (by decide) v3).tape
    ((lt [2,1,0,2,1,0] [0,1,0,1,0,1,0] [2,2,1,2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [2,2,1,2,2,1] [1,0] [0,1] (by decide) v4).tape
    ((lt [2,2,1,2,2,1] [1,0,1,0,1,0,1] [2,1,0,2,1,0] [0,1,0,1,0,1,0] (by decide)).tape
    ((rt [2,1,0,2,1,0] [0,1] [1,0] (by decide) v5).tape
    ((lt [2,1,0,2,1,0] [0,1,2,1,2,1,2] [1,1,1,2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    (rt [1,1,1,2,2,1] [1,2] [0,1] (by decide) v6))))))))))))))

lemma far10 (a v1 v2 v3 v4 v5 v6 e : ℕ) : Gate R3 (rp e [2,2,1])
    ([] ++ (rp a [0,1] ++ ([0,1,0,1,0,1,0,1,0] ++ (rp v1 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v2 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v3 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v5 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v6 [0,1]))))))))))))))
    (rp e [2,2,1])
    ([] ++ (rp a [0,1] ++ ([0,1,0,1,0,1,0,1,0] ++ (rp v1 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v2 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v3 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v5 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v6 [0,1])))))))))))))) :=
  rs ((lt [2,2,1] [] [2,2,1] [] (by decide)).tape
    ((rt [2,2,1] [0,1] [0,1] (by decide) a).tape
    ((lt [2,2,1] [0,1,0,1,0,1,0,1,0] [2,1,0] [0,1,0,1,0,1,0,1,0] (by decide)).tape
    ((rt [2,1,0] [1,0] [1,0] (by decide) v1).tape
    ((lt [2,1,0] [1,0,1,0,1,0,1] [2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [2,2,1] [0,1] [0,1] (by decide) v2).tape
    ((lt [2,2,1] [0,1,0,1,0,1,0] [2,1,0] [0,1,0,1,0,1,0] (by decide)).tape
    ((rt [2,1,0] [1,0] [1,0] (by decide) v3).tape
    ((lt [2,1,0] [1,0,1,0,1,0,1] [2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    ((rt [2,2,1] [0,1] [0,1] (by decide) v4).tape
    ((lt [2,2,1] [0,1,0,1,0,1,0] [2,1,0] [0,1,0,1,0,1,0] (by decide)).tape
    ((rt [2,1,0] [1,0] [1,0] (by decide) v5).tape
    ((lt [2,1,0] [1,0,1,0,1,0,1] [2,2,1] [1,0,1,0,1,0,1] (by decide)).tape
    (rt [2,2,1] [0,1] [0,1] (by decide) v6)))))))))))))) e

/-- Header on a front symbol with a large first gap (bit 0). -/
theorem read_far_aux (a b c d e v1 v2 v3 v4 v5 v6 : ℕ) :
    Gate R3 (hdr (a+1) (b+2) (c+2) (d+2) ++ nul (e+1))
      (sym (3+(a+(1+v1))) (v2+3) (v3+3) (v4+3) (v5+3) (v6+3))
      (nul (a+b+7) ++ (car (c+2) (d+1) ++ nul (e+1)))
      (gap (a + v1 + v2 + v3 + v4 + v5 + v6 + 22)) := by
  have h := ((far1 a v1 v2 v3 v4 v5 v6).stream
    ((far2 a v1 v2 v3 v4 v5 v6).stream
    ((far3 a v1 v2 v3 v4 v5 v6).stream
    ((far4 a v1 v2 v3 v4 v5 v6 b).stream
    ((far5 a v1 v2 v3 v4 v5 v6).stream
    ((far6 a v1 v2 v3 v4 v5 v6 c).stream
    ((far7 a v1 v2 v3 v4 v5 v6).stream
    ((far8 a v1 v2 v3 v4 v5 v6 d).stream
    ((far9 a v1 v2 v3 v4 v5 v6).stream
    (far10 a v1 v2 v3 v4 v5 v6 e))))))))))
  have e1 : hdr (a+1) (b+2) (c+2) (d+2) ++ nul (e+1) =
      [1,2,1,0] ++ (rp a [2,1,0] ++ ([0,2,1,0,2,1] ++ (rp b [0,2,1] ++ ([0,2,2,1,2,1,0,0,2,2,1,2,2,1] ++ (rp c [2,2,1] ++ ([1,1,1,2,1,0,2,1,0] ++ (rp d [2,1,0] ++ ([2,2,1,2,2,1] ++ (rp e [2,2,1]))))))))) := by
    rw [show a+1 = 1+a by omega, show b+2 = 2+b by omega, show c+2 = 2+c by omega,
      show d+2 = 2+d by omega, show e+1 = 1+e by omega]
    simp only [hdr, nul, rp_add, List.append_assoc]
    rfl
  have e2 : sym (3+(a+(1+v1))) (v2+3) (v3+3) (v4+3) (v5+3) (v6+3) =
      [2,1,2,1,2,1,2] ++ (rp a [1,2] ++ ([1,2] ++ (rp v1 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v2 [2,2] ++ ([1,0,1,0,1,0,1] ++ (rp v3 [0,1] ++ ([2,1,2,1,2,1,2] ++ (rp v4 [1,2] ++ ([2,2,2,2,2,2,2] ++ (rp v5 [2,2] ++ ([1,0,1,0,1,0,1] ++ (rp v6 [0,1]))))))))))))) := by
    rw [sym, rp_add, rp_add, rp_add]; simp only [List.append_assoc]; rfl
  have e3 : [2,2,1,2] ++ (rp a [2,1,2] ++ ([2,1,2,2,1,2] ++ (rp b [2,1,2] ++ ([2,1,2,2,1,2,2,1,2,2,1,1,1,2] ++ (rp c [2,1,2] ++ ([2,1,2,2,1,1,1,2,2] ++ (rp d [1,2,2] ++ ([1,1,1,2,2,1] ++ (rp e [2,2,1]))))))))) =
      [2,2,1] ++ (rp a [2,2,1] ++ ([2,2,1,2,2,1] ++ (rp b [2,2,1] ++ ([2,2,1,2,2,1,2,2,1,2,2,1,1,1] ++ (rp c [2,2,1] ++ ([2,2,1,2,2,1,1,1] ++ (rp d [2,2,1] ++ ([2,2,1,1,1,2,2,1] ++ (rp e [2,2,1]))))))))) :=
    (eqa (L := [2,2,1,2]) (L' := [2,2,1]) (x := [2]) (u := [2,1,2]) (u' := [2,2,1]) a rfl rfl
    (eqa (L := [2,2,1,2,2,1,2]) (L' := [2,2,1,2,2,1]) (x := [2]) (u := [2,1,2]) (u' := [2,2,1]) b rfl rfl
    (eqa (L := [2,2,1,2,2,1,2,2,1,2,2,1,1,1,2]) (L' := [2,2,1,2,2,1,2,2,1,2,2,1,1,1]) (x := [2]) (u := [2,1,2]) (u' := [2,2,1]) c rfl rfl
    (eqa (L := [2,2,1,2,2,1,1,1,2,2]) (L' := [2,2,1,2,2,1,1,1]) (x := [2,2]) (u := [1,2,2]) (u' := [2,2,1]) d rfl rfl
    rfl))))
  have e4 : [] ++ (rp a [0,1] ++ ([0,1,0,1,0,1,0,1,0] ++ (rp v1 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v2 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v3 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([0,1,0,1,0,1,0] ++ (rp v5 [1,0] ++ ([1,0,1,0,1,0,1] ++ (rp v6 [0,1]))))))))))))) =
      [] ++ (rp a [0,1] ++ ([0,1,0,1,0,1,0,1] ++ (rp v1 [0,1] ++ ([0,1,0,1,0,1,0,1] ++ (rp v2 [0,1] ++ ([0,1,0,1,0,1] ++ (rp v3 [0,1] ++ ([0,1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([0,1,0,1,0,1] ++ (rp v5 [0,1] ++ ([0,1,0,1,0,1,0,1] ++ (rp v6 [0,1]))))))))))))) :=
    (eqa (L := []) (L' := []) (x := []) (u := [0,1]) (u' := [0,1]) a rfl rfl
    (eqa (L := [0,1,0,1,0,1,0,1,0]) (L' := [0,1,0,1,0,1,0,1]) (x := [0]) (u := [1,0]) (u' := [0,1]) v1 rfl rfl
    (eqa (L := [0,1,0,1,0,1,0,1]) (L' := [0,1,0,1,0,1,0,1]) (x := []) (u := [0,1]) (u' := [0,1]) v2 rfl rfl
    (eqa (L := [0,1,0,1,0,1,0]) (L' := [0,1,0,1,0,1]) (x := [0]) (u := [1,0]) (u' := [0,1]) v3 rfl rfl
    (eqa (L := [0,1,0,1,0,1,0,1]) (L' := [0,1,0,1,0,1,0,1]) (x := []) (u := [0,1]) (u' := [0,1]) v4 rfl rfl
    (eqa (L := [0,1,0,1,0,1,0]) (L' := [0,1,0,1,0,1]) (x := [0]) (u := [1,0]) (u' := [0,1]) v5 rfl rfl
    rfl))))))
  have e5 : nul (a+b+7) ++ (car (c+2) (d+1) ++ nul (e+1)) = [2,2,1] ++ (rp a [2,2,1] ++ ([2,2,1,2,2,1] ++ (rp b [2,2,1] ++ ([2,2,1,2,2,1,2,2,1,2,2,1,1,1] ++ (rp c [2,2,1] ++ ([2,2,1,2,2,1,1,1] ++ (rp d [2,2,1] ++ ([2,2,1,1,1,2,2,1] ++ (rp e [2,2,1]))))))))) := by
    rw [show a+b+7 = 1+(a+(2+(b+4))) by omega, show e+1 = 1+e by omega]
    simp only [car, nul, rp_add, List.append_assoc]
    rfl
  have e6 : gap (a + v1 + v2 + v3 + v4 + v5 + v6 + 22) = [] ++ (rp a [0,1] ++ ([0,1,0,1,0,1,0,1] ++ (rp v1 [0,1] ++ ([0,1,0,1,0,1,0,1] ++ (rp v2 [0,1] ++ ([0,1,0,1,0,1] ++ (rp v3 [0,1] ++ ([0,1,0,1,0,1,0,1] ++ (rp v4 [0,1] ++ ([0,1,0,1,0,1] ++ (rp v5 [0,1] ++ ([0,1,0,1,0,1,0,1] ++ (rp v6 [0,1]))))))))))))) := by
    rw [show a + v1 + v2 + v3 + v4 + v5 + v6 + 22 = a + (4 + (v1 + (4 + (v2 + (3 + (v3 + (4 + (v4 + (3 + (v5 + (4 + v6))))))))))) by omega]
    simp only [gap, rp_add]
    rfl
  rw [e1, e2, e5, ← e3, e6, ← e4]
  exact h

/-! Resting tiles: every pair (background phase, null type), and the three kinds of statics. -/

theorem tile {s u : List Letter} (h : Gate R3 s u s u) (k n : ℕ) :
    Gate R3 (rp k s) (rp n u) (rp k s) (rp n u) := rs (rt s u u h n) k

theorem nul_12 (k n : ℕ) : Gate R3 (rp k [1,2,2]) (rp n [1,2]) (rp k [1,2,2]) (rp n [1,2]) :=
  tile (by decide) k n
theorem nul_22 (k n : ℕ) : Gate R3 (rp k [2,1,2]) (rp n [2,2]) (rp k [2,1,2]) (rp n [2,2]) :=
  tile (by decide) k n
theorem nul_22' (k n : ℕ) : Gate R3 (rp k [1,0,2]) (rp n [2,2]) (rp k [1,0,2]) (rp n [2,2]) :=
  tile (by decide) k n
theorem nul_10 (k n : ℕ) : Gate R3 (rp k [2,1,0]) (rp n [1,0]) (rp k [2,1,0]) (rp n [1,0]) :=
  tile (by decide) k n
theorem nul_21 (k n : ℕ) : Gate R3 (rp k [0,2,1]) (rp n [2,1]) (rp k [0,2,1]) (rp n [2,1]) :=
  tile (by decide) k n
theorem static_a (k : ℕ) : Gate R3 (nul k) [2] (rp k [1,2,2]) [2] :=
  rs (s := [2,2,1]) (s' := [1,2,2]) (by decide) k
theorem static_b (k : ℕ) : Gate R3 (rp k [1,2,2]) [2] (rp k [2,1,2]) [2] := rs (by decide) k
theorem static_c (k : ℕ) : Gate R3 (rp k [2,1,2]) [1] (nul k) [1] :=
  rs (s := [2,1,2]) (s' := [2,2,1]) (by decide) k

/-- READ, bit 1: the header eats the front symbol and sends the carrier `car 1 (d-1)` (85,4). -/
theorem read_near {a b c d g1 g2 g3 g4 g5 g6 : ℕ} (e : ℕ) (ha : g1 + 2 ≤ a) (hb : 1 ≤ b) (hc : 2 ≤ c)
    (hd : 2 ≤ d) (h1 : 3 ≤ g1) (h2 : 3 ≤ g2) (h3 : 3 ≤ g3) (h4 : 3 ≤ g4) (h5 : 3 ≤ g5) (h6 : 3 ≤ g6) :
    Gate R3 (hdr a b c d ++ nul (e+1)) (sym g1 g2 g3 g4 g5 g6)
      (nul (a+b+c+3) ++ (car 1 (d-1) ++ nul (e+1))) (gap (g1+g2+g3+g4+g5+g6+3)) := by
  obtain ⟨v1, rfl⟩ := Nat.exists_eq_add_of_le' h1
  obtain ⟨v2, rfl⟩ := Nat.exists_eq_add_of_le' h2
  obtain ⟨v3, rfl⟩ := Nat.exists_eq_add_of_le' h3
  obtain ⟨v4, rfl⟩ := Nat.exists_eq_add_of_le' h4
  obtain ⟨v5, rfl⟩ := Nat.exists_eq_add_of_le' h5
  obtain ⟨v6, rfl⟩ := Nat.exists_eq_add_of_le' h6
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hc
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ha
  have h := read_near_aux x b c d e v1 v2 v3 v4 v5 v6
  rw [show v1+3+2+x = v1+5+x by omega, show v1+5+x+(b+1)+(c+2)+3 = v1+x+b+c+11 by omega,
    show v1+3+(v2+3)+(v3+3)+(v4+3)+(v5+3)+(v6+3)+3 = v1+v2+v3+v4+v5+v6+21 by omega]
  exact h

/-- READ, bit 0: the header eats the front symbol and sends the carrier `car c (d-1)` (4,4,4). -/
theorem read_far {a b c d g1 g2 g3 g4 g5 g6 : ℕ} (e : ℕ) (ha : a + 3 ≤ g1) (h1 : 1 ≤ a) (hb : 2 ≤ b)
    (hc : 2 ≤ c) (hd : 2 ≤ d) (h2 : 3 ≤ g2) (h3 : 3 ≤ g3) (h4 : 3 ≤ g4) (h5 : 3 ≤ g5) (h6 : 3 ≤ g6) :
    Gate R3 (hdr a b c d ++ nul (e+1)) (sym g1 g2 g3 g4 g5 g6)
      (nul (a+b+4) ++ (car c (d-1) ++ nul (e+1))) (gap (g1+g2+g3+g4+g5+g6+3)) := by
  obtain ⟨v2, rfl⟩ := Nat.exists_eq_add_of_le' h2
  obtain ⟨v3, rfl⟩ := Nat.exists_eq_add_of_le' h3
  obtain ⟨v4, rfl⟩ := Nat.exists_eq_add_of_le' h4
  obtain ⟨v5, rfl⟩ := Nat.exists_eq_add_of_le' h5
  obtain ⟨v6, rfl⟩ := Nat.exists_eq_add_of_le' h6
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' h1
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hc
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ha
  have h := read_far_aux a b c d e x v2 v3 v4 v5 v6
  rw [show a+1+3+x = 3+(a+(1+x)) by omega, show a+1+(b+2)+4 = a+b+7 by omega,
    show 3+(a+(1+x))+(v2+3)+(v3+3)+(v4+3)+(v5+3)+(v6+3)+3 = a+x+v2+v3+v4+v5+v6+22 by omega]
  exact h

/-! Crossing calculus: `Cross m x U` says that the event word `U` passes the tape `x`, leaves it as it
was and is delayed by `m` nulls. -/

def Rest (x : List Letter) : Prop := Gate R3 (nul 1) x (nul 1) x
def Cross (m : ℕ) (x U : List Letter) : Prop := Gate R3 (U ++ nul m) x (nul m ++ U) x

lemma nul_add (a b : ℕ) : nul (a+b) = nul a ++ nul b := rp_add a b [2,2,1]

lemma nul_swap (a b : ℕ) : nul a ++ nul b = nul b ++ nul a := by
  rw [← nul_add, ← nul_add, Nat.add_comm]

lemma Rest.nuls {x : List Letter} (h : Rest x) (k : ℕ) : Gate R3 (nul k) x (nul k) x :=
  rs (s := [2,2,1]) (s' := [2,2,1]) h k

lemma Rest.tape {x y : List Letter} (hx : Rest x) (hy : Rest y) : Rest (x ++ y) := Gate.tape hx hy

theorem Cross.tape {m n : ℕ} {x y U : List Letter} (hx : Cross m x U) (hy : Cross n y U)
    (rx : Rest x) (ry : Rest y) : Cross (m+n) (x ++ y) U := by
  have h1 := Gate.stream hx (rx.nuls n)
  have h2 := (ry.nuls m).stream hy
  rw [← List.append_assoc] at h2
  have h := h1.tape h2
  rw [List.append_assoc, ← List.append_assoc (nul m) (nul n), ← nul_add] at h
  exact h

theorem Cross.mul {m : ℕ} {x U V : List Letter} (hU : Cross m x U) (hV : Cross m x V) :
    Cross m x (U ++ (nul m ++ V)) := by
  have h := Gate.stream hU hV
  simp only [List.append_assoc] at h
  unfold Cross
  simp only [List.append_assoc]
  exact h

theorem Cross.nul_left {m : ℕ} {x U : List Letter} (h : Cross m x U) (rx : Rest x) (k : ℕ) :
    Cross m x (nul k ++ U) := by
  have h1 := (rx.nuls k).stream h
  unfold Cross
  rw [List.append_assoc, ← List.append_assoc (nul m), nul_swap m k, List.append_assoc]
  exact h1

theorem Cross.nul_right {m : ℕ} {x U : List Letter} (h : Cross m x U) (rx : Rest x) (k : ℕ) :
    Cross m x (U ++ nul k) := by
  have h1 := Gate.stream h (rx.nuls k)
  unfold Cross
  rw [List.append_assoc, nul_swap k m, ← List.append_assoc, ← List.append_assoc]
  exact h1

/-- Two events at least `m` nulls apart keep their distance. -/
theorem Cross.mulk {m : ℕ} {x U V : List Letter} (hU : Cross m x U) (hV : Cross m x V) (rx : Rest x)
    (j : ℕ) : Cross m x (U ++ (nul (m+j) ++ V)) := by
  have h := hU.mul (hV.nul_left rx j)
  rw [← List.append_assoc (nul m), ← nul_add] at h
  exact h

lemma rest_gap (n : ℕ) : Rest (gap n) := nul_gap 1 n

lemma rest_sym (g1 g2 g3 g4 g5 g6 : ℕ) : Rest (sym g1 g2 g3 g4 g5 g6) := nul_sym 1 g1 g2 g3 g4 g5 g6

lemma cross_zero {x U : List Letter} (h : Gate R3 U x U x) : Cross 0 x U := by
  have e : U ++ nul 0 = U := List.append_nil U
  unfold Cross
  rw [e]
  exact h

theorem car_gap (a b n : ℕ) : Gate R3 (car a b) (gap n) (car a b) (gap n) :=
  have h1 : Gate R3 [1,1] (gap n) [1,1] (gap n) := (one_gap n).stream (one_gap n)
  h1.stream ((nul_gap a n).stream (h1.stream ((nul_gap b n).stream h1)))

/-- Both carriers cross every symbol with gaps at least 2; delay 2 nulls. -/
theorem cross_sym {a b g1 g2 g3 g4 g5 g6 : ℕ} (ha : a = 1 ∨ 3 ≤ a) (hb : 3 ≤ b) (h1 : 2 ≤ g1)
    (h2 : 2 ≤ g2) (h3 : 2 ≤ g3) (h4 : 2 ≤ g4) (h5 : 2 ≤ g5) (h6 : 2 ≤ g6) :
    Cross 2 (sym g1 g2 g3 g4 g5 g6) (car a b ++ nul 1) := by
  obtain ⟨v1, rfl⟩ := Nat.exists_eq_add_of_le' h1
  obtain ⟨v2, rfl⟩ := Nat.exists_eq_add_of_le' h2
  obtain ⟨v3, rfl⟩ := Nat.exists_eq_add_of_le' h3
  obtain ⟨v4, rfl⟩ := Nat.exists_eq_add_of_le' h4
  obtain ⟨v5, rfl⟩ := Nat.exists_eq_add_of_le' h5
  obtain ⟨v6, rfl⟩ := Nat.exists_eq_add_of_le' h6
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb
  unfold Cross
  rw [List.append_assoc]
  rcases ha with rfl | ha
  · exact carry1 b 0 v1 v2 v3 v4 v5 v6
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
    exact carry0 a b 0 v1 v2 v3 v4 v5 v6

/-- A whole queue: if every block rests and delays `U` by `m`, the queue delays it by `m` per block. -/
theorem cross_blocks (m : ℕ) (U : List Letter) (l : List (List Letter))
    (h : ∀ x ∈ l, Rest x ∧ Cross m x U) : Rest l.flatten ∧ Cross (l.length * m) l.flatten U := by
  induction l with
  | nil =>
    refine ⟨gate_nil_tape R3 _, ?_⟩
    rw [List.length_nil, Nat.zero_mul]
    exact cross_zero (gate_nil_tape R3 U)
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    have hl := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    rw [List.flatten_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact ⟨hx.1.tape hl.1, hx.2.tape hl.2 hx.1 hl.1⟩

/-- First null block of the carrier of bit `t`. -/
def cb (c : ℕ) (t : Bool) : ℕ := if t then 1 else c
/-- Nulls in front of the carrier when bit `t` is read. -/
def ld (a b c : ℕ) (t : Bool) : ℕ := if t then a+b+c+3 else a+b+4

/-- READ for both bits. -/
theorem read_bit {a b c d g1 g2 g3 g4 g5 g6 : ℕ} (t : Bool) (e : ℕ)
    (ht : if t then g1 + 2 ≤ a else a + 3 ≤ g1) (ha : 1 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (h1 : 3 ≤ g1) (h2 : 3 ≤ g2) (h3 : 3 ≤ g3) (h4 : 3 ≤ g4) (h5 : 3 ≤ g5) (h6 : 3 ≤ g6) :
    Gate R3 (hdr a b c d ++ nul (e+1)) (sym g1 g2 g3 g4 g5 g6)
      (nul (ld a b c t) ++ (car (cb c t) (d-1) ++ nul (e+1))) (gap (g1+g2+g3+g4+g5+g6+3)) := by
  cases t with
  | true => exact read_near e ht (by omega) hc hd h1 h2 h3 h4 h5 h6
  | false => exact read_far e ht ha hb hc hd h2 h3 h4 h5 h6

/-- One whole step of the queue: the header crosses the used space `gap n`, reads the front symbol
and its carrier crosses the rest `Y` of the tape (delay `m` nulls). -/
theorem queue_step {a b c d g1 g2 g3 g4 g5 g6 m : ℕ} {Y : List Letter} (t : Bool) (n e : ℕ)
    (rY : Rest Y) (hY : Cross m Y (car (cb c t) (d-1) ++ nul 1))
    (ht : if t then g1 + 2 ≤ a else a + 3 ≤ g1) (ha : 1 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (h1 : 3 ≤ g1) (h2 : 3 ≤ g2) (h3 : 3 ≤ g3) (h4 : 3 ≤ g4) (h5 : 3 ≤ g5) (h6 : 3 ≤ g6) :
    Gate R3 (hdr a b c d ++ nul (m+e+1)) (gap n ++ (sym g1 g2 g3 g4 g5 g6 ++ Y))
      (nul (m + ld a b c t) ++ (car (cb c t) (d-1) ++ nul (e+1)))
      (gap (n + (g1+g2+g3+g4+g5+g6+3)) ++ Y) := by
  have p1 : Gate R3 (hdr a b c d ++ nul (m+e+1)) (gap n) (hdr a b c d ++ nul (m+e+1)) (gap n) := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hc
    exact (hdr_gap a b (c+1) d n).stream (nul_gap (m+e+1) n)
  have p2 := read_bit t (m+e) ht ha hb hc hd h1 h2 h3 h4 h5 h6
  have p3 : Gate R3 _ Y _ Y := (hY.nul_right rY e).nul_left rY (ld a b c t)
  have q1 : nul (ld a b c t) ++ ((car (cb c t) (d-1) ++ nul 1) ++ nul e) ++ nul m =
      nul (ld a b c t) ++ (car (cb c t) (d-1) ++ nul (m+e+1)) := by
    rw [show m+e+1 = 1+(e+m) by omega, nul_add 1, nul_add e]
    simp only [List.append_assoc]
  have q2 : nul m ++ (nul (ld a b c t) ++ ((car (cb c t) (d-1) ++ nul 1) ++ nul e)) =
      nul (m + ld a b c t) ++ (car (cb c t) (d-1) ++ nul (e+1)) := by
    rw [nul_add m, Nat.add_comm e 1, nul_add 1]
    simp only [List.append_assoc]
  rw [q1, q2] at p3
  have h := p1.tape (p2.tape p3)
  have q3 : gap n ++ (gap (g1+g2+g3+g4+g5+g6+3) ++ Y) =
      gap (n + (g1+g2+g3+g4+g5+g6+3)) ++ Y := by
    rw [← List.append_assoc]; exact congrArg (· ++ Y) (rp_add n _ [0,1]).symm
  rw [q3] at h
  exact h

/-- The carrier of any bit crosses any symbol. -/
theorem cross_bit {c d g1 g2 g3 g4 g5 g6 : ℕ} (t : Bool) (hc : 3 ≤ c) (hd : 4 ≤ d) (h1 : 2 ≤ g1)
    (h2 : 2 ≤ g2) (h3 : 2 ≤ g3) (h4 : 2 ≤ g4) (h5 : 2 ≤ g5) (h6 : 2 ≤ g6) :
    Cross 2 (sym g1 g2 g3 g4 g5 g6) (car (cb c t) (d-1) ++ nul 1) :=
  cross_sym (by cases t with
    | true => exact Or.inl rfl
    | false => exact Or.inr hc) (by omega) h1 h2 h3 h4 h5 h6

theorem cross_car_gap (a b n : ℕ) : Cross 0 (gap n) (car a b ++ nul 1) :=
  cross_zero ((car_gap a b n).stream (nul_gap 1 n))

/-! The gates in the shape of `Asm.QueueGates` (helper-9), for the header `hdr a b c d`. -/

/-- A queue symbol of bit `t` for a header with first block `a`. -/
def Sy (a : ℕ) (t : Bool) (x : List Letter) : Prop :=
  ∃ g1 g2 g3 g4 g5 g6, x = sym g1 g2 g3 g4 g5 g6 ∧ (if t then g1 + 2 ≤ a else a + 3 ≤ g1) ∧
    3 ≤ g1 ∧ 3 ≤ g2 ∧ 3 ≤ g3 ∧ 3 ≤ g4 ∧ 3 ≤ g5 ∧ 3 ≤ g6

/-- Blank tape. -/
def Bl (y : List Letter) : Prop := ∃ n, y = gap n

lemma Sy.near {a g1 g2 g3 g4 g5 g6 : ℕ} (h : g1 + 2 ≤ a) (h1 : 3 ≤ g1) (h2 : 3 ≤ g2) (h3 : 3 ≤ g3)
    (h4 : 3 ≤ g4) (h5 : 3 ≤ g5) (h6 : 3 ≤ g6) : Sy a true (sym g1 g2 g3 g4 g5 g6) :=
  ⟨g1, g2, g3, g4, g5, g6, rfl, h, h1, h2, h3, h4, h5, h6⟩

lemma Sy.far {a g1 g2 g3 g4 g5 g6 : ℕ} (h : a + 3 ≤ g1) (h2 : 3 ≤ g2) (h3 : 3 ≤ g3)
    (h4 : 3 ≤ g4) (h5 : 3 ≤ g5) (h6 : 3 ≤ g6) : Sy a false (sym g1 g2 g3 g4 g5 g6) :=
  ⟨g1, g2, g3, g4, g5, g6, rfl, h, by omega, h2, h3, h4, h5, h6⟩

lemma Bl.tape {x y : List Letter} (hx : Bl x) (hy : Bl y) : Bl (x ++ y) := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hy
  exact ⟨m + n, (rp_add m n [0,1]).symm⟩

theorem Sy.null {a : ℕ} {t : Bool} {x : List Letter} (h : Sy a t x) :
    Gate R3 [2,2,1] x [2,2,1] x := by
  obtain ⟨g1, g2, g3, g4, g5, g6, rfl, _⟩ := h
  exact rest_sym g1 g2 g3 g4 g5 g6

theorem Bl.null {y : List Letter} (h : Bl y) : Gate R3 [2,2,1] y [2,2,1] y := by
  obtain ⟨n, rfl⟩ := h
  exact rest_gap n

theorem Bl.car {y : List Letter} (h : Bl y) (a b : ℕ) : Gate R3 (car a b) y (car a b) y := by
  obtain ⟨n, rfl⟩ := h
  exact car_gap a b n

theorem Bl.hdr {y : List Letter} (h : Bl y) {a b c d : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) :
    Gate R3 (hdr a b c d) y (hdr a b c d) y := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hc
  exact hdr_gap a b c d n

theorem Sy.carry {a c d k0 : ℕ} {t : Bool} {x : List Letter} (h : Sy a t x) (s : Bool) (hc : 3 ≤ c)
    (hd : 4 ≤ d) (hk : 3 ≤ k0) :
    Gate R3 (Oca.car (cb c s) (d-1) ++ nul k0) x
      (nul 2 ++ (Oca.car (cb c s) (d-1) ++ nul (k0-2))) x := by
  obtain ⟨g1, g2, g3, g4, g5, g6, rfl, _, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have p : Gate R3 _ _ _ _ := (cross_bit (c := c) (d := d) s hc hd (by omega : 2 ≤ g1)
    (by omega : 2 ≤ g2) (by omega : 2 ≤ g3) (by omega : 2 ≤ g4) (by omega : 2 ≤ g5)
    (by omega : 2 ≤ g6)).nul_right (rest_sym g1 g2 g3 g4 g5 g6) j
  rw [show 3 + j - 2 = 1 + j by omega, show 3 + j = 1 + (j + 2) by omega, nul_add 1 j,
    nul_add 1 (j+2), nul_add j 2]
  simp only [List.append_assoc] at p
  exact p

theorem Sy.read {a b c d k0 : ℕ} {t : Bool} {x : List Letter} (h : Sy a t x) (ha : 1 ≤ a)
    (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) (hk : 1 ≤ k0) :
    ∃ y, Bl y ∧ Gate R3 (Oca.hdr a b c d ++ nul k0) x
      (nul (ld a b c t) ++ (Oca.car (cb c t) (d-1) ++ nul k0)) y := by
  obtain ⟨g1, g2, g3, g4, g5, g6, rfl, ht, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact ⟨_, ⟨_, rfl⟩, read_bit t e ht ha hb hc hd h1 h2 h3 h4 h5 h6⟩

/-- Widths in null units: front nulls plus carrier = header. -/
lemma ld_width (a b c d : ℕ) (hd : 1 ≤ d) (t : Bool) :
    ld a b c t + (cb c t + (d-1) + 2) = a + b + c + d + 5 := by
  cases t with
  | true => change a+b+c+3 + (1 + (d-1) + 2) = _; omega
  | false => change a+b+4 + (c + (d-1) + 2) = _; omega

lemma nul_length (k : ℕ) : (nul k).length = 3 * k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [nul_add, List.length_append, ih]; rfl

lemma car_length (a b : ℕ) : (car a b).length = 3 * (a + b + 2) := by
  simp only [car, List.length_append, nul_length, List.length_cons, List.length_nil]
  omega


end Oca
namespace Train
open OMA.S_mo_483436 Oca
abbrev Bits := List Bool

def D (c : ℕ) := 6*c+60
def J (c : ℕ) := 6*c+58
def cap (c : ℕ) (b : Bool) := if b then 4*c+55 else 3*c+56

def cp (c : ℕ) (b : Bool) : Word := nul (cap c b) ++ (car (cb c b) c ++ nul c)
def hp (c : ℕ) : Word := nul (3*c+46) ++ (hdr 6 2 c (c+1) ++ nul c)
def data (c : ℕ) (u : Bits) := u.flatMap (cp c)
def packets (c : ℕ) (u : Bits) (n : ℕ) : Word := data c u ++ rp n (hp c)

lemma len_rp (n : ℕ) (u : Word) : (rp n u).length = u.length * n := flat_len _ _
lemma len_gap (n : ℕ) : (gap n).length = 2*n := len_rp _ _
lemma len_cp (c : ℕ) (b : Bool) : (cp c b).length = 3 * J c := by
  simp only [cp, J, List.length_append, nul_length, car_length]
  cases b <;> simp [cap, cb] <;> omega

lemma len_hp (c : ℕ) : (hp c).length = 3 * D c := by
  simp only [hp, hdr, List.length_append, nul_length, len_rp, List.length_cons, List.length_nil, D]
  omega

lemma len_data (c : ℕ) (u : Bits) : (data c u).length = 3 * J c * u.length := by
  induction u with
  | nil => simp [data]
  | cons b u ih =>
    change (cp c b ++ data c u).length = _
    rw [List.length_append, ih, len_cp, List.length_cons, Nat.mul_succ, Nat.add_comm]

lemma packets_add (c : ℕ) (u v : Bits) (n : ℕ) :
    packets c (u ++ v) n = data c u ++ packets c v n := by
  simp only [packets, data, List.flatMap_append, List.append_assoc]

lemma data_cons (c : ℕ) (b : Bool) (w : Bits) : data c (b :: w) = cp c b ++ data c w := rfl
lemma packets_cons (c : ℕ) (b : Bool) (w : Bits) (n : ℕ) :
    packets c (b :: w) n = cp c b ++ packets c w n := by
  rw [packets, data_cons, List.append_assoc]; rfl

variable {c : ℕ} {x : Word} {a : Bool}

lemma blank_hp (hc : 10 ≤ c) (h : Bl x) : Gate F (hp c) x (hp c) x := by
  exact (h.null.streams _).stream ((h.hdr (a := 6) (b := 2) (c := c) (d := c+1)
    (by omega) (by omega)).stream (h.null.streams _))

lemma blank_cp (h : Bl x) (c : ℕ) (b : Bool) : Gate F (cp c b) x (cp c b) x :=
  (h.null.streams _).stream ((h.car _ _).stream (h.null.streams _))

lemma blank_data (h : Bl x) (c : ℕ) (u : Bits) : Gate F (data c u) x (data c u) x := by
  induction u with
  | nil => exact gate_nil_stream _ _
  | cons b u ih => exact (blank_cp h c b).stream ih

lemma blank_packets (hc : 10 ≤ c) (h : Bl x) (u : Bits) (n : ℕ) :
    Gate F (packets c u n) x (packets c u n) x :=
  (blank_data h c u).stream ((blank_hp hc h).streams n)

lemma cross_data (hc : 10 ≤ c) (h : Sy 6 a x) (u : Bits) : Cross 2 x (data c u) := by
  induction u using List.reverseRecOn with
  | nil =>
    change Gate F ([] ++ nul 2) x (nul 2 ++ []) x
    rw [List.append_nil]; exact h.null.streams 2
  | append_singleton u b ih =>
    have g : Gate F (car (cb c b) c ++ nul (c+2)) x (nul 2 ++ (car (cb c b) c ++ nul c)) x :=
      h.carry (c := c) (d := c+1) (k0 := c+2) b (by omega) (by omega) (by omega)
    rw [nul_add, ← List.append_assoc] at g
    have hg : Cross 2 x (car (cb c b) c ++ nul c) := g
    have e : data c (u ++ [b]) = data c u ++ cp c b := by simp [data]
    rw [e, cp, show cap c b = 2 + (cap c b - 2) by unfold cap; split <;> omega]
    exact ih.mulk hg h.null _

lemma sym_packets (hc : 10 ≤ c) (h : Sy 6 a x) (u : Bits) (n : ℕ) :
    ∃ y, Bl y ∧ Gate F (packets c u (n+1)) x (nul 2 ++ packets c (u ++ [a]) n) y := by
  obtain ⟨y, hy, g⟩ := h.read (b := 2) (c := c) (d := c+1) (k0 := c)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have g' := (h.null.streams (3*c+44)).stream g
  change Gate F (nul (3*c+44) ++ _) x (nul (3*c+44) ++ (nul _ ++ (car _ c ++ nul c))) y at g'
  rw [← List.append_assoc _ (nul (ld 6 2 c a)), ← nul_add, show 3*c+44 + ld 6 2 c a = cap c a by
    cases a <;> simp [ld, cap] <;> omega] at g'
  have g2 : Gate F (data c u ++ nul 2) x (nul 2 ++ data c u) x := cross_data hc h u
  have g3 := (g2.stream g').stream ((blank_hp hc hy).streams n)
  refine ⟨y,hy,?_⟩
  have e : data c (u ++ [a]) = data c u ++ cp c a := by simp [data]
  rw [packets, packets, rp_succ, e]
  change Gate F _ x _ y at g3
  have ee : hp c = nul 2 ++ (nul (3*c+44) ++ (hdr 6 2 c (c+1) ++ nul c)) := by
    rw [hp, ← List.append_assoc (nul 2), ← nul_add, show 2+(3*c+44) = 3*c+46 by omega]
  rw [ee] at g3 ⊢
  simp only [List.append_assoc, cp, rp, nul] at g3 ⊢
  exact g3

inductive Wrote : Bits → Word → Prop where
  | blank {x : Word} : Bl x → Wrote [] x
  | bit {x : Word} {a : Bool} : Sy 6 a x → Wrote [a] x
  | join {u v : Bits} {x y : Word} : Wrote u x → Wrote v y → Wrote (u ++ v) (x ++ y)

lemma Wrote.rest {v : Bits} (h : Wrote v x) : Gate F [2,2,1] x [2,2,1] x := by
  induction h with
  | blank hz => exact hz.null
  | bit hz => exact hz.null
  | join _ _ i j => exact i.tape j

lemma Wrote.pass {v : Bits} (h : Wrote v x) (hc : 10 ≤ c) (u : Bits) (n : ℕ) :
    ∃ y, Bl y ∧ Gate F (packets c u (v.length + n)) x
      (nul (2*v.length) ++ packets c (u ++ v) n) y := by
  induction h generalizing u n with
  | @blank w hw =>
    rw [List.length_nil, Nat.zero_add, List.append_nil]
    exact ⟨w, hw, blank_packets hc hw u n⟩
  | @bit w a hw =>
    rw [List.length_singleton, Nat.add_comm]
    exact sym_packets hc hw u n
  | @join v w A B hv hw ih jh =>
    obtain ⟨ya, hya, ga⟩ := ih u (w.length+n)
    obtain ⟨yb, hyb, gb⟩ := jh (u++v) n
    have hg := hw.rest
    refine ⟨ya++yb, hya.tape hyb, ?_⟩
    rw [List.length_append, Nat.add_assoc, Nat.mul_add, nul_add, List.append_assoc,
      ← List.append_assoc u]
    exact ga.tape ((hg.streams _).stream gb)
end Train
namespace Oca
open OMA.S_mo_483436
theorem Gate.cast {a u b v a' u' b' v' : List Letter} (h : Gate R3 a u b v) (e1 : a = a') (e2 : u = u')
    (e3 : b = b') (e4 : v = v') : Gate R3 a' u' b' v' := by subst e1 e2 e3 e4; exact h

lemma rp_zero (u : List Letter) : rp 0 u = [] := rfl

namespace Tail

/-- Forces the value of a letter. -/
theorem stT {N N' T Z M Z' : List Letter} {p : ℕ} (h : Gate R3 N T N' T)
    (hz : Gate R3 (rp p N') Z M Z') : Gate R3 (rp p N) (T ++ Z) M (T ++ Z') := (h.streams p).tape hz

theorem stR {N U Z M Z' : List Letter} {p n : ℕ} (h : Gate R3 N U N U)
    (hz : Gate R3 (rp p N) Z M Z') : Gate R3 (rp p N) (rp n U ++ Z) M (rp n U ++ Z') :=
  ((h.streams p).tapes n).tape hz

theorem stW {W U U' Z M Z' : List Letter} {n : ℕ} (h : Gate R3 W U W U')
    (hz : Gate R3 W Z M Z') : Gate R3 W (rp n U ++ Z) M (rp n U' ++ Z') := (h.tapes n).tape hz

/-- A slow particle S moves one unit U per null. -/
theorem slow {N S U : List Letter} (h : Gate R3 N (S ++ U) N (U ++ S)) (hu : Gate R3 N U N U) (p : ℕ) :
    Gate R3 (rp p N) (S ++ rp p U) (rp p N) (rp p U ++ S) := by
  induction p with
  | zero => simpa [rp_zero] using gate_nil_stream R3 S
  | succ p ih =>
    rw [rp_succ p N]
    have h1 : Gate R3 N (S ++ rp (p+1) U) N (U ++ (S ++ rp p U)) := by
      rw [rp_succ, ← List.append_assoc, ← List.append_assoc]
      exact h.tape (hu.tapes p)
    have h2 : Gate R3 (rp p N) (U ++ (S ++ rp p U)) (rp p N) (rp (p+1) U ++ S) := by
      rw [rp_succ, List.append_assoc]
      exact Gate.tape (hu.streams p) ih
    exact h1.stream h2

theorem stS {N N' T T1 S U SC Z M Z' : List Letter} {p c g : ℕ} (h1 : Gate R3 N T1 N' T1)
    (h2 : Gate R3 N' (S ++ U) N' (U ++ S)) (h3 : Gate R3 N' U N' U) (e1 : T = T1 ++ S)
    (e2 : SC = S ++ rp c U) (hz : Gate R3 (rp p N') (rp g U ++ Z) M (rp g U ++ Z')) :
    Gate R3 (rp p N) (T ++ (rp (p + (c + g)) U ++ Z)) M
      (T1 ++ (rp p U ++ (SC ++ (rp g U ++ Z')))) := by
  subst e1 e2
  have h := Gate.tape (h1.streams p) (Gate.tape (slow h2 h3 p) (Gate.tape ((h3.streams p).tapes c) hz))
  simp only [rp_add, List.append_assoc] at h ⊢
  exact h

theorem stS0 {N N' N3 T T1 S U SC T3 Z M Z' : List Letter} {p : ℕ} (h1 : Gate R3 N T1 N' T1)
    (h2 : Gate R3 N' (S ++ U) N' (U ++ S)) (h3 : Gate R3 N' U N' U) (h4 : Gate R3 N' T3 N3 T3)
    (e1 : T = T1 ++ S) (e2 : SC = S ++ T3) (hz : Gate R3 (rp p N3) Z M Z') :
    Gate R3 (rp p N) (T ++ (rp p U ++ (T3 ++ Z))) M (T1 ++ (rp p U ++ (SC ++ Z'))) := by
  subst e1 e2
  have h := Gate.tape (h1.streams p) (Gate.tape (slow h2 h3 p) (Gate.tape (h4.streams p) hz))
  simp only [List.append_assoc] at h ⊢
  exact h

def w021 : List Letter := [0,2,1]
def w21 : List Letter := [2,1]
def w221 : List Letter := [2,2,1]
def w2121 : List Letter := [2,1,2,1]
def w01 : List Letter := [0,1]
def x1 : List Letter := [2,1,2,1,2,2,1,2,1,2,2,1,0,1,0,1]
def x2 : List Letter := [0,2,1,0,2,1,0,2,1,0,2,1]
def x3 : List Letter := [2,2,1,2,2,1,2,2,1,2,2,1]
def x4 : List Letter := [0,2,2,1,1,1,2,2,1,2,2,1]
def x5 : List Letter := [0,1,0,1,0,1,0,1,0,1,0,0,1,2,2,1]
def x6 : List Letter := [0,1,0,1,0,1,0,1,0,1]
def w001221 : List Letter := [0,0,1,2,2,1]
def w00122101 : List Letter := [0,0,1,2,2,1,0,1]
def w01001221 : List Letter := [0,1,0,0,1,2,2,1]
def x7 : List Letter := [0,0,1,2,2,1,2,1,2,1]
def x8 : List Letter := [0,2,2,1,1,1,2,2,1]
def x9 : List Letter := [2,2,1,2,2,1,2,2,1]
def w102 : List Letter := [1,0,2]
def w22 : List Letter := [2,2]
def x10 : List Letter := [0,1,0,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,0,1,2,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,2,1,2]
def w122 : List Letter := [1,2,2]
def w1222 : List Letter := [1,2,2,2]
def x11 : List Letter := [0,1,0,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,0,1,2,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,2,1,2,1,2,2,2]
def x12 : List Letter := [1,0,2,1,0,2,1,0,2,1,0,2]
def x13 : List Letter := [1,2,2,1,2,2,1,2,2,1,2,2]
def x14 : List Letter := [0,0,1,2,2,1,0,1,0,1]
def x15 : List Letter := [1,0,2,1,0,2,2,1,2,2,1]
def x16 : List Letter := [1,2,1,0,0,2,2,1,2,2,1]
def x17 : List Letter := [1,2,2,2,2,2,2,2,1,0,0]
def x18 : List Letter := [0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0]
def w1221 : List Letter := [1,2,2,1]
def x19 : List Letter := [0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,2,2,1]
def x20 : List Letter := [1,1,2,2,1,2,2,1,2,2,1]
def x21 : List Letter := [0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1]
def w12100221 : List Letter := [1,2,1,0,0,2,2,1]
def w11221221 : List Letter := [1,1,2,2,1,2,2,1]
def x22 : List Letter := [1,0,2,1,0,0,0,0,0,0,2,2,1]
def x23 : List Letter := [1,2,1,0,0,0,0,2,2,1,2,2,1]
def x24 : List Letter := [1,2,2,2,2,1,0,0,0,0,2,2,1]
def x25 : List Letter := [0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1]
def w0101 : List Letter := [0,1,0,1]
def x26 : List Letter := [0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1]
def x27 : List Letter := [1,1,2,2,1,1,1,2,2,1,2,2,1]
def w210 : List Letter := [2,1,0]
def x28 : List Letter := [1,0,1,2,1,2,2,1,0,1,2,1,2,1,2,1,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,1,2,1,2,1]
def x29 : List Letter := [2,1,2,2,2,2,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,0,1,2,1]
def x30 : List Letter := [2,1,2,1,2,1,2,1,2,1,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,1,0,1,0,1,0,1,0]
def x31 : List Letter := [1,0,1,0,1,0,1,2,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,2,1,2,1,2,2,2]
def x32 : List Letter := [1,0,1,2,1,2,2,1,0,1,2,1,2,1,2,1,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,2,2,2,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,0,1,2,1,2,1,2,1,2,1,2,1,2,1,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,2,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,2,1,2,1,2,2,2]
def w10 : List Letter := [1,0]
def x33 : List Letter := [0,1,0,1,2,2,1,0,1,0,1,0]
def x34 : List Letter := [2,2,2,2,2,1,0,1,0,1]
def x35 : List Letter := [1,0,2,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2,2,1,2,2,1]
def x36 : List Letter := [0,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2]
def x37 : List Letter := [0,2,1,0,0,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1]
def x38 : List Letter := [2,2,2,2,2,2,2,2,2,2,1,0,1,0,1,0,1,0,1,0,1,0,1,2,1,2,1,2,2,1,0,1,0,1,0,1,0,1,0,1]
def x39 : List Letter := [0,2,1,0,2,1,0,2,1,0,2,1,0,0,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1]
def x40 : List Letter := [2,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2,2,1,1,1,2,2,1,2,2,1]
def x41 : List Letter := [0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,2,2,1]
def x42 : List Letter := [2,2,2,2,2,2,2,2,2,2,1,0,1,0,1,0,1,0,1,0,1,0,1,2,1,2,1,2,2,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,2,2,1]
def x43 : List Letter := [1,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1]
def x44 : List Letter := [0,1,0,1,2,2,2,2,2,2,2,2]
def x45 : List Letter := [2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1]
def w212 : List Letter := [2,1,2]
def x46 : List Letter := [0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1]
def x47 : List Letter := [2,2,2,2,2,2,2,2,2,2,1,0,1,0,1,0,1,0,1,0,1,0,1,2,1,2,1,2,2,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1]
def x48 : List Letter := [2,2,1,2,2,1,2,2,1,2,2,1,1,2,1,0,0,2,2,1]
def x49 : List Letter := [2,1,0,2,1,0,2,1,0,2,2,1,1,1,2,2,1,2,2,1]
def x50 : List Letter := [1,0,0,0,0,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1]
def x51 : List Letter := [0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1]
def x52 : List Letter := [1,2,1,0,0,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1]
def x53 : List Letter := [0,1,0,1,0,1,0,1,0,1,0,1]
def w11221 : List Letter := [1,1,2,2,1]
def x54 : List Letter := [2,2,2,2,2,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1]
def x55 : List Letter := [1,0,2,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2,1,0,0,0,0,0,0,2,2,1]
def x56 : List Letter := [2,1,0,0,0,2,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2,1]
def x57 : List Letter := [0,2,1,0,2,1,0,2,1,0,2,1,0,2,2,1,1,1,2,2,1,2,2,1,2,2,1,2,2,1,2]
def x58 : List Letter := [2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]
def x59 : List Letter := [0,2,1,0,2,1,0,2,1,0,2,1,0,2,1,2,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2]
def x60 : List Letter := [2,2,2,2,2,2,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,2,2]
def x61 : List Letter := [2,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2,2,1,1,1,1,1,2,2,1,2,2,1]
def x62 : List Letter := [2,2,2,2,2,2,2,2,2,2,2,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1]
def x63 : List Letter := [0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1]
def x64 : List Letter := [2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1]
def x65 : List Letter := [2,2,1,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1]
def x66 : List Letter := [0,1,0,1,2,1,2,1,2,1,2,1]
def x67 : List Letter := [1,0,0,0,0,0,0,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1]
def x68 : List Letter := [0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,2,2,1]
def x69 : List Letter := [0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1]
def x70 : List Letter := [2,2,1,2,2,1,2,2,1,1,1,2,2,1]
def x71 : List Letter := [0,2,1,0,0,0,2,1,0,2,1,0,2,1]
def x72 : List Letter := [2,1,2,2,1,1,1,2,2,1,2,2,1,2]
def x73 : List Letter := [1,0,2,1,0,2,1,2,1,0,2,1,0,2]
def x74 : List Letter := [1,2,1,0,0,2,2,1,2,2,1,2,2,1]
def x75 : List Letter := [0,1,0,1,0,1,2,1,2,1,2,1]
def x76 : List Letter := [1,1,2,2,1,2,2,1,2,2,1,2,2,1]
def x77 : List Letter := [2,2,2,2,1,2,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,2,2,2,2,2,1,0,1,0,1,0,1,0,1,0,1,0,1,0]
def w122121 : List Letter := [1,2,2,1,2,1]
def x78 : List Letter := [2,2,2,2,1,2,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,2,2,2,2,2,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,2,2,1,2,1]
def x79 : List Letter := [2,2,2,2,2,1,2,2,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,2,2,1,0,1,2,2,2,2,2,2]
def x80 : List Letter := [0,2,1,0,2,1,0,2,1,0,2]
def x81 : List Letter := [2,1,2,2,1,2,2,1,2,2,1]
def x82 : List Letter := [2,1,0,2,1,0,2,1,0,2,1]
def x83 : List Letter := [0,1,0,1,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,0,1,0,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1]
def w221222 : List Letter := [2,2,1,2,2,2]
def x84 : List Letter := [0,1,0,1,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,0,1,0,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,2,1,2,2,2]
def x85 : List Letter := [0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,2,2,1]
def x86 : List Letter := [0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1]
def w10210210 : List Letter := [1,0,2,1,0,2,1,0]
def w02102102 : List Letter := [0,2,1,0,2,1,0,2]
def x87 : List Letter := [0,1,0,1,2,2,2,2,1,0,1,0,1,0,1,0,1,0,1,0,1,2,1,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]
def w212210 : List Letter := [2,1,2,2,1,0]
def x88 : List Letter := [0,1,0,1,2,2,2,2,1,0,1,0,1,0,1,0,1,0,1,0,1,2,1,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,1,0]
def x89 : List Letter := [2,1,0,2,1,0,2,1,0,2,1,0,2,2,1,1,1,2,2,1]
def x90 : List Letter := [1,0,2,1,0,2,1,0,2,1,0,0,0,0,2,2,1,2,2,1]
def w010101 : List Letter := [0,1,0,1,0,1]
def x91 : List Letter := [0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1]
def x92 : List Letter := [1,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1]
def x93 : List Letter := [2,2,2,2,2,1,2,2,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,2,2,1,0,1,2,2,2,2]
def x94 : List Letter := [0,2,1,0,2,1,0,2,1,0,2,1,0]
def x95 : List Letter := [2,1,2,2,1,2,2,1,1,1,2,2,1]
def x96 : List Letter := [2,1,0,2,1,0,2,1,0,2,1,0,2]
def x97 : List Letter := [1,0,0,0,0,0,0,2,2,1,2,2,1]
def x98 : List Letter := [0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,2,2,1,0,1]
def x99 : List Letter := [0,1,0,0,1,2,2,1,0,1]
def x100 : List Letter := [0,0,1,2,2,1,0,1,0,1,0,1]

lemma ltg0 : Gate R3 [0,2,2,1,1,1,2,2,1,2] [2,1,2,1,2,2,1,2,1,2] [1,2,2,1,0,2,1,0,0,2] [2,2,2,2,2,2,2,2,2,2] := by decide
lemma ltg1 : Gate R3 [1,2,2,1,0,2,1,0,0,2] [2,1,0,1,0,1] [2,2,1,2,2,1,2,2,1,2] [2,1,2,2,2,2] := by decide
lemma ltg2 : Gate R3 [2,1] [2,2,2,2,2,2,2,2,2,2] [2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg3 : Gate R3 [2,1] [2,1,2,2,2,2] [2,1] [0,0,1,2,2,1] := by decide
lemma ltg4 : Gate R3 [2,2,1] [0,1,0,1,2,2,2,2,2,2] [2,1,2] [0,1,0,1,2,2,2,2,2,2] := by decide
lemma ltg5 : Gate R3 [2,1,2] [2,2,2,2,2,2,2,2,1,0] [2,1,0] [2,2,2,2,2,2,2,2,1,0] := by decide
lemma ltg6 : Gate R3 [2,1,0] [1,2,2,1,2,1,2,1,2,1] [0,2,1] [1,2,2,1,2,1,2,1,2,1] := by decide
lemma ltg7 : Gate R3 [0,2,1] [2,1,2,1,2,1,2,2,1,2] [1,2,2] [2,1,2,1,2,1,2,2,1,2] := by decide
lemma ltg8 : Gate R3 [2,2,1,2,2,1,2,2,1,2] [0,1,0,1,2,2,2,2,2,2] [2,1,2,2,1,2,2,1,2,2] [2,2,2,2,1,2,1,2,1,2] := by decide
lemma ltg9 : Gate R3 [2,1,2,2,1,2,2,1,2,2] [2,2,2,2,2,2,2,2,1,0] [2,1,0,2,1,0,2,1,0,2] [1,2,1,2,1,2,1,2,2,2] := by decide
lemma ltg10 : Gate R3 [2,1,0,2,1,0,2,1,0,2] [1,2,2,1,2,1,2,1,2,1] [0,2,1,0,2,1,0,2,1,0] [2,1,2,2,1,0,1,0,1,0] := by decide
lemma ltg11 : Gate R3 [0,2,1,0,2,1,0,2,1,0] [2,1,2,1,2,1,2,2,1,2] [1,2,2,1,2,2,1,2,2,1] [1,0,1,0,1,0,1,2,2,1] := by decide
lemma ltg12 : Gate R3 [2,1] [2,2,2,2,1,2,1,2,1,2] [1,2] [0,1,0,1,2,2,2,2,2,2] := by decide
lemma ltg13 : Gate R3 [1,2] [1,2,1,2,1,2,1,2,2,2] [1,0] [2,2,2,2,2,2,2,2,1,0] := by decide
lemma ltg14 : Gate R3 [1,0] [2,1,2,2,1,0,1,0,1,0] [2,1] [1,2,2,1,2,1,2,1,2,1] := by decide
lemma ltg15 : Gate R3 [2,1] [1,0,1,0,1,0,1,2,2,1] [2,2] [2,1,2,1,2,1,2,2,1,2] := by decide
lemma ltg16 : Gate R3 [1,2,1,0,0,2,2,1,2,2] [0,1,0,1,2,2,2,2,2,2] [1,0,0,0,0,2,2,1,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg17 : Gate R3 [1,0,0,0,0,2,2,1,2,2] [2,2,2,2,2,2,2,2,1,0] [0,0,0,0,0,2,2,1,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg18 : Gate R3 [0,0,0,0,0,2,2,1,2,2] [1,2,2,1,2,1,2,1,2,1] [0,2,2,1,1,1,1,1,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg19 : Gate R3 [0,2,2,1,1,1,1,1,2,2] [2,1,2,1,2,1,2,2,1,2] [1,2,2,2,2,2,2,2,1,0] [1,2,1,2,1,2,1,2,1,0] := by decide
lemma ltg20 : Gate R3 [1] [1,2,1,2,1,2,1,2,1,2] [1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg21 : Gate R3 [1] [1,2,1,2,1,2,1,2,1,0] [0] [0,1,0,1,0,1,0,1,0,0] := by decide
lemma ltg22 : Gate R3 [1,1,2,2,1,2,2,1,2,2] [0,0,1,2,2,1,0,1,0,1] [1,2,1,0,0,2,2,1,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg23 : Gate R3 [1,1,2,2,1,2,2,1,2,2] [0,1,0,1,0,1,0,1,0,1] [1,1,2,2,1,2,2,1,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg24 : Gate R3 [2,2,1] [0,1,0,1,0,1,0,1,0,1] [2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg25 : Gate R3 [2,2,1] [0,1,0,1,0,1,0,1] [2,2,1] [0,1,0,1,0,1,0,1] := by decide
lemma ltg26 : Gate R3 [1,1,2,2,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] [1,1,2,2,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg27 : Gate R3 [1,1,2,2,1,2,2,1] [0,1,0,1,0,1,0,1] [1,1,2,2,1,2,2,1] [0,1,0,1,0,1,0,1] := by decide
lemma ltg28 : Gate R3 [1,2,1,0,0,0,0,2,2,1] [0,1,0,1,2,2,2,2,2,2] [1,0,0,0,0,0,0,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg29 : Gate R3 [1,0,0,0,0,0,0,2,2,1] [2,2,2,2,2,2,2,2,1,0] [0,0,0,0,0,0,0,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg30 : Gate R3 [0,0,0,0,0,0,0,2,2,1] [1,2,2,1,2,1,2,1,2,1] [0,2,2,1,1,2,2,1,1,1] [0,0,0,1,0,1,0,1,0,1] := by decide
lemma ltg31 : Gate R3 [0,2,2,1,1,2,2,1,1,1] [2,1,2,1,2,1,2,2,1,2] [1,2,2,2,2,1,0,0,0,0] [0,1,0,1,0,1,0,1,0,0] := by decide
lemma ltg32 : Gate R3 [2,2,1] [0,0,0,1,0,1,0,1,0,1] [2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg33 : Gate R3 [2,2,1] [0,1,0,1,0,1,0,1,0,0] [2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg34 : Gate R3 [1,1,2,2,1,1,1,2,2,1] [0,0,1,2,2,1,0,1,0,1] [1,2,1,0,0,0,0,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg35 : Gate R3 [1,1,2,2,1,1,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] [1,1,2,2,1,1,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg36 : Gate R3 [2,1,0] [1,0,1,2,1,2,2,1,0,1] [2,2,1] [1,0,1,2,1,2,2,1,0,1] := by decide
lemma ltg37 : Gate R3 [2,2,1] [2,1,2,1,2,1,2,1,2,1] [0,2,1] [2,1,2,1,2,1,2,1,2,1] := by decide
lemma ltg38 : Gate R3 [0,2,1] [2,1,2,2,1,2,1,2,2,1] [2,2,1] [2,1,2,2,1,2,1,2,2,1] := by decide
lemma ltg39 : Gate R3 [0,2,1] [2,1,2,2,2,2,1,0,1,0] [2,1,0] [2,1,2,2,2,2,1,0,1,0] := by decide
lemma ltg40 : Gate R3 [2,1,0] [1,0,1,0,1,0,1,0,1,0] [2,1,0] [1,0,1,0,1,0,1,0,1,0] := by decide
lemma ltg41 : Gate R3 [2,1,0] [1,2,2,2,2,2,2,2,2,2] [1,0,2] [1,2,2,2,2,2,2,2,2,2] := by decide
lemma ltg42 : Gate R3 [1,0,2] [2,2,2,2,2,1,0,1,2,1] [0,2,1] [2,2,2,2,2,1,0,1,2,1] := by decide
lemma ltg43 : Gate R3 [0,2,1] [2,1,2,1,2,1,2,1,2,1] [0,2,1] [2,1,2,1,2,1,2,1,2,1] := by decide
lemma ltg44 : Gate R3 [0,2,1] [2,2,2,2,1,2,2,2,2,2] [1,0,2] [2,2,2,2,1,2,2,2,2,2] := by decide
lemma ltg45 : Gate R3 [1,0,2] [2,2,2,2,2,2,2,2,2,1] [2,2,1] [2,2,2,2,2,2,2,2,2,1] := by decide
lemma ltg46 : Gate R3 [2,2,1] [2,2,1,0,1,0,1,0,1,0] [2,1,0] [2,2,1,0,1,0,1,0,1,0] := by decide
lemma ltg47 : Gate R3 [0,2,2,1,2,2,1,2,2,1] [1,0,1,2,1,2,2,1,0,1] [2,2,1,1,1,1,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg48 : Gate R3 [2,2,1,1,1,1,1,2,2,1] [2,1,2,1,2,1,2,1,2,1] [0,2,1,0,0,2,1,0,2,1] [2,1,2,1,2,1,2,1,2,1] := by decide
lemma ltg49 : Gate R3 [0,2,1,0,0,2,1,0,2,1] [2,1,2,2,1,2,1,2,2,1] [2,2,1,2,1,2,2,1,2,2] [2,1,2,2,2,2,2,2,1,2] := by decide
lemma ltg50 : Gate R3 [2,2,1,2,1,2,2,1,2,2] [2,1,2,1,2,1,2,1,2,1] [0,2,1,0,0,2,2,1,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg51 : Gate R3 [2,2,1,2,2,1,2,2,1,2] [0,1,0,1,0,1,0,1,0,1] [2,2,1,2,2,1,2,2,1,2] [2,2,2,2,2,2,2,2,2,2] := by decide
lemma ltg52 : Gate R3 [2,2,1,2,2,1,2,2,1,2] [2,1,2,1,2,1,2,1,2,1] [0,2,1,0,2,1,0,2,1,0] [1,0,1,0,1,0,1,0,1,0] := by decide
lemma ltg53 : Gate R3 [0,2,1,0,2,1,0,2,1,0] [2,1,2,2,2,2,2,2,1,2] [1,2,2,1,2,2,1,2,2,1] [1,0,1,2,1,2,1,2,2,1] := by decide
lemma ltg54 : Gate R3 [1,2,2,1,2,2,1,2,2,1] [1,2,1,2,1,2,1,2,1,2] [1,2,2,1,2,2,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg55 : Gate R3 [2,1,2,2,1,2,2,1,2] [2,2,2,2,2,2,2,2,2,2] [2,1,2,2,1,2,2,1,2] [2,2,2,2,2,2,2,2,2,2] := by decide
lemma ltg56 : Gate R3 [2,1,2,2,1,2,2,1,2] [1,0,1,0,1,0,1,0,1,0] [2,1,0,2,1,0,2,1,0] [1,0,1,0,1,0,1,0,1,0] := by decide
lemma ltg57 : Gate R3 [2,1,0,2,1,0,2,1,0] [1,0,1,2,1,2,1,2,2,1] [2,2,1,2,2,1,2,2,1] [1,0,1,2,1,2,1,2,2,1] := by decide
lemma ltg58 : Gate R3 [2,2,1,2,2,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] [2,2,1,2,2,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg59 : Gate R3 [0,2,1,0,0,2,2,1,2,2] [2,1,2,2,2,2,1,0,1,0] [2,1,0,2,1,0,2,2,1,1] [1,2,1,2,1,0,0,1,0,1] := by decide
lemma ltg60 : Gate R3 [2,1,0,2,1,0,2,2,1,1] [1,0,1,0,1,0,1,0,1,0] [2,1,0,2,1,0,2,2,1,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg61 : Gate R3 [2,1,0,2,1,0,2,2,1,1] [1,2,2,2,2,2,2,2,2,2] [1,0,2,1,0,2,1,0,0,0] [0,0,1,0,1,0,1,0,1,0] := by decide
lemma ltg62 : Gate R3 [1,0,2,1,0,2,1,0,0,0] [2,2,2,2,2,1,0,1,2,1] [0,2,1,0,2,1,0,2,1,0] [1,0,1,0,1,2,1,0,1,0] := by decide
lemma ltg63 : Gate R3 [1,2,2,1,2,2,1,2,2,1] [1,2,1,2,1,0,0,1,0,1] [1,2,2,1,2,2,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg64 : Gate R3 [1,2,2,1,2,2,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] [1,2,2,1,2,2,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg65 : Gate R3 [1,2,2,1,2,2,1,2,2,1] [0,0,1,0,1,0,1,0,1,0] [0,2,2,1,2,2,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg66 : Gate R3 [0,2,2,1,2,2,1,2,2,1] [1,0,1,0,1,2,1,0,1,0] [2,1,0,0,2,2,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg67 : Gate R3 [0,2,1,0,2,1,0,2,1,0] [2,1,2,1,2,1,2,1,2,1] [0,2,1,0,2,1,0,2,1,0] [1,0,1,0,1,0,1,0,1,0] := by decide
lemma ltg68 : Gate R3 [0,2,1,0,2,1,0,2,1,0] [2,2,2,2,1,2,2,2,2,2] [1,0,2,1,0,2,1,0,2,1] [1,2,1,2,2,1,2,1,2,1] := by decide
lemma ltg69 : Gate R3 [1,0,2,1,0,2,1,0,2,1] [2,2,2,2,2,2,2,2,2,1] [2,2,1,2,2,1,2,2,1,2] [2,1,2,1,2,1,2,1,2,2] := by decide
lemma ltg70 : Gate R3 [2,2,1,2,2,1,2,2,1,2] [2,2,1,0,1,0,1,0,1,0] [2,1,0,2,1,0,2,1,0,2] [1,2,2,2,2,2,2,2,2,2] := by decide
lemma ltg71 : Gate R3 [2,1,0,0,2,2,1,2,2,1] [1,0,1,0,1,0,1,0,1,0] [2,1,0,0,2,2,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg72 : Gate R3 [2,1,0,0,2,2,1,2,2,1] [1,2,1,2,2,1,2,1,2,1] [0,2,1,0,2,1,0,0,0,0] [0,1,0,0,0,0,1,0,1,0] := by decide
lemma ltg73 : Gate R3 [0,2,1,0,2,1,0,0,0,0] [2,1,2,1,2,1,2,1,2,2] [2,1,2,2,1,2,2,2,2,2] [1,0,1,0,1,0,1,0,1,2] := by decide
lemma ltg74 : Gate R3 [2,1,2,2,1,2,2,2,2,2] [1,2,2,2,2,2,2,2,2,2] [1,0,2,1,0,2,1,0,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg75 : Gate R3 [2,2,1,2,2,1,2,2,1] [0,1,0,0,0,0,1,0,1,0] [2,2,1,2,2,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg76 : Gate R3 [2,2,1,2,2,1,2,2,1] [1,0,1,0,1,0,1,0,1,2] [1,0,0,2,2,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg77 : Gate R3 [1,0,0,2,2,1,2,2,1] [1,2,1,2,1,2,1,2,1,2] [1,1,1,2,2,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg78 : Gate R3 [2,1,0,2,1,0,2,1,0,2] [1,0,1,0,1,0,1,2,2,1] [2,2,1,2,2,1,2,2,1,2] [2,2,2,2,2,2,2,1,2,2] := by decide
lemma ltg79 : Gate R3 [0,2,1,0,2,1,0,2,1,0] [2,1,2,2,1,2,1,2,2,2] [1,0,2,1,0,2,1,0,2,1] [1,0,1,2,2,1,0,1,2,1] := by decide
lemma ltg80 : Gate R3 [1,0,2,1,0,2,1,0,2,2] [2,2,2,2,2,2,2,1,2,2] [2,1,2,2,1,2,2,1,2,2] [1,2,1,2,1,2,1,0,1,2] := by decide
lemma ltg81 : Gate R3 [2,1,2,2,1,2,2,1,2,2] [1,0,1,0,1,0,1,0,1,0] [2,1,0,2,1,0,2,1,0,2] [2,2,2,2,2,2,2,2,2,2] := by decide
lemma ltg82 : Gate R3 [2,1,0,2,1,0,2,1,0,2] [1,0,1,2,2,1,0,1,2,1] [0,2,1,0,2,1,0,2,1,0] [2,2,2,1,2,2,2,2,1,0] := by decide
lemma ltg83 : Gate R3 [1,1,1,2,2,1,2,2,1] [1,2,1,2,1,2,1,0,1,2] [2,2,2,1,0,0,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg84 : Gate R3 [2,2,2,1,0,0,2,2,1] [2,2,2,2,2,2,2,2,2,2] [2,1,1,1,1,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg85 : Gate R3 [2,1,1,1,1,1,2,2,1] [2,2,2,1,2,2,2,2,1,0] [2,1,0,2,2,1,2,2,1] [0,1,0,1,0,0,1,2,2,1] := by decide
lemma ltg86 : Gate R3 [1,1,2,2,1,2,2,1,2,2] [0,1,0,1,2,2,1,0,1,0] [0,2,2,1,2,2,1,2,2,1] [1,2,1,2,2,1,0,1,0,1] := by decide
lemma ltg87 : Gate R3 [0,2,2,1,2,2,1,2,2,1] [1,0] [0,2,2,1,2,2,1,2,2,1] [0,1] := by decide
lemma ltg88 : Gate R3 [1,2,2,1,2,2,1,2,2,1] [1,2,1,2,2,1,0,1,0,1] [2,2,1,2,2,1,2,2,1,2] [0,1,0,1,2,2,2,2,2,2] := by decide
lemma ltg89 : Gate R3 [2,2,1,2,2,1,2,2,1,2] [0,1] [2,2,1,2,2,1,2,2,1,2] [2,2] := by decide
lemma ltg90 : Gate R3 [2,2,1,2,2,1,2,2,1] [0,1,0,1,2,2,2,2,2,2] [2,1,2,2,1,2,2,1,2] [0,1,0,1,2,2,2,2,2,2] := by decide
lemma ltg91 : Gate R3 [2,1,2,2,1,2,2,1,2] [2,2] [2,1,2,2,1,2,2,1,2] [2,2] := by decide
lemma ltg92 : Gate R3 [2,1,2,2,1,2,2,1,2,2] [2,2,2,2,2,1,0,1,0,1] [1,1,2,2,1,2,2,1,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg93 : Gate R3 [2,1,2] [2,2,2,2,2,2,2,2,2,2] [2,1,2] [2,2,2,2,2,2,2,2,2,2] := by decide
lemma ltg94 : Gate R3 [2,1,2] [1,0,1,0,1,0,1,0,1,0] [2,1,0] [1,0,1,0,1,0,1,0,1,0] := by decide
lemma ltg95 : Gate R3 [2,1,0] [1,0,1,2,1,2,1,2,2,1] [2,2,1] [1,0,1,2,1,2,1,2,2,1] := by decide
lemma ltg96 : Gate R3 [2,1,0,2,1,0,2,1,0,2] [0,0,1,2,2,1,0,1,0,1] [2,2,1,2,2,1,2,2,1,2] [2,2,2,1,2,2,2,2,2,2] := by decide
lemma ltg97 : Gate R3 [2,1,1,1,2,2,1,2,2,1] [2,2,2,1,2,2,2,2,2,2] [2,1,1,2,1,0,0,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg98 : Gate R3 [1,0,0,0,0,2,2,1,2,2] [2,2,2,2,2,2,2,2,2,2] [1,0,0,0,0,2,2,1,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg99 : Gate R3 [1,0,0,0,0,2,2,1,2,2] [1,0,1,0,1,0,1,0,1,0] [0,0,0,0,0,2,2,1,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg100 : Gate R3 [0,0,0,0,0,2,2,1,2,2] [1,0,1,2,1,2,1,2,2,1] [2,1,0,2,1,0,2,1,0,2] [1,2,1,2,1,0,1,2,2,2] := by decide
lemma ltg101 : Gate R3 [2,1,0,2,1,0,2,1,0,2] [0,1,0,1,0,1,0,1,0,1] [2,1,0,2,1,0,2,1,0,2] [2,2,2,2,2,2,2,2,2,2] := by decide
lemma ltg102 : Gate R3 [1,2,2,1,2,2,1,2,2,1] [1,2,1,2,1,0,1,2,2,2] [2,1,1,1,2,2,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg103 : Gate R3 [2,1,1,1,2,2,1,2,2,1] [2,2,2,2,2,2,2,2,2,2] [2,1,1,1,2,2,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg104 : Gate R3 [2,1,0,2,1,0,2,1,0,2] [0,1,0,1] [2,1,0,2,1,0,2,1,0,2] [2,2,2,2] := by decide
lemma ltg105 : Gate R3 [2,1,1,1,2,2,1,2,2,1] [2,2,2,2] [2,1,1,1,2,2,1,2,2,1] [0,1,0,1] := by decide
lemma ltg106 : Gate R3 [1,0,0,0,0,2,2,1,2,2] [2,2] [1,0,0,0,0,2,2,1,2,2] [1,2] := by decide
lemma ltg107 : Gate R3 [1,2,2,1,2,2,1,2,2,1] [1,2] [1,2,2,1,2,2,1,2,2,1] [0,1] := by decide
lemma ltg108 : Gate R3 [1,2,1,0,0,2,2,1,2,2] [0,1,0,1,0,1,0,1,0,1] [1,2,1,0,0,2,2,1,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg109 : Gate R3 [1,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] [1,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg110 : Gate R3 [1,1,2,2,1] [0,1,0,1] [1,1,2,2,1] [0,1,0,1] := by decide
lemma ltg111 : Gate R3 [2,1,0,0,0,2,1,0,2,1] [1,0,1,2,1,2,2,1,0,1] [2,2,1,2,2,1,2,2,2,1] [2,1,2,2,2,2,2,2,2,1] := by decide
lemma ltg112 : Gate R3 [2,2,1,2,2,1,2,2,2,1] [2,1,2,1,2,1,2,1,2,1] [0,2,1,0,2,1,0,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg113 : Gate R3 [0,2,1,0,2,1,0,2,2,1] [2,1,2,2,1,2,1,2,2,1] [2,2,1,2,2,1,2,2,1,2] [0,1,0,0,1,2,2,1,2,2] := by decide
lemma ltg114 : Gate R3 [0,2,1,0,2,1,0,2,1,0] [2,1,2,2,2,2,2,2,2,1] [0,0,2,2,1,2,2,1,2,2] [1,0,1,2,1,2,1,2,1,2] := by decide
lemma ltg115 : Gate R3 [0,0,2,2,1,2,2,1,2,2] [0,1,0,1,0,1,0,1,0,1] [1,1,2,2,1,2,2,1,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg116 : Gate R3 [1,1,2,2,1,2,2,1,2,2] [0,1,0,0,1,2,2,1,2,2] [2,1,2,2,2,1,0,0,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg117 : Gate R3 [2,1,2,2,2,1,0,0,2,2] [1,0,1,0,1,0,1,0,1,0] [2,1,0,2,2,1,1,1,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg118 : Gate R3 [2,1,0,2,1,0,2,1,0,2] [1,0,1,2,1,2,1,2,1,2] [1,2,2,1,2,2,1,2,2,1] [2,2,2,1,0,1,0,1,0,1] := by decide
lemma ltg119 : Gate R3 [1] [2,2,2,1,0,1,0,1,0,1] [2] [2,1,2,2,2,2,2,2,2,2] := by decide
lemma ltg120 : Gate R3 [2] [0,1,0,1,0,1,0,1,0,1] [2] [2,2,2,2,2,2,2,2,2,2] := by decide
lemma ltg121 : Gate R3 [0,2,1,0,2,1,0,2,1,0] [2,1,2,2,2,2,1,0,1,0] [2,1,0,2,1,0,2,1,0,2] [1,0,1,2,1,2,2,2,2,2] := by decide
lemma ltg122 : Gate R3 [2,1,0,2,1,0,2,1,0,2] [1,0,1,0,1,0,1,0,1,0] [2,1,0,2,1,0,2,1,0,2] [2,2,2,2,2,2,2,2,2,2] := by decide
lemma ltg123 : Gate R3 [2,1,0,2,1,0,2,1,0,2] [1,2,2,2,2,2,2,2,2,2] [1,0,2,1,0,2,1,0,2,1] [2,1,2,1,2,1,2,1,2,1] := by decide
lemma ltg124 : Gate R3 [1,0,2,1,0,2,1,0,2,1] [2,2,2,2,2,1,0,1,2,1] [0,2,1,0,2,1,0,2,1,0] [2,1,2,1,2,2,2,2,1,0] := by decide
lemma ltg125 : Gate R3 [2,1,0,2,2,1,1,1,2,2] [1,0,1,2,1,2,2,2,2,2] [1,0,2,1,0,0,2,1,0,2] [1,2,1,2,1,2,2,2,2,2] := by decide
lemma ltg126 : Gate R3 [1,0,2,1,0,0,2,1,0,2] [2,2,2,2,2,2,2,2,2,2] [1,0,2,1,0,0,2,1,0,2] [2,2,2,2,2,2,2,2,2,2] := by decide
lemma ltg127 : Gate R3 [1,0,2,1,0,0,2,1,0,2] [2,1,2,1,2,1,2,1,2,1] [0,2,1,0,2,2,1,2,2,1] [2,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg128 : Gate R3 [0,2,1,0,2,2,1,2,2,1] [2,1,2,1,2,2,2,2,1,0] [2,1,0,2,1,2,1,0,2,1] [0,1,0,1,0,1,0,1,2,1] := by decide
lemma ltg129 : Gate R3 [1,2,2,1,2,2,1,2,2,1] [1,2,1,2,1,2,2,2,2,2] [1,0,2,1,0,2,1,0,2,1] [0,1,0,1,0,1,2,1,2,1] := by decide
lemma ltg130 : Gate R3 [1,0,2,1,0,2,1,0,2,1] [2,2,2,2,2,2,2,2,2,2] [1,0,2,1,0,2,1,0,2,1] [2,1,2,1,2,1,2,1,2,1] := by decide
lemma ltg131 : Gate R3 [1,0,2,1,0,2,1,0,2,1] [2,1,0,1,0,1,0,1,0,1] [2,2,1,2,2,1,2,2,1,2] [2,2,2,2,2,2,2,2,2,2] := by decide
lemma ltg132 : Gate R3 [2,2,1,2,2,1,2,2,1,2] [0,1,0,1,0,1,0,1,2,1] [0,2,1,0,2,1,0,2,1,0] [2,2,2,2,2,2,2,2,1,0] := by decide
lemma ltg133 : Gate R3 [2] [0,1,0,1,0,1,2,1,2,1] [0] [2,2,2,2,2,2,1,0,1,0] := by decide
lemma ltg134 : Gate R3 [0] [2,1,2,1,2,1,2,1,2,1] [0] [1,0,1,0,1,0,1,0,1,0] := by decide
lemma ltg135 : Gate R3 [0] [2,2,2,2,2,2,2,2,2,2] [2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg136 : Gate R3 [2] [2,2,2,2,2,2,2,2,1,0] [2] [1,2,1,2,1,2,1,2,2,2] := by decide
lemma ltg137 : Gate R3 [2,1,0,2,1,2,1,0,2,1] [1,0,1,0,1,0,1,0,1,0] [2,1,0,2,1,0,0,0,2,1] [2,1,2,1,2,1,2,1,2,1] := by decide
lemma ltg138 : Gate R3 [2,1,0,2,1,0,0,0,2,1] [1,2,1,2,2,1,2,1,2,1] [0,2,1,0,2,1,0,2,2,1] [2,2,2,2,2,1,0,1,0,1] := by decide
lemma ltg139 : Gate R3 [0,2,1,0,2,1,0,2,2,1] [2,1,2,1,2,1,2,1,2,2] [2,1,2,2,1,2,2,1,0,0] [0,1,0,1,0,1,0,1,0,0] := by decide
lemma ltg140 : Gate R3 [2,1,2,2,1,2,2,1,0,0] [1,2,2,2,2,2,2,2,2,2] [1,0,2,1,0,2,1,0,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg141 : Gate R3 [0,2,1,0,2,1,0,2,1,0] [2,2,2,2,2,1,0,1,0,1] [1,1,2,2,1,2,2,1,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg142 : Gate R3 [1,1,2,2,1,2,2,1,2,2] [0,1,0,1,0,1,0,1,0,0] [0,0,2,2,1,2,2,1,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg143 : Gate R3 [0,0,2,2,1,2,2,1,2,2] [1,2,1,2,1,2,1,2,1,2] [1,1,1,1,1,2,2,1,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg144 : Gate R3 [2] [1,0,1,0,1,0,1,0,1,0] [2] [2,2,2,2,2,2,2,2,2,2] := by decide
lemma ltg145 : Gate R3 [2] [1,2,1,2,1,2,1,2,1,2] [1] [2,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg146 : Gate R3 [1,1,1,1,1,2,2,1,2,2] [1,2,1,2,1,2,1,0,1,2] [2,2,2,2,2,1,0,0,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg147 : Gate R3 [2,2,2,2,2,1,0,0,2,2] [2,2,2,2,2,2,2,2,2,2] [2,1,1,2,2,1,1,1,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg148 : Gate R3 [2,1,1,2,2,1,1,1,2,2] [2,2,2,1,2,2,2,2,1,0] [2,1,0,0,0,0,0,0,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg149 : Gate R3 [2,2,1,1,2,2,1,2,2,1] [0,1,0,1,2,2,1,0,1,0] [2,1,0,0,0,2,1,0,2,1] [0,1,0,1,2,1,2,1,2,1] := by decide
lemma ltg150 : Gate R3 [2,1,0,0,0,2,1,0,2,1] [1,0] [2,1,0,0,0,2,1,0,2,1] [2,1] := by decide
lemma ltg151 : Gate R3 [2,2,1,2,2,1,2,2,1,2] [0,1,0,1,2,1,2,1,2,1] [0,2,1,0,2,1,0,2,1,0] [2,2,2,2,1,0,1,0,1,0] := by decide
lemma ltg152 : Gate R3 [0,2,1,0,2,1,0,2,1,0] [2,1] [0,2,1,0,2,1,0,2,1,0] [1,0] := by decide
lemma ltg153 : Gate R3 [2,1,2,2,1,2,2,1,2,2] [2,2,2,2,1,0,1,0,1,0] [2,1,0,2,1,0,2,1,0,2] [1,2,1,2,2,2,2,2,2,2] := by decide
lemma ltg154 : Gate R3 [2,1,0,2,1,0,2,1,0,2] [1,0] [2,1,0,2,1,0,2,1,0,2] [2,2] := by decide
lemma ltg155 : Gate R3 [1] [1,2,1,2,2,2,2,2,2,2] [1] [0,1,0,1,2,1,2,1,2,1] := by decide
lemma ltg156 : Gate R3 [1] [2,2] [1] [2,1] := by decide
lemma ltg157 : Gate R3 [1,0,0,0,0,0,0,2,2,1] [2,2,2,2,2,1,0,1,0,1] [2,2,1,1,2,2,1,2,2,1] [0,1,0,1,0,0,1,2,2,1] := by decide
lemma ltg158 : Gate R3 [2,2,1,1,2,2,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] [2,2,1,1,2,2,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg159 : Gate R3 [2,2,1,1,2,2,1,2,2,1] [0,1,0,1] [2,2,1,1,2,2,1,2,2,1] [0,1,0,1] := by decide
lemma ltg160 : Gate R3 [2,2,1,2,2,1,2,2,1,2] [0,1,0,1,0,0,1,2,2,1] [2,2,2,1,0,0,2,2,1,2] [2,2,2,2,2,2,2,2,2,2] := by decide
lemma ltg161 : Gate R3 [2,2,2,1,0,0,2,2,1,2] [0,1,0,1,0,1,0,1,0,1] [2,2,1,2,2,1,2,2,1,2] [2,2,2,1,2,2,2,2,2,2] := by decide
lemma ltg162 : Gate R3 [2,2,1,2,2,1,2,2,1,2] [0,1,0,1] [2,2,1,2,2,1,2,2,1,2] [2,2,2,2] := by decide
lemma ltg163 : Gate R3 [2,1,2,2,1,2,2,1,2,2] [2,2,2,2,2,2,2,2,2,2] [2,1,2,2,1,2,2,1,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg164 : Gate R3 [2,1,2,2,1,2,2,1,2,2] [2,2,2,1,2,2,2,2,2,2] [2,1,2,2,1,2,2,2,1,0] [1,2,1,2,1,2,1,2,1,0] := by decide
lemma ltg165 : Gate R3 [2,1,2,2,1,2,2,2,1,0] [2,2,2,2] [2,1,2,2,1,2,2,1,2,2] [1,2,1,2] := by decide
lemma ltg166 : Gate R3 [0] [1,2,1,2] [1] [1,2,2,1] := by decide
lemma ltg167 : Gate R3 [0,2,1] [2,1,2,2,2,2,2,2,2,2] [2,1,2] [2,1,2,2,2,2,2,2,2,2] := by decide
lemma ltg168 : Gate R3 [2,1,2] [2,2,2,2,2,2,1,0,1,0] [2,1,0] [2,2,2,2,2,2,1,0,1,0] := by decide
lemma ltg169 : Gate R3 [2,1,0] [1,2,1,2,1,2,1,2,1,2] [1,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg170 : Gate R3 [1,2,2] [1,2,1,2,1,2,1,2,2,2] [1,0,2] [1,2,1,2,1,2,1,2,2,2] := by decide
lemma ltg171 : Gate R3 [1,0,2] [2,2,2,2,2,2,2,2,2,2] [1,0,2] [2,2,2,2,2,2,2,2,2,2] := by decide
lemma ltg172 : Gate R3 [1,0,2] [2,1,0,1,0,1,0,1,0,1] [2,2,1] [2,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg173 : Gate R3 [0,2,1,0,0,0,2,1,0,2] [2,1,2,2,2,2,2,2,2,2] [2,1,2,2,1,1,1,2,2,1] [2,2,2,1,0,1,0,1,0,1] := by decide
lemma ltg174 : Gate R3 [2,1,2,2,1,1,1,2,2,1] [2,2,2,2,2,2,2,2,2,2] [2,1,2,2,1,1,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg175 : Gate R3 [1,0,2,1] [2,2,2,1,0,1,0,1,0,1] [2,2,1,2] [2,1,2,2,2,2,2,2,2,2] := by decide
lemma ltg176 : Gate R3 [2,2,1,2] [0,1,0,1,0,1,0,1,0,1] [2,2,1,2] [2,2,2,2,2,2,2,2,2,2] := by decide
lemma ltg177 : Gate R3 [2,1,2,2,1,1,1,2,2,1] [2,2,2,2,2,2,1,0,1,0] [2,1,0,2,1,0,0,0,2,1] [0,1,0,1,0,1,2,1,2,1] := by decide
lemma ltg178 : Gate R3 [2,1,0,2,1,0,0,0,2,1] [1,0,1,0,1,0,1,0,1,0] [2,1,0,2,1,0,0,0,2,1] [2,1,2,1,2,1,2,1,2,1] := by decide
lemma ltg179 : Gate R3 [2,1,0,2,1,0,0,0,2,1] [1,2,1,2,1,2,1,2,1,2] [1,2,2,1,2,2,1,1,1,2] [2,2,2,2,2,2,2,2,2,2] := by decide
lemma ltg180 : Gate R3 [1,2,2,1,2,2,1,1,1,2] [1,2,1,2,1,2,1,2,2,2] [1,0,2,1,0,2,1,2,1,0] [2,2,2,2,2,2,2,2,1,0] := by decide
lemma ltg181 : Gate R3 [2,2,1,2] [0,1,0,1,0,1,2,1,2,1] [0,2,1,0] [2,2,2,2,2,2,1,0,1,0] := by decide
lemma ltg182 : Gate R3 [0,2,1,0] [2,1,2,1,2,1,2,1,2,1] [0,2,1,0] [1,0,1,0,1,0,1,0,1,0] := by decide
lemma ltg183 : Gate R3 [0,2,1,0] [2,2,2,2,2,2,2,2,2,2] [2,1,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg184 : Gate R3 [2,1,2,2] [2,2,2,2,2,2,2,2,1,0] [2,1,0,2] [1,2,1,2,1,2,1,2,2,2] := by decide
lemma ltg185 : Gate R3 [1,0,2,1,0,2,1,2,1,0] [2,2,2,2,2,2,2,2,2,2] [1,0,2,1,0,2,1,0,0,0] [0,0,1,0,1,0,1,0,1,0] := by decide
lemma ltg186 : Gate R3 [1,0,2,1,0,2,1,0,0,0] [2,1,0,1,0,1,0,1,0,1] [2,2,1,2,2,1,2,2,1,1] [1,2,1,0,0,1,0,1,0,1] := by decide
lemma ltg187 : Gate R3 [2,2,1,2,2,1,2,2,1,1] [0,1,0,1,0,1,0,1,0,1] [2,2,1,2,2,1,2,2,1,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg188 : Gate R3 [2,1,0,2] [0,0,1,0,1,0,1,0,1,0] [2,1,0,2] [2,2,2,2,2,2,2,2,2,2] := by decide
lemma ltg189 : Gate R3 [2,1,0,2] [1,2,1,0,0,1,0,1,0,1] [1,2,2,1] [2,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg190 : Gate R3 [1,2,2,1] [0,1,0,1,0,1,0,1,0,1] [1,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg191 : Gate R3 [1,2,1,0,0,2,2,1,2,2] [0,1,0,1,2,1,2,1,2,1] [0,2,1,0,0,0,2,1,0,2] [1,2,1,2,1,2,2,2,2,2] := by decide
lemma ltg192 : Gate R3 [0,2,1,0,0,0,2,1,0,2] [2,1] [0,2,1,0,0,0,2,1,0,2] [2,2] := by decide
lemma ltg193 : Gate R3 [1,2,2,1] [1,2,1,2,1,2,2,2,2,2] [1,0,2,1] [0,1,0,1,0,1,2,1,2,1] := by decide
lemma ltg194 : Gate R3 [1,0,2,1] [2,2] [1,0,2,1] [2,1] := by decide
lemma ltg195 : Gate R3 [1,2,2,1] [1,2,1,2,1,2,1,2,1,2] [1,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg196 : Gate R3 [1,1,2,2,1,2,2,1,2,2] [0,1,0,1,0,1,0,1] [1,1,2,2,1,2,2,1,2,2] [1,2,1,2,1,2,1,2] := by decide
lemma ltg197 : Gate R3 [1,2,2,1] [1,2,1,2,1,2,1,2] [1,2,2,1] [0,1,0,1,0,1,0,1] := by decide
lemma ltg198 : Gate R3 [2,1,2] [2,2,2,2,1,2,2,1,2,1] [0,2,1] [2,2,2,2,1,2,2,1,2,1] := by decide
lemma ltg199 : Gate R3 [0,2,1] [2,2,2,2,2,2,1,0,1,0] [2,1,0] [2,2,2,2,2,2,1,0,1,0] := by decide
lemma ltg200 : Gate R3 [1,0,2] [2,2,2,2,2,1,2,2,1,0] [2,1,0] [2,2,2,2,2,1,2,2,1,0] := by decide
lemma ltg201 : Gate R3 [2,1,0] [1,0,1,2,2,1,0,1,2,2] [2,1,2] [1,0,1,2,2,1,0,1,2,2] := by decide
lemma ltg202 : Gate R3 [2,1,2] [2,2,2,2] [2,1,2] [2,2,2,2] := by decide
lemma ltg203 : Gate R3 [2,1,2,2,1,2,2,1,2,2] [2,2,2,2,1,2,2,1,2,1] [0,2,1,0,2,1,0,2,1,0] [1,2,1,2,2,1,2,2,1,0] := by decide
lemma ltg204 : Gate R3 [0,2,1,0,2,1,0,2,1,0] [2,2,2,2,2,2,1,0,1,0] [2,1,0,2,1,0,2,1,0,2] [1,2,1,2,1,2,2,2,2,2] := by decide
lemma ltg205 : Gate R3 [1] [1,2,1,2,2,1,2,2,1,0] [2] [0,1,0,1,2,2,1,2,2,2] := by decide
lemma ltg206 : Gate R3 [2] [1,2,1,2,1,2,2,2,2,2] [1] [2,1,0,1,0,1,2,1,2,1] := by decide
lemma ltg207 : Gate R3 [1] [2,2,2,2,2,2,2,2,2,2] [1] [2,1,2,1,2,1,2,1,2,1] := by decide
lemma ltg208 : Gate R3 [2,1,2,2,1,2,2,1,2,2] [2,2,2,2,2,1,2,2,1,0] [2,2,1,1,1,2,2,1,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg209 : Gate R3 [2,2,1,1,1,2,2,1,2,2] [1,0,1,0,1,0,1,0,1,0] [2,2,1,1,1,2,2,1,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg210 : Gate R3 [2,2,1,1,1,2,2,1,2,2] [1,0,1,2,2,1,0,1,2,2] [2,1,2,2,1,2,2,2,1,0] [1,2,1,2,1,2,1,2,1,0] := by decide
lemma ltg211 : Gate R3 [2,2,1] [0,1,0,1,2,2,1,2,2,2] [1,0,2] [0,1,0,1,2,2,1,2,2,2] := by decide
lemma ltg212 : Gate R3 [1,0,2] [2,1,0,1,0,1,2,1,2,1] [0,2,1] [2,1,0,1,0,1,2,1,2,1] := by decide
lemma ltg213 : Gate R3 [1,1,2,2,1,2,2,1] [0,1,0,1,2,2,1,2,2,2] [1,0,2,1,0,2,1,0] [0,1,0,1,2,2,2,2,1,0] := by decide
lemma ltg214 : Gate R3 [1,0,2,1,0,2,1,0] [2,2,2,2,2,2,2,2,2,2] [1,0,2,1,0,2,1,0] [1,0,1,0,1,0,1,0,1,0] := by decide
lemma ltg215 : Gate R3 [1,0,2,1,0,2,1,0] [2,1,0,1,0,1,2,1,2,1] [0,2,1,0,2,1,0,2] [1,2,1,2,1,2,2,2,2,2] := by decide
lemma ltg216 : Gate R3 [0,2,1,0,2,1,0,2] [2,1,2,1,2,1,2,1,2,1] [0,2,1,0,2,1,0,2] [2,2,2,2,2,2,2,2,2,2] := by decide
lemma ltg217 : Gate R3 [1,2,1,0,0,2,2,1] [0,1,0,1,0,1,0,1,0,1] [1,2,1,0,0,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg218 : Gate R3 [1,2,1,0,0,2,2,1] [0,1,0,1,0,1,0,1] [1,2,1,0,0,2,2,1] [0,1,0,1,0,1,0,1] := by decide
lemma ltg219 : Gate R3 [2,2,1] [0,1,0,1,2,2,2,2,1,0] [2,1,0] [0,1,0,1,2,2,2,2,1,0] := by decide
lemma ltg220 : Gate R3 [2,1,0] [1,2,1,2,1,2,2,2,2,2] [1,0,2] [1,2,1,2,1,2,2,2,2,2] := by decide
lemma ltg221 : Gate R3 [1,2,1,0,0,2,2,1,2,2] [0,1,0,1,2,2,2,2,1,0] [0,0,0,0,0,2,2,1,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg222 : Gate R3 [0,0,0,0,0,2,2,1,2,2] [1,0,1,0,1,0,1,0,1,0] [0,0,0,0,0,2,2,1,2,2] [1,2,1,2,1,2,1,2,1,2] := by decide
lemma ltg223 : Gate R3 [0,0,0,0,0,2,2,1,2,2] [1,2,1,2,1,2,2,2,2,2] [1,0,2,1,0,2,1,0,2,1] [1,2,1,0,1,2,2,1,2,1] := by decide
lemma ltg224 : Gate R3 [1,2,2,1,2,2,1,2,2,1] [1,2,1,0,1,2,2,1,2,1] [0,0,0,0,2,2,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg225 : Gate R3 [0,0,0,0,2,2,1,2,2,1] [2,1,2,1,2,1,2,1,2,1] [0,0,0,0,2,2,1,2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg226 : Gate R3 [1,0,2,1,0,2,1,0,2,1] [2,1,2,2,1,0] [2,1,0,2,1,0,2,1,0,2] [2,2,1,2,2,2] := by decide
lemma ltg227 : Gate R3 [0,0,0,0,2,2,1,2,2,1] [2,2,1,2,2,2] [1,0,2,2,1,1,1,2,2,1] [0,1,0,1,0,1] := by decide
lemma ltg228 : Gate R3 [1,2,2,1,2,2,1,2,2,1] [1,2,1,2,1,2,1,2] [1,2,2,1,2,2,1,2,2,1] [0,1,0,1,0,1,0,1] := by decide
lemma ltg229 : Gate R3 [2,1,2,2,1,2,2,1,1,1] [2,2,2,2,1,2,2,1,2,1] [0,2,1,0,2,1,0,2,1,0] [0,1,0,1,2,2,2,2,1,0] := by decide
lemma ltg230 : Gate R3 [1,0,0,0,0,0,0,2,2,1] [2,2,2,2,2,1,2,2,1,0] [2,1,0,2,2,1,1,1,1,1] [0,1,0,1,0,0,0,0,0,1] := by decide
lemma ltg231 : Gate R3 [2,1,0,2,2,1,1,1,1,1] [1,0,1,0,1,0,1,0,1,0] [2,1,0,2,2,1,1,1,1,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg232 : Gate R3 [2,1,0,2,2,1,1,1,1,1] [1,0,1,2,2,1,0,1,2,2] [2,1,2,2,1,2,2,1,0,0] [0,1,0,0,1,2,2,1,0,0] := by decide
lemma ltg233 : Gate R3 [2,1,2,2,1,2,2,1,0,0] [2,2] [2,1,2,2,1,2,2,1,1,1] [0,1] := by decide
lemma ltg234 : Gate R3 [2,2,1] [0,1,0,1,0,0,0,0,0,1] [2,2,1] [0,1,0,1,0,1,0,1,0,1] := by decide
lemma ltg235 : Gate R3 [2,2,1] [0,1,0,0,1,2,2,1,0,0] [2,2,1] [0,1,0,1,0,0,1,2,2,1] := by decide
lemma ltg236 : Gate R3 [2,2,1] [0,1] [2,2,1] [0,1] := by decide
lemma ltg237 : Gate R3 [1,2,1,0,0,2,2,1,2,2] [0,1] [1,2,1,0,0,2,2,1,2,2] [1,2] := by decide
lemma ltg238 : Gate R3 [1,1,2,2,1,2,2,1,2,2] [0,1,0,1] [1,1,2,2,1,2,2,1,2,2] [1,2,1,2] := by decide
lemma ltg239 : Gate R3 [1,2,2,1,2,2,1,2,2,1] [1,2,1,2] [1,2,2,1,2,2,1,2,2,1] [0,1,0,1] := by decide

lemma e1 : Gate R3 w021 w21 w021 w21 := by decide
lemma e2 : Gate R3 w221 w2121 w021 w2121 := by decide
lemma e3 : Gate R3 w221 w01 w221 w01 := by decide
lemma e4 : Gate R3 w021 x1 w221 x1 := by decide
lemma e5 : Gate R3 x2 w21 x2 w21 := by decide
lemma e6 : Gate R3 x3 w2121 x2 w2121 := by decide
lemma e7 : Gate R3 x3 w01 x3 w01 := by decide
lemma e8 : Gate R3 x4 x1 x3 x5 :=
  Gate.cast ((ltg0.tape ltg1).stream (ltg2.tape ltg3)) rfl rfl rfl rfl
lemma e9 : Gate R3 x4 w21 x4 w01 := by decide
lemma e10 : Gate R3 w221 x6 w221 x6 := by decide
lemma e11 : Gate R3 w221 (w001221 ++ w01) w221 (w01 ++ w001221) := by decide
lemma e12 : Gate R3 x8 w21 x8 w01 := by decide
lemma e13 : Gate R3 x9 x7 x8 x6 := by decide
lemma e14 : Gate R3 x9 w01 x9 w01 := by decide
lemma e15 : Gate R3 x9 x6 x9 x6 := by decide
lemma e16 : Gate R3 w102 w22 w102 w22 := by decide
lemma e17 : Gate R3 w221 x10 w122 x10 :=
  Gate.cast ((ltg4.tape ltg5).tape (ltg6.tape ltg7)) rfl rfl rfl rfl
lemma e18 : Gate R3 w122 w1222 w102 w1222 := by decide
lemma e19 : Gate R3 w221 x11 w102 x11 :=
  Gate.cast (e17.tape e18) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma e20 : Gate R3 x12 w22 x12 w22 := by decide
lemma e21 : Gate R3 x3 x10 x13 x10 :=
  Gate.cast (((ltg8.tape ltg9).tape (ltg10.tape ltg11)).stream ((ltg12.tape ltg13).tape (ltg14.tape ltg15))) rfl rfl rfl rfl
lemma e22 : Gate R3 x13 w1222 x12 w1222 := by decide
lemma e23 : Gate R3 x3 x11 x12 x11 :=
  Gate.cast (e21.tape e22) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma e24 : Gate R3 x15 w22 x15 w01 := by decide
lemma e25 : Gate R3 x16 x10 x17 x18 :=
  Gate.cast (((ltg16.tape ltg17).tape (ltg18.tape ltg19)).stream ((ltg20.tape ltg20).tape (ltg20.tape ltg21))) rfl rfl rfl rfl
lemma e26 : Gate R3 x17 w1222 x15 w1221 := by decide
lemma e27 : Gate R3 x16 x11 x15 x19 :=
  Gate.cast (e25.tape e26) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma e28 : Gate R3 x16 w01 x16 w01 := by decide
lemma e29 : Gate R3 x20 x14 x16 x6 :=
  Gate.cast (ltg22.stream ltg20) rfl rfl rfl rfl
lemma e30 : Gate R3 x20 w01 x20 w01 := by decide
lemma e31 : Gate R3 x20 x6 x20 x6 :=
  Gate.cast (ltg23.stream ltg20) rfl rfl rfl rfl
lemma e32 : Gate R3 w221 x21 w221 x21 :=
  Gate.cast ((ltg24.tape ltg24).tape (ltg24.tape ltg25)) rfl rfl rfl rfl
lemma e33 : Gate R3 w12100221 w01 w12100221 w01 := by decide
lemma e34 : Gate R3 w11221221 x14 w12100221 x6 := by decide
lemma e35 : Gate R3 w11221221 w01 w11221221 w01 := by decide
lemma e36 : Gate R3 w11221221 x21 w11221221 x21 :=
  Gate.cast ((ltg26.tape ltg26).tape (ltg26.tape ltg27)) rfl rfl rfl rfl
lemma e37 : Gate R3 w11221221 x6 w11221221 x6 := by decide
lemma e38 : Gate R3 x22 w22 x22 w01 := by decide
lemma e39 : Gate R3 x23 x10 x24 x25 :=
  Gate.cast (((ltg28.tape ltg29).tape (ltg30.tape ltg31)).stream ((ltg24.tape ltg24).tape (ltg32.tape ltg33))) rfl rfl rfl rfl
lemma e40 : Gate R3 x24 w1222 x22 w0101 := by decide
lemma e41 : Gate R3 x23 x11 x22 x26 :=
  Gate.cast (e39.tape e40) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma e42 : Gate R3 x23 w01 x23 w01 := by decide
lemma e43 : Gate R3 x27 x14 x23 x6 :=
  Gate.cast (ltg34.stream ltg24) rfl rfl rfl rfl
lemma e44 : Gate R3 x27 w01 x27 w01 := by decide
lemma e45 : Gate R3 x27 x6 x27 x6 :=
  Gate.cast (ltg35.stream ltg24) rfl rfl rfl rfl
lemma e46 : Gate R3 w221 x25 w221 x25 :=
  Gate.cast ((ltg24.tape ltg24).tape (ltg24.tape ltg24)) rfl rfl rfl rfl
lemma e47 : Gate R3 w221 w0101 w221 w0101 := by decide
lemma e48 : Gate R3 w221 x26 w221 x26 :=
  Gate.cast (e46.tape e47) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma e49 : Gate R3 w11221221 x25 w11221221 x25 :=
  Gate.cast ((ltg26.tape ltg26).tape (ltg26.tape ltg26)) rfl rfl rfl rfl
lemma e50 : Gate R3 w11221221 w0101 w11221221 w0101 := by decide
lemma e51 : Gate R3 w11221221 x26 w11221221 x26 :=
  Gate.cast (e49.tape e50) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma e52 : Gate R3 w210 x28 w021 x28 :=
  Gate.cast ((ltg36.tape ltg37).tape (ltg38.tape ltg37)) rfl rfl rfl rfl
lemma e53 : Gate R3 w021 x29 w021 x29 :=
  Gate.cast ((ltg39.tape ltg40).tape (ltg41.tape ltg42)) rfl rfl rfl rfl
lemma e54 : Gate R3 w021 x30 w210 x30 :=
  Gate.cast ((ltg43.tape ltg44).tape (ltg45.tape ltg46)) rfl rfl rfl rfl
lemma e55 : Gate R3 w210 x31 w102 x31 := by decide
lemma e56 : Gate R3 w210 x32 w102 x32 :=
  Gate.cast (e52.tape (e53.tape (e54.tape e55))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma e57 : Gate R3 w210 w10 w210 w10 := by decide
lemma e58 : Gate R3 w221 x33 w210 x33 := by decide
lemma e59 : Gate R3 w102 x34 w221 x34 := by decide
lemma e60 : Gate R3 x35 w22 x35 w01 := by decide
lemma e61 : Gate R3 x36 x28 x37 x38 :=
  Gate.cast (((ltg47.tape ltg48).tape (ltg49.tape ltg50)).stream (((ltg51.tape ltg52).tape (ltg53.tape ltg54)).stream ((ltg55.tape ltg56).tape (ltg57.tape ltg58)))) rfl rfl rfl rfl
lemma e62 : Gate R3 x37 x29 x39 x25 :=
  Gate.cast (((ltg59.tape ltg60).tape (ltg61.tape ltg62)).stream (((ltg63.tape ltg64).tape (ltg65.tape ltg66)).stream ((ltg58.tape ltg58).tape (ltg58.tape ltg58)))) rfl rfl rfl rfl
lemma e63 : Gate R3 x39 x30 x40 x25 :=
  Gate.cast (((ltg67.tape ltg68).tape (ltg69.tape ltg70)).stream (((ltg71.tape ltg72).tape (ltg73.tape ltg74)).stream ((ltg58.tape ltg75).tape (ltg76.tape ltg77)))) rfl rfl rfl rfl
lemma e64 : Gate R3 x40 x31 x35 x41 :=
  Gate.cast ((ltg78.tape (ltg52.tape ltg79)).stream ((ltg80.tape (ltg81.tape ltg82)).stream (ltg83.tape (ltg84.tape ltg85)))) rfl rfl rfl rfl
lemma e65 : Gate R3 x36 x32 x35 x42 :=
  Gate.cast (e61.tape (e62.tape (e63.tape e64))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma e66 : Gate R3 x36 w10 x36 w22 := by decide
lemma e67 : Gate R3 x43 x33 x36 x44 :=
  Gate.cast ((ltg86.tape ltg87).stream ((ltg88.tape ltg89).stream (ltg90.tape ltg91))) rfl rfl rfl rfl
lemma e68 : Gate R3 x43 w01 x43 w01 := by decide
lemma e69 : Gate R3 x45 x34 x43 x6 :=
  Gate.cast (ltg92.stream (ltg54.stream ltg58)) rfl rfl rfl rfl
lemma e70 : Gate R3 w212 x38 w221 x38 :=
  Gate.cast ((ltg93.tape ltg94).tape (ltg95.tape ltg24)) rfl rfl rfl rfl
lemma e71 : Gate R3 w221 x46 w221 x46 := by decide
lemma e72 : Gate R3 w212 x47 w221 x47 :=
  Gate.cast (e70.tape (e46.tape (e46.tape e71))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma e73 : Gate R3 w212 w22 w212 w22 := by decide
lemma e74 : Gate R3 w221 x44 w212 x44 := by decide
lemma e75 : Gate R3 x48 w01 x48 w01 := by decide
lemma e76 : Gate R3 x49 x14 x48 x6 :=
  Gate.cast (ltg96.stream ltg97) rfl rfl rfl rfl
lemma e77 : Gate R3 x49 w01 x49 w01 := by decide
lemma e78 : Gate R3 x50 x38 x49 x25 :=
  Gate.cast (((ltg98.tape ltg99).tape (ltg100.tape ltg101)).stream ((ltg54.tape ltg54).tape (ltg102.tape ltg103))) rfl rfl rfl rfl
lemma e79 : Gate R3 x49 x25 x49 x25 :=
  Gate.cast (((ltg101.tape ltg101).tape (ltg101.tape ltg101)).stream ((ltg103.tape ltg103).tape (ltg103.tape ltg103))) rfl rfl rfl rfl
lemma e80 : Gate R3 x49 x46 x49 x46 :=
  Gate.cast ((ltg101.tape (ltg101.tape ltg104)).stream (ltg103.tape (ltg103.tape ltg105))) rfl rfl rfl rfl
lemma e81 : Gate R3 x50 x47 x49 x51 :=
  Gate.cast (e78.tape (e79.tape (e79.tape e80))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma e82 : Gate R3 x50 w22 x50 w01 := by decide
lemma e83 : Gate R3 x52 x44 x50 x53 :=
  Gate.cast ((ltg16.tape ltg106).stream (ltg54.tape ltg107)) rfl rfl rfl rfl
lemma e84 : Gate R3 x52 w01 x52 w01 := by decide
lemma e85 : Gate R3 x52 x6 x52 x6 :=
  Gate.cast (ltg108.stream ltg54) rfl rfl rfl rfl
lemma e86 : Gate R3 w221 x51 w221 x51 :=
  Gate.cast (e46.tape (e46.tape (e46.tape e71))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma e87 : Gate R3 w221 x53 w221 x53 := by decide
lemma e88 : Gate R3 w11221 w01 w11221 w01 := by decide
lemma e89 : Gate R3 w11221 x6 w11221 x6 := by decide
lemma e90 : Gate R3 w11221 x25 w11221 x25 :=
  Gate.cast ((ltg109.tape ltg109).tape (ltg109.tape ltg109)) rfl rfl rfl rfl
lemma e91 : Gate R3 w11221 x46 w11221 x46 :=
  Gate.cast (ltg109.tape (ltg109.tape ltg110)) rfl rfl rfl rfl
lemma e92 : Gate R3 w11221 x51 w11221 x51 :=
  Gate.cast (e90.tape (e90.tape (e90.tape e91))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma e93 : Gate R3 w11221 x53 w11221 x53 := by decide
lemma e94 : Gate R3 w102 x54 w221 x54 := by decide
lemma e95 : Gate R3 x55 w22 x55 w01 := by decide
lemma e96 : Gate R3 x56 x28 x57 x58 :=
  Gate.cast ((((ltg111.tape ltg112).tape (ltg113.tape ltg52)).stream ((ltg114.tape ltg115).tape (ltg116.tape ltg117))).stream (((ltg118.tape ltg54).tape (ltg54.tape ltg54)).stream ((ltg119.tape ltg120).tape (ltg120.tape ltg120)))) rfl rfl rfl rfl
lemma e97 : Gate R3 x57 x29 x59 x60 :=
  Gate.cast ((((ltg121.tape ltg122).tape (ltg123.tape ltg124)).stream ((ltg125.tape ltg126).tape (ltg127.tape ltg128))).stream (((ltg129.tape ltg130).tape (ltg131.tape ltg132)).stream ((ltg133.tape ltg134).tape (ltg135.tape ltg136)))) rfl rfl rfl rfl
lemma e98 : Gate R3 x59 x30 x61 x62 :=
  Gate.cast ((((ltg67.tape ltg68).tape (ltg69.tape ltg70)).stream ((ltg137.tape ltg138).tape (ltg139.tape ltg140))).stream (((ltg67.tape ltg141).tape (ltg142.tape ltg143)).stream ((ltg144.tape ltg145).tape (ltg20.tape ltg20)))) rfl rfl rfl rfl
lemma e99 : Gate R3 x61 x31 x55 x63 :=
  Gate.cast (((ltg78.tape (ltg52.tape ltg79)).stream (ltg80.tape (ltg81.tape ltg82))).stream ((ltg146.tape (ltg147.tape ltg148)).stream (ltg20.tape (ltg20.tape ltg20)))) rfl rfl rfl rfl
lemma e100 : Gate R3 x56 x32 x55 x64 :=
  Gate.cast (e96.tape (e97.tape (e98.tape e99))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma e101 : Gate R3 x56 w10 x56 w21 := by decide
lemma e102 : Gate R3 x65 x33 x56 x66 :=
  Gate.cast (((ltg149.tape ltg150).stream (ltg151.tape ltg152)).stream ((ltg153.tape ltg154).stream (ltg155.tape ltg156))) rfl rfl rfl rfl
lemma e103 : Gate R3 x65 w01 x65 w01 := by decide
lemma e104 : Gate R3 x67 x54 x65 x68 :=
  Gate.cast (((ltg157.tape (ltg158.tape ltg159)).stream (ltg160.tape (ltg161.tape ltg162))).stream ((ltg163.tape (ltg164.tape ltg165)).stream (ltg20.tape (ltg21.tape ltg166)))) rfl rfl rfl rfl
lemma e105 : Gate R3 w021 x58 w212 x58 :=
  Gate.cast ((ltg167.tape ltg93).tape (ltg93.tape ltg93)) rfl rfl rfl rfl
lemma e106 : Gate R3 w212 x60 w102 x60 :=
  Gate.cast ((ltg168.tape ltg40).tape (ltg169.tape ltg170)) rfl rfl rfl rfl
lemma e107 : Gate R3 w102 x62 w221 x62 :=
  Gate.cast ((ltg171.tape ltg172).tape (ltg24.tape ltg24)) rfl rfl rfl rfl
lemma e108 : Gate R3 w221 x63 w221 x63 := by decide
lemma e109 : Gate R3 w021 x64 w221 x64 :=
  Gate.cast (e105.tape (e106.tape (e107.tape e108))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma e110 : Gate R3 w221 x66 w021 x66 := by decide
lemma e111 : Gate R3 w221 x69 w221 x69 := by decide
lemma e112 : Gate R3 x70 w01 x70 w01 := by decide
lemma e113 : Gate R3 x71 x58 x72 x58 :=
  Gate.cast (((ltg173.tape ltg174).tape (ltg174.tape ltg174)).stream ((ltg175.tape ltg176).tape (ltg176.tape ltg176))) rfl rfl rfl rfl
lemma e114 : Gate R3 x72 x60 x73 x60 :=
  Gate.cast (((ltg177.tape ltg178).tape (ltg179.tape ltg180)).stream ((ltg181.tape ltg182).tape (ltg183.tape ltg184))) rfl rfl rfl rfl
lemma e115 : Gate R3 x73 x62 x70 x62 :=
  Gate.cast (((ltg185.tape ltg186).tape (ltg187.tape ltg187)).stream ((ltg188.tape ltg189).tape (ltg190.tape ltg190))) rfl rfl rfl rfl
lemma e116 : Gate R3 x70 x63 x70 x63 :=
  Gate.cast ((ltg187.tape (ltg187.tape ltg187)).stream (ltg190.tape (ltg190.tape ltg190))) rfl rfl rfl rfl
lemma e117 : Gate R3 x71 x64 x70 x64 :=
  Gate.cast (e113.tape (e114.tape (e115.tape e116))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma e118 : Gate R3 x71 w21 x71 w21 := by decide
lemma e119 : Gate R3 x74 x66 x71 x75 :=
  Gate.cast ((ltg191.tape ltg192).stream (ltg193.tape ltg194)) rfl rfl rfl rfl
lemma e120 : Gate R3 x74 w01 x74 w01 := by decide
lemma e121 : Gate R3 x76 x14 x74 x6 :=
  Gate.cast (ltg22.stream ltg195) rfl rfl rfl rfl
lemma e122 : Gate R3 x76 w01 x76 w01 := by decide
lemma e123 : Gate R3 x76 x69 x76 x69 :=
  Gate.cast ((ltg23.tape ltg196).stream (ltg195.tape ltg197)) rfl rfl rfl rfl
lemma e124 : Gate R3 w221 x75 w021 x75 := by decide
lemma e125 : Gate R3 w212 x77 w210 x77 :=
  Gate.cast ((ltg198.tape ltg43).tape (ltg199.tape ltg40)) rfl rfl rfl rfl
lemma e126 : Gate R3 w210 w122121 w021 w122121 := by decide
lemma e127 : Gate R3 w212 x78 w021 x78 :=
  Gate.cast (e125.tape e126) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma e128 : Gate R3 w102 x79 w212 x79 :=
  Gate.cast ((ltg200.tape ltg40).tape (ltg201.tape ltg202)) rfl rfl rfl rfl
lemma e129 : Gate R3 x80 w21 x80 w22 := by decide
lemma e130 : Gate R3 x81 x77 x82 x83 :=
  Gate.cast (((ltg203.tape ltg67).tape (ltg204.tape ltg122)).stream ((ltg205.tape ltg144).tape (ltg206.tape ltg207))) rfl rfl rfl rfl
lemma e131 : Gate R3 x82 w122121 x80 w221222 := by decide
lemma e132 : Gate R3 x81 x78 x80 x84 :=
  Gate.cast (e130.tape e131) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma e133 : Gate R3 x81 w22 x81 w01 := by decide
lemma e134 : Gate R3 x81 x79 x81 x85 :=
  Gate.cast (((ltg208.tape ltg209).tape (ltg210.tape ltg165)).stream ((ltg20.tape ltg20).tape (ltg21.tape ltg166))) rfl rfl rfl rfl
lemma e135 : Gate R3 w221 x83 w021 x83 :=
  Gate.cast ((ltg211.tape ltg171).tape (ltg212.tape ltg43)) rfl rfl rfl rfl
lemma e136 : Gate R3 w021 w221222 w102 w221222 := by decide
lemma e137 : Gate R3 w221 x84 w102 x84 :=
  Gate.cast (e135.tape e136) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma e138 : Gate R3 w221 x86 w221 x86 := by decide
lemma e139 : Gate R3 w10210210 w22 w10210210 w10 := by decide
lemma e140 : Gate R3 w11221221 x83 w02102102 x87 :=
  Gate.cast ((ltg213.tape ltg214).tape (ltg215.tape ltg216)) rfl rfl rfl rfl
lemma e141 : Gate R3 w02102102 w221222 w10210210 w212210 := by decide
lemma e142 : Gate R3 w11221221 x84 w10210210 x88 :=
  Gate.cast (e140.tape e141) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma e143 : Gate R3 w12100221 w00122101 w11221221 w01001221 := by decide
lemma e144 : Gate R3 w12100221 x86 w12100221 x86 :=
  Gate.cast (ltg217.tape (ltg217.tape ltg218)) rfl rfl rfl rfl
lemma e145 : Gate R3 w221 x87 w102 x87 :=
  Gate.cast ((ltg219.tape ltg40).tape (ltg220.tape ltg171)) rfl rfl rfl rfl
lemma e146 : Gate R3 w102 w212210 w210 w212210 := by decide
lemma e147 : Gate R3 w221 x88 w210 x88 :=
  Gate.cast (e145.tape e146) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma e148 : Gate R3 x89 w10 x89 w01 := by decide
lemma e149 : Gate R3 x52 x87 x90 x25 :=
  Gate.cast (((ltg221.tape ltg222).tape (ltg223.tape ltg130)).stream ((ltg54.tape ltg54).tape (ltg224.tape ltg225))) rfl rfl rfl rfl
lemma e150 : Gate R3 x90 w212210 x89 w010101 :=
  Gate.cast (ltg226.stream ltg227) rfl rfl rfl rfl
lemma e151 : Gate R3 x52 x88 x89 x91 :=
  Gate.cast (e149.tape e150) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma e152 : Gate R3 x92 x14 x52 x6 :=
  Gate.cast (ltg22.stream ltg54) rfl rfl rfl rfl
lemma e153 : Gate R3 x92 w01 x92 w01 := by decide
lemma e154 : Gate R3 x92 x86 x92 x86 :=
  Gate.cast ((ltg23.tape (ltg23.tape ltg196)).stream (ltg54.tape (ltg54.tape ltg228))) rfl rfl rfl rfl
lemma e155 : Gate R3 w221 w010101 w221 w010101 := by decide
lemma e156 : Gate R3 w221 x91 w221 x91 :=
  Gate.cast (e46.tape e155) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma e157 : Gate R3 w102 x93 w212 x93 := by decide
lemma e158 : Gate R3 x94 w21 x94 w10 := by decide
lemma e159 : Gate R3 x95 x77 x96 x87 :=
  Gate.cast (((ltg229.tape ltg67).tape (ltg204.tape ltg122)).stream ((ltg219.tape ltg40).tape (ltg220.tape ltg171))) rfl rfl rfl rfl
lemma e160 : Gate R3 x96 w122121 x94 w212210 := by decide
lemma e161 : Gate R3 x95 x78 x94 x88 :=
  Gate.cast (e159.tape e160) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma e162 : Gate R3 x95 w22 x95 w01 := by decide
lemma e163 : Gate R3 x97 x93 x95 x98 :=
  Gate.cast (((ltg230.tape ltg231).tape (ltg232.tape ltg233)).stream ((ltg234.tape ltg24).tape (ltg235.tape ltg236))) rfl rfl rfl rfl
lemma e164 : Gate R3 w221 (w00122101 ++ w01) w221 (w01 ++ w00122101) := by decide
lemma e165 : Gate R3 x92 x100 x52 x53 :=
  Gate.cast ((ltg22.tape ltg237).stream (ltg54.tape ltg107)) rfl rfl rfl rfl
lemma e166 : Gate R3 x92 x46 x92 x46 :=
  Gate.cast ((ltg23.tape (ltg23.tape ltg238)).stream (ltg54.tape (ltg54.tape ltg239))) rfl rfl rfl rfl

theorem gline (s0 g s1 i r : ℕ) :
    Gate R3 (rp i w021 ++ (x4 ++ (rp g w221 ++ (x9 ++ rp r w221))))
      (rp s0 w21 ++ (x1 ++ (rp g w01 ++ (w2121 ++ (rp s1 w21 ++ [])))))
      (rp i w021 ++ (x2 ++ (rp g w021 ++ (x8 ++ rp r w221))))
      (rp s0 w01 ++ (x6 ++ (rp g w01 ++ (x6 ++ (rp s1 w01 ++ []))))) := by
  have hh1 : Gate R3 (rp i w021) (rp s0 w21 ++ (x1 ++ (rp g w01 ++ (w2121 ++ (rp s1 w21 ++ []))))) (rp i w021) (rp s0 w21 ++ (x1 ++ (rp g w01 ++ (w2121 ++ (rp s1 w21 ++ []))))) :=
    (stR e1 (stT e4 (stR e3 (stT e2 (stR e1 (gate_nil_tape _ _))))))
  have hh2 : Gate R3 (x4) (rp s0 w21 ++ (x1 ++ (rp g w01 ++ (w2121 ++ (rp s1 w21 ++ []))))) (x2) (rp s0 w01 ++ (x5 ++ (rp g w01 ++ (w2121 ++ (rp s1 w21 ++ []))))) :=
    (stW e9 (e8.tape (stW e7 (e6.tape (stW e5 (gate_nil_tape _ _))))))
  have hh3 : Gate R3 (rp g w221) (rp s0 w01 ++ (x5 ++ (rp g w01 ++ (w2121 ++ (rp s1 w21 ++ []))))) (rp g w021) (rp s0 w01 ++ (x6 ++ (rp g w01 ++ (x7 ++ (rp s1 w21 ++ []))))) :=
    (stR e3 (stS0 e10 e11 e3 e2 rfl rfl (stR e1 (gate_nil_tape _ _))))
  have hh4 : Gate R3 (x9) (rp s0 w01 ++ (x6 ++ (rp g w01 ++ (x7 ++ (rp s1 w21 ++ []))))) (x8) (rp s0 w01 ++ (x6 ++ (rp g w01 ++ (x6 ++ (rp s1 w01 ++ []))))) :=
    (stW e14 (e15.tape (stW e14 (e13.tape (stW e12 (gate_nil_tape _ _))))))
  have hh5 : Gate R3 (rp r w221) (rp s0 w01 ++ (x6 ++ (rp g w01 ++ (x6 ++ (rp s1 w01 ++ []))))) (rp r w221) (rp s0 w01 ++ (x6 ++ (rp g w01 ++ (x6 ++ (rp s1 w01 ++ []))))) :=
    (stR e3 (stT e10 (stR e3 (stT e10 (stR e3 (gate_nil_tape _ _))))))
  exact hh1.stream (hh2.stream (hh3.stream (hh4.stream hh5)))

theorem gS0 (s0 l g0 p g1 i q r : ℕ) :
    Gate R3 (rp i w021 ++ (x4 ++ (rp l w221 ++ (x20 ++ (rp p w221 ++ (w11221221 ++ (rp q w221 ++ (w11221221 ++ rp r w221))))))))
      (rp s0 w21 ++ (x1 ++ (rp (l + (2 + g0)) w01 ++ (x11 ++ (rp (p + (2 + g1)) w22 ++ [])))))
      (rp i w102 ++ (x12 ++ (rp l w102 ++ (x15 ++ (rp p w221 ++ (w12100221 ++ (rp q w221 ++ (w11221221 ++ rp r w221))))))))
      (rp s0 w01 ++ (x6 ++ (rp l w01 ++ (x6 ++ (rp g0 w01 ++ (x21 ++ (rp p w01 ++ (x6 ++ (rp g1 w01 ++ []))))))))) := by
  have hh1 : Gate R3 (rp i w021) (rp s0 w21 ++ (x1 ++ (rp (l + (2 + g0)) w01 ++ (x11 ++ (rp (p + (2 + g1)) w22 ++ []))))) (rp i w102) (rp s0 w21 ++ (x1 ++ (rp (l + (2 + g0)) w01 ++ (x11 ++ (rp (p + (2 + g1)) w22 ++ []))))) :=
    (stR e1 (stT e4 (stR e3 (stT e19 (stR e16 (gate_nil_tape _ _))))))
  have hh2 : Gate R3 (x4) (rp s0 w21 ++ (x1 ++ (rp (l + (2 + g0)) w01 ++ (x11 ++ (rp (p + (2 + g1)) w22 ++ []))))) (x12) (rp s0 w01 ++ (x5 ++ (rp (l + (2 + g0)) w01 ++ (x11 ++ (rp (p + (2 + g1)) w22 ++ []))))) :=
    (stW e9 (e8.tape (stW e7 (e23.tape (stW e20 (gate_nil_tape _ _))))))
  have hh3 : Gate R3 (rp l w221) (rp s0 w01 ++ (x5 ++ (rp (l + (2 + g0)) w01 ++ (x11 ++ (rp (p + (2 + g1)) w22 ++ []))))) (rp l w102) (rp s0 w01 ++ (x6 ++ (rp l w01 ++ (x14 ++ (rp g0 w01 ++ (x11 ++ (rp (p + (2 + g1)) w22 ++ []))))))) :=
    (stR e3 (stS e10 e11 e3 rfl rfl (stR e3 (stT e19 (stR e16 (gate_nil_tape _ _))))))
  have hh4 : Gate R3 (x20) (rp s0 w01 ++ (x6 ++ (rp l w01 ++ (x14 ++ (rp g0 w01 ++ (x11 ++ (rp (p + (2 + g1)) w22 ++ []))))))) (x15) (rp s0 w01 ++ (x6 ++ (rp l w01 ++ (x6 ++ (rp g0 w01 ++ (x19 ++ (rp (p + (2 + g1)) w01 ++ []))))))) :=
    (stW e30 (e31.tape (stW e30 (e29.tape (stW e28 (e27.tape (stW e24 (gate_nil_tape _ _))))))))
  have hh5 : Gate R3 (rp p w221) (rp s0 w01 ++ (x6 ++ (rp l w01 ++ (x6 ++ (rp g0 w01 ++ (x19 ++ (rp (p + (2 + g1)) w01 ++ []))))))) (rp p w221) (rp s0 w01 ++ (x6 ++ (rp l w01 ++ (x6 ++ (rp g0 w01 ++ (x21 ++ (rp p w01 ++ (x14 ++ (rp g1 w01 ++ []))))))))) :=
    (stR e3 (stT e10 (stR e3 (stT e10 (stR e3 (stS e32 e11 e3 rfl rfl (stR e3 (gate_nil_tape _ _))))))))
  have hh6 : Gate R3 (w11221221) (rp s0 w01 ++ (x6 ++ (rp l w01 ++ (x6 ++ (rp g0 w01 ++ (x21 ++ (rp p w01 ++ (x14 ++ (rp g1 w01 ++ []))))))))) (w12100221) (rp s0 w01 ++ (x6 ++ (rp l w01 ++ (x6 ++ (rp g0 w01 ++ (x21 ++ (rp p w01 ++ (x6 ++ (rp g1 w01 ++ []))))))))) :=
    (stW e35 (e37.tape (stW e35 (e37.tape (stW e35 (e36.tape (stW e35 (e34.tape (stW e33 (gate_nil_tape _ _))))))))))
  have hh7 : Gate R3 (rp q w221) (rp s0 w01 ++ (x6 ++ (rp l w01 ++ (x6 ++ (rp g0 w01 ++ (x21 ++ (rp p w01 ++ (x6 ++ (rp g1 w01 ++ []))))))))) (rp q w221) (rp s0 w01 ++ (x6 ++ (rp l w01 ++ (x6 ++ (rp g0 w01 ++ (x21 ++ (rp p w01 ++ (x6 ++ (rp g1 w01 ++ []))))))))) :=
    (stR e3 (stT e10 (stR e3 (stT e10 (stR e3 (stT e32 (stR e3 (stT e10 (stR e3 (gate_nil_tape _ _))))))))))
  have hh8 : Gate R3 (w11221221) (rp s0 w01 ++ (x6 ++ (rp l w01 ++ (x6 ++ (rp g0 w01 ++ (x21 ++ (rp p w01 ++ (x6 ++ (rp g1 w01 ++ []))))))))) (w11221221) (rp s0 w01 ++ (x6 ++ (rp l w01 ++ (x6 ++ (rp g0 w01 ++ (x21 ++ (rp p w01 ++ (x6 ++ (rp g1 w01 ++ []))))))))) :=
    (stW e35 (e37.tape (stW e35 (e37.tape (stW e35 (e36.tape (stW e35 (e37.tape (stW e35 (gate_nil_tape _ _))))))))))
  have hh9 : Gate R3 (rp r w221) (rp s0 w01 ++ (x6 ++ (rp l w01 ++ (x6 ++ (rp g0 w01 ++ (x21 ++ (rp p w01 ++ (x6 ++ (rp g1 w01 ++ []))))))))) (rp r w221) (rp s0 w01 ++ (x6 ++ (rp l w01 ++ (x6 ++ (rp g0 w01 ++ (x21 ++ (rp p w01 ++ (x6 ++ (rp g1 w01 ++ []))))))))) :=
    (stR e3 (stT e10 (stR e3 (stT e10 (stR e3 (stT e32 (stR e3 (stT e10 (stR e3 (gate_nil_tape _ _))))))))))
  exact hh1.stream (hh2.stream (hh3.stream (hh4.stream (hh5.stream (hh6.stream (hh7.stream (hh8.stream hh9)))))))

theorem gS1 (s0 l g0 g1 i q r : ℕ) :
    Gate R3 (rp i w021 ++ (x4 ++ (rp l w221 ++ (x27 ++ (rp q w221 ++ (w11221221 ++ rp r w221))))))
      (rp s0 w21 ++ (x1 ++ (rp (l + (2 + g0)) w01 ++ (x11 ++ (rp g1 w22 ++ [])))))
      (rp i w102 ++ (x12 ++ (rp l w102 ++ (x22 ++ (rp q w221 ++ (w11221221 ++ rp r w221))))))
      (rp s0 w01 ++ (x6 ++ (rp l w01 ++ (x6 ++ (rp g0 w01 ++ (x26 ++ (rp g1 w01 ++ []))))))) := by
  have hh1 : Gate R3 (rp i w021) (rp s0 w21 ++ (x1 ++ (rp (l + (2 + g0)) w01 ++ (x11 ++ (rp g1 w22 ++ []))))) (rp i w102) (rp s0 w21 ++ (x1 ++ (rp (l + (2 + g0)) w01 ++ (x11 ++ (rp g1 w22 ++ []))))) :=
    (stR e1 (stT e4 (stR e3 (stT e19 (stR e16 (gate_nil_tape _ _))))))
  have hh2 : Gate R3 (x4) (rp s0 w21 ++ (x1 ++ (rp (l + (2 + g0)) w01 ++ (x11 ++ (rp g1 w22 ++ []))))) (x12) (rp s0 w01 ++ (x5 ++ (rp (l + (2 + g0)) w01 ++ (x11 ++ (rp g1 w22 ++ []))))) :=
    (stW e9 (e8.tape (stW e7 (e23.tape (stW e20 (gate_nil_tape _ _))))))
  have hh3 : Gate R3 (rp l w221) (rp s0 w01 ++ (x5 ++ (rp (l + (2 + g0)) w01 ++ (x11 ++ (rp g1 w22 ++ []))))) (rp l w102) (rp s0 w01 ++ (x6 ++ (rp l w01 ++ (x14 ++ (rp g0 w01 ++ (x11 ++ (rp g1 w22 ++ []))))))) :=
    (stR e3 (stS e10 e11 e3 rfl rfl (stR e3 (stT e19 (stR e16 (gate_nil_tape _ _))))))
  have hh4 : Gate R3 (x27) (rp s0 w01 ++ (x6 ++ (rp l w01 ++ (x14 ++ (rp g0 w01 ++ (x11 ++ (rp g1 w22 ++ []))))))) (x22) (rp s0 w01 ++ (x6 ++ (rp l w01 ++ (x6 ++ (rp g0 w01 ++ (x26 ++ (rp g1 w01 ++ []))))))) :=
    (stW e44 (e45.tape (stW e44 (e43.tape (stW e42 (e41.tape (stW e38 (gate_nil_tape _ _))))))))
  have hh5 : Gate R3 (rp q w221) (rp s0 w01 ++ (x6 ++ (rp l w01 ++ (x6 ++ (rp g0 w01 ++ (x26 ++ (rp g1 w01 ++ []))))))) (rp q w221) (rp s0 w01 ++ (x6 ++ (rp l w01 ++ (x6 ++ (rp g0 w01 ++ (x26 ++ (rp g1 w01 ++ []))))))) :=
    (stR e3 (stT e10 (stR e3 (stT e10 (stR e3 (stT e48 (stR e3 (gate_nil_tape _ _))))))))
  have hh6 : Gate R3 (w11221221) (rp s0 w01 ++ (x6 ++ (rp l w01 ++ (x6 ++ (rp g0 w01 ++ (x26 ++ (rp g1 w01 ++ []))))))) (w11221221) (rp s0 w01 ++ (x6 ++ (rp l w01 ++ (x6 ++ (rp g0 w01 ++ (x26 ++ (rp g1 w01 ++ []))))))) :=
    (stW e35 (e37.tape (stW e35 (e37.tape (stW e35 (e51.tape (stW e35 (gate_nil_tape _ _))))))))
  have hh7 : Gate R3 (rp r w221) (rp s0 w01 ++ (x6 ++ (rp l w01 ++ (x6 ++ (rp g0 w01 ++ (x26 ++ (rp g1 w01 ++ []))))))) (rp r w221) (rp s0 w01 ++ (x6 ++ (rp l w01 ++ (x6 ++ (rp g0 w01 ++ (x26 ++ (rp g1 w01 ++ []))))))) :=
    (stR e3 (stT e10 (stR e3 (stT e10 (stR e3 (stT e48 (stR e3 (gate_nil_tape _ _))))))))
  exact hh1.stream (hh2.stream (hh3.stream (hh4.stream (hh5.stream (hh6.stream hh7)))))

theorem gL0 (g2 g p g1 A q r : ℕ) :
    Gate R3 (rp A w102 ++ (x45 ++ (rp p w221 ++ (x52 ++ (rp q w221 ++ (w11221 ++ rp r w221))))))
      (x34 ++ (rp g2 w01 ++ (x33 ++ (rp g w10 ++ (x32 ++ (rp (p + (2 + g1)) w22 ++ []))))))
      (rp A w102 ++ (x35 ++ (rp p w221 ++ (x48 ++ (rp q w221 ++ (w11221 ++ rp r w221))))))
      (x6 ++ (rp g2 w01 ++ (x53 ++ (rp g w01 ++ (x51 ++ (rp p w01 ++ (x6 ++ (rp g1 w01 ++ [])))))))) := by
  have hh1 : Gate R3 (rp A w102) (x34 ++ (rp g2 w01 ++ (x33 ++ (rp g w10 ++ (x32 ++ (rp (p + (2 + g1)) w22 ++ [])))))) (rp A w102) (x34 ++ (rp g2 w01 ++ (x33 ++ (rp g w10 ++ (x32 ++ (rp (p + (2 + g1)) w22 ++ [])))))) :=
    (stT e59 (stR e3 (stT e58 (stR e57 (stT e56 (stR e16 (gate_nil_tape _ _)))))))
  have hh2 : Gate R3 (x45) (x34 ++ (rp g2 w01 ++ (x33 ++ (rp g w10 ++ (x32 ++ (rp (p + (2 + g1)) w22 ++ [])))))) (x35) (x6 ++ (rp g2 w01 ++ (x44 ++ (rp g w22 ++ (x42 ++ (rp (p + (2 + g1)) w01 ++ [])))))) :=
    (e69.tape (stW e68 (e67.tape (stW e66 (e65.tape (stW e60 (gate_nil_tape _ _)))))))
  have hh3 : Gate R3 (rp p w221) (x6 ++ (rp g2 w01 ++ (x44 ++ (rp g w22 ++ (x42 ++ (rp (p + (2 + g1)) w01 ++ [])))))) (rp p w221) (x6 ++ (rp g2 w01 ++ (x44 ++ (rp g w22 ++ (x47 ++ (rp p w01 ++ (x14 ++ (rp g1 w01 ++ [])))))))) :=
    (stT e10 (stR e3 (stT e74 (stR e73 (stS e72 e11 e3 rfl rfl (stR e3 (gate_nil_tape _ _)))))))
  have hh4 : Gate R3 (x52) (x6 ++ (rp g2 w01 ++ (x44 ++ (rp g w22 ++ (x47 ++ (rp p w01 ++ (x14 ++ (rp g1 w01 ++ [])))))))) (x48) (x6 ++ (rp g2 w01 ++ (x53 ++ (rp g w01 ++ (x51 ++ (rp p w01 ++ (x6 ++ (rp g1 w01 ++ [])))))))) :=
    (e85.tape (stW e84 (e83.tape (stW e82 (e81.tape (stW e77 (e76.tape (stW e75 (gate_nil_tape _ _)))))))))
  have hh5 : Gate R3 (rp q w221) (x6 ++ (rp g2 w01 ++ (x53 ++ (rp g w01 ++ (x51 ++ (rp p w01 ++ (x6 ++ (rp g1 w01 ++ [])))))))) (rp q w221) (x6 ++ (rp g2 w01 ++ (x53 ++ (rp g w01 ++ (x51 ++ (rp p w01 ++ (x6 ++ (rp g1 w01 ++ [])))))))) :=
    (stT e10 (stR e3 (stT e87 (stR e3 (stT e86 (stR e3 (stT e10 (stR e3 (gate_nil_tape _ _)))))))))
  have hh6 : Gate R3 (w11221) (x6 ++ (rp g2 w01 ++ (x53 ++ (rp g w01 ++ (x51 ++ (rp p w01 ++ (x6 ++ (rp g1 w01 ++ [])))))))) (w11221) (x6 ++ (rp g2 w01 ++ (x53 ++ (rp g w01 ++ (x51 ++ (rp p w01 ++ (x6 ++ (rp g1 w01 ++ [])))))))) :=
    (e89.tape (stW e88 (e93.tape (stW e88 (e92.tape (stW e88 (e89.tape (stW e88 (gate_nil_tape _ _)))))))))
  have hh7 : Gate R3 (rp r w221) (x6 ++ (rp g2 w01 ++ (x53 ++ (rp g w01 ++ (x51 ++ (rp p w01 ++ (x6 ++ (rp g1 w01 ++ [])))))))) (rp r w221) (x6 ++ (rp g2 w01 ++ (x53 ++ (rp g w01 ++ (x51 ++ (rp p w01 ++ (x6 ++ (rp g1 w01 ++ [])))))))) :=
    (stT e10 (stR e3 (stT e87 (stR e3 (stT e86 (stR e3 (stT e10 (stR e3 (gate_nil_tape _ _)))))))))
  exact hh1.stream (hh2.stream (hh3.stream (hh4.stream (hh5.stream (hh6.stream hh7)))))

theorem gL1 (q g2 g g1 A r : ℕ) :
    Gate R3 (rp A w102 ++ (x67 ++ (rp q w221 ++ (x76 ++ rp r w221))))
      (x54 ++ (rp (q + (2 + g2)) w01 ++ (x33 ++ (rp g w10 ++ (x32 ++ (rp g1 w22 ++ []))))))
      (rp A w102 ++ (x55 ++ (rp q w221 ++ (x70 ++ rp r w221))))
      (x69 ++ (rp q w01 ++ (x6 ++ (rp g2 w01 ++ (x75 ++ (rp g w21 ++ (x64 ++ (rp g1 w01 ++ [])))))))) := by
  have hh1 : Gate R3 (rp A w102) (x54 ++ (rp (q + (2 + g2)) w01 ++ (x33 ++ (rp g w10 ++ (x32 ++ (rp g1 w22 ++ [])))))) (rp A w102) (x54 ++ (rp (q + (2 + g2)) w01 ++ (x33 ++ (rp g w10 ++ (x32 ++ (rp g1 w22 ++ [])))))) :=
    (stT e94 (stR e3 (stT e58 (stR e57 (stT e56 (stR e16 (gate_nil_tape _ _)))))))
  have hh2 : Gate R3 (x67) (x54 ++ (rp (q + (2 + g2)) w01 ++ (x33 ++ (rp g w10 ++ (x32 ++ (rp g1 w22 ++ [])))))) (x55) (x68 ++ (rp (q + (2 + g2)) w01 ++ (x66 ++ (rp g w21 ++ (x64 ++ (rp g1 w01 ++ [])))))) :=
    (e104.tape (stW e103 (e102.tape (stW e101 (e100.tape (stW e95 (gate_nil_tape _ _)))))))
  have hh3 : Gate R3 (rp q w221) (x68 ++ (rp (q + (2 + g2)) w01 ++ (x66 ++ (rp g w21 ++ (x64 ++ (rp g1 w01 ++ [])))))) (rp q w221) (x69 ++ (rp q w01 ++ (x14 ++ (rp g2 w01 ++ (x66 ++ (rp g w21 ++ (x64 ++ (rp g1 w01 ++ [])))))))) :=
    (stS e111 e11 e3 rfl rfl (stR e3 (stT e110 (stR e1 (stT e109 (stR e3 (gate_nil_tape _ _)))))))
  have hh4 : Gate R3 (x76) (x69 ++ (rp q w01 ++ (x14 ++ (rp g2 w01 ++ (x66 ++ (rp g w21 ++ (x64 ++ (rp g1 w01 ++ [])))))))) (x70) (x69 ++ (rp q w01 ++ (x6 ++ (rp g2 w01 ++ (x75 ++ (rp g w21 ++ (x64 ++ (rp g1 w01 ++ [])))))))) :=
    (e123.tape (stW e122 (e121.tape (stW e120 (e119.tape (stW e118 (e117.tape (stW e112 (gate_nil_tape _ _)))))))))
  have hh5 : Gate R3 (rp r w221) (x69 ++ (rp q w01 ++ (x6 ++ (rp g2 w01 ++ (x75 ++ (rp g w21 ++ (x64 ++ (rp g1 w01 ++ [])))))))) (rp r w221) (x69 ++ (rp q w01 ++ (x6 ++ (rp g2 w01 ++ (x75 ++ (rp g w21 ++ (x64 ++ (rp g1 w01 ++ [])))))))) :=
    (stT e111 (stR e3 (stT e10 (stR e3 (stT e124 (stR e1 (stT e109 (stR e3 (gate_nil_tape _ _)))))))))
  exact hh1.stream (hh2.stream (hh3.stream (hh4.stream hh5)))

theorem gE0 (p q g3 s1 A r : ℕ) :
    Gate R3 (rp A w102 ++ (x81 ++ (rp p w221 ++ (w12100221 ++ (rp q w221 ++ (x92 ++ rp r w221))))))
      (x79 ++ (rp (p + (1 + (q + (2 + g3)))) w22 ++ (x78 ++ (rp s1 w21 ++ []))))
      (rp A w021 ++ (x80 ++ (rp p w102 ++ (w10210210 ++ (rp q w210 ++ (x89 ++ rp r w221))))))
      (x86 ++ (rp p w01 ++ (w01 ++ (rp q w01 ++ (x6 ++ (rp g3 w01 ++ (x91 ++ (rp s1 w01 ++ [])))))))) := by
  have hh1 : Gate R3 (rp A w102) (x79 ++ (rp (p + (1 + (q + (2 + g3)))) w22 ++ (x78 ++ (rp s1 w21 ++ [])))) (rp A w021) (x79 ++ (rp (p + (1 + (q + (2 + g3)))) w22 ++ (x78 ++ (rp s1 w21 ++ [])))) :=
    (stT e128 (stR e73 (stT e127 (stR e1 (gate_nil_tape _ _)))))
  have hh2 : Gate R3 (x81) (x79 ++ (rp (p + (1 + (q + (2 + g3)))) w22 ++ (x78 ++ (rp s1 w21 ++ [])))) (x80) (x85 ++ (rp (p + (1 + (q + (2 + g3)))) w01 ++ (x84 ++ (rp s1 w22 ++ [])))) :=
    (e134.tape (stW e133 (e132.tape (stW e129 (gate_nil_tape _ _)))))
  have hh3 : Gate R3 (rp p w221) (x85 ++ (rp (p + (1 + (q + (2 + g3)))) w01 ++ (x84 ++ (rp s1 w22 ++ [])))) (rp p w102) (x86 ++ (rp p w01 ++ (w00122101 ++ (rp (q + (2 + g3)) w01 ++ (x84 ++ (rp s1 w22 ++ [])))))) :=
    (stS e138 e11 e3 rfl rfl (stR e3 (stT e137 (stR e16 (gate_nil_tape _ _)))))
  have hh4 : Gate R3 (w12100221) (x86 ++ (rp p w01 ++ (w00122101 ++ (rp (q + (2 + g3)) w01 ++ (x84 ++ (rp s1 w22 ++ [])))))) (w10210210) (x86 ++ (rp p w01 ++ (w01001221 ++ (rp (q + (2 + g3)) w01 ++ (x88 ++ (rp s1 w10 ++ [])))))) :=
    (e144.tape (stW e33 (e143.tape (stW e35 (e142.tape (stW e139 (gate_nil_tape _ _)))))))
  have hh5 : Gate R3 (rp q w221) (x86 ++ (rp p w01 ++ (w01001221 ++ (rp (q + (2 + g3)) w01 ++ (x88 ++ (rp s1 w10 ++ [])))))) (rp q w210) (x86 ++ (rp p w01 ++ (w01 ++ (rp q w01 ++ (x14 ++ (rp g3 w01 ++ (x88 ++ (rp s1 w10 ++ [])))))))) :=
    (stT e138 (stR e3 (stS e3 e11 e3 rfl rfl (stR e3 (stT e147 (stR e57 (gate_nil_tape _ _)))))))
  have hh6 : Gate R3 (x92) (x86 ++ (rp p w01 ++ (w01 ++ (rp q w01 ++ (x14 ++ (rp g3 w01 ++ (x88 ++ (rp s1 w10 ++ [])))))))) (x89) (x86 ++ (rp p w01 ++ (w01 ++ (rp q w01 ++ (x6 ++ (rp g3 w01 ++ (x91 ++ (rp s1 w01 ++ [])))))))) :=
    (e154.tape (stW e153 (e153.tape (stW e153 (e152.tape (stW e84 (e151.tape (stW e148 (gate_nil_tape _ _)))))))))
  have hh7 : Gate R3 (rp r w221) (x86 ++ (rp p w01 ++ (w01 ++ (rp q w01 ++ (x6 ++ (rp g3 w01 ++ (x91 ++ (rp s1 w01 ++ [])))))))) (rp r w221) (x86 ++ (rp p w01 ++ (w01 ++ (rp q w01 ++ (x6 ++ (rp g3 w01 ++ (x91 ++ (rp s1 w01 ++ [])))))))) :=
    (stT e138 (stR e3 (stT e3 (stR e3 (stT e10 (stR e3 (stT e156 (stR e3 (gate_nil_tape _ _)))))))))
  exact hh1.stream (hh2.stream (hh3.stream (hh4.stream (hh5.stream (hh6.stream hh7)))))

theorem gE1 (q g3 s1 A r : ℕ) :
    Gate R3 (rp A w102 ++ (x97 ++ (rp q w221 ++ (x92 ++ rp r w221))))
      (x93 ++ (rp (q + (2 + g3)) w22 ++ (x78 ++ (rp s1 w21 ++ []))))
      (rp A w021 ++ (x94 ++ (rp q w210 ++ (x89 ++ rp r w221))))
      (x46 ++ (rp q w01 ++ (x53 ++ (rp g3 w01 ++ (x91 ++ (rp s1 w01 ++ [])))))) := by
  have hh1 : Gate R3 (rp A w102) (x93 ++ (rp (q + (2 + g3)) w22 ++ (x78 ++ (rp s1 w21 ++ [])))) (rp A w021) (x93 ++ (rp (q + (2 + g3)) w22 ++ (x78 ++ (rp s1 w21 ++ [])))) :=
    (stT e157 (stR e73 (stT e127 (stR e1 (gate_nil_tape _ _)))))
  have hh2 : Gate R3 (x97) (x93 ++ (rp (q + (2 + g3)) w22 ++ (x78 ++ (rp s1 w21 ++ [])))) (x94) (x98 ++ (rp (q + (2 + g3)) w01 ++ (x88 ++ (rp s1 w10 ++ [])))) :=
    (e163.tape (stW e162 (e161.tape (stW e158 (gate_nil_tape _ _)))))
  have hh3 : Gate R3 (rp q w221) (x98 ++ (rp (q + (2 + g3)) w01 ++ (x88 ++ (rp s1 w10 ++ [])))) (rp q w210) (x46 ++ (rp q w01 ++ (x100 ++ (rp g3 w01 ++ (x88 ++ (rp s1 w10 ++ [])))))) :=
    (stS e71 e164 e3 rfl rfl (stR e3 (stT e147 (stR e57 (gate_nil_tape _ _)))))
  have hh4 : Gate R3 (x92) (x46 ++ (rp q w01 ++ (x100 ++ (rp g3 w01 ++ (x88 ++ (rp s1 w10 ++ [])))))) (x89) (x46 ++ (rp q w01 ++ (x53 ++ (rp g3 w01 ++ (x91 ++ (rp s1 w01 ++ [])))))) :=
    (e166.tape (stW e153 (e165.tape (stW e84 (e151.tape (stW e148 (gate_nil_tape _ _)))))))
  have hh5 : Gate R3 (rp r w221) (x46 ++ (rp q w01 ++ (x53 ++ (rp g3 w01 ++ (x91 ++ (rp s1 w01 ++ [])))))) (rp r w221) (x46 ++ (rp q w01 ++ (x53 ++ (rp g3 w01 ++ (x91 ++ (rp s1 w01 ++ [])))))) :=
    (stT e71 (stR e3 (stT e87 (stR e3 (stT e156 (stR e3 (gate_nil_tape _ _)))))))
  exact hh1.stream (hh2.stream (hh3.stream (hh4.stream hh5)))
lemma q_x6 : x6 = rp 5 w01 := by decide +kernel
lemma q_x21 : x21 = rp 19 w01 := by decide +kernel
lemma q_x25 : x25 = rp 20 w01 := by decide +kernel
lemma q_w0101 : w0101 = rp 2 w01 := by decide +kernel
lemma q_x26 : x26 = rp 22 w01 := by decide +kernel
lemma q_x46 : x46 = rp 12 w01 := by decide +kernel
lemma q_x51 : x51 = rp 72 w01 := by decide +kernel
lemma q_x53 : x53 = rp 6 w01 := by decide +kernel
lemma q_x63 : x63 = rp 15 w01 := by decide +kernel
lemma q_x69 : x69 = rp 9 w01 := by decide +kernel
lemma q_x86 : x86 = rp 14 w01 := by decide +kernel
lemma q_w010101 : w010101 = rp 3 w01 := by decide +kernel
lemma q_x91 : x91 = rp 23 w01 := by decide +kernel

lemma rot (n : ℕ) (u v : List Letter) : u ++ rp n (v ++ u) = rp n (u ++ v) ++ u := by
  induction n with
  | zero => simp [rp_zero]
  | succ n ih => rw [rp_succ, rp_succ, List.append_assoc (u ++ v), ← ih]; simp only [List.append_assoc]

lemma rot02 (n : ℕ) (Z : List Letter) :
    0 :: 2 :: (rp n [1,0,2] ++ Z) = rp n [0,2,1] ++ (0 :: 2 :: Z) := by
  have h : ([0,2] : List Letter) ++ rp n [1,0,2] = rp n [0,2,1] ++ [0,2] := rot n [0,2] [1]
  have h2 := congrArg (· ++ Z) h
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h2

lemma rot0 (n : ℕ) (Z : List Letter) :
    0 :: (rp n [2,1,0] ++ Z) = rp n [0,2,1] ++ (0 :: Z) := by
  have h : ([0] : List Letter) ++ rp n [2,1,0] = rp n [0,2,1] ++ [0] := rot n [0] [2,1]
  have h2 := congrArg (· ++ Z) h
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h2

lemma comm21 (n : ℕ) (Z : List Letter) :
    rp n [2,1] ++ (2 :: 1 :: Z) = 2 :: 1 :: (rp n [2,1] ++ Z) := by
  have h2 := congrArg (· ++ Z) (rp_comm n [2,1]).symm
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h2

lemma rot1 (n : ℕ) (Z : List Letter) :
    2 :: (rp n [1,2] ++ Z) = rp n [2,1] ++ (2 :: Z) := by
  have h : ([2] : List Letter) ++ rp n [1,2] = rp n [2,1] ++ [2] := rot n [2] [1]
  have h2 := congrArg (· ++ Z) h
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h2

/-- The marker 9 between the null phases (0 2 1) and (2 2 1). -/
def mk (i r : ℕ) : List Letter := rp i [0,2,1] ++ ([0,2,2,1,1,1] ++ nul r)

/-- The marker, then L nulls, then the carrier `car a b`, then r nulls. -/
def mkcar (i L a b r : ℕ) : List Letter := mk i L ++ (car a b ++ nul r)

/-- The delay line. -/
def line (s0 g s1 : ℕ) : List Letter :=
  rp s0 [2,1] ++ (x1 ++ (rp g [0,1] ++ ([2,1,2,1] ++ rp s1 [2,1])))

/-- The production block for the symbol g. -/
def lp (G1 G2 g : ℕ) : List Letter :=
  x34 ++ (rp G2 [0,1] ++ (x33 ++ (rp g [1,0] ++ (x32 ++ rp G1 [2,2]))))

def lps (G1 G2 : ℕ) (gs : List ℕ) : List Letter := gs.flatMap (lp G1 G2)

/-- The whole production block. -/
def raw (s0 G0 G1 G2 G3 : ℕ) (gs : List ℕ) (s1 : ℕ) : List Letter :=
  (rp s0 [2,1] ++ (x1 ++ (rp G0 [0,1] ++ (x11 ++ rp G1 [2,2])))) ++ (lps G1 G2 gs ++
    (x93 ++ (rp G3 [2,2] ++ (x78 ++ rp s1 [2,1]))))

/-- The stream between two loop copies, carrier C0. -/
def port0 (A p q r : ℕ) : List Letter :=
  rp A [1,0,2] ++ ([2,1] ++ (rp p [2,2,1] ++ ([1,2,1,0,0] ++ (rp q [2,2,1] ++ ([1,1] ++ rp r [2,2,1])))))

/-- The stream between two loop copies, carrier C1. -/
def port1 (A q r : ℕ) : List Letter :=
  rp A [1,0,2] ++ ([1,0,0,0,0,0,0] ++ (rp q [2,2,1] ++ ([1,1] ++ rp r [2,2,1])))

lemma slide102 (n : ℕ) (Z : List Letter) :
    rp n [1,0,2] ++ (1 :: 0 :: 2 :: Z) = 1 :: 0 :: 2 :: (rp n [1,0,2] ++ Z) := by
  have h2 := congrArg (· ++ Z) (rp_comm n [1,0,2]).symm
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h2

lemma slide221 (n : ℕ) (Z : List Letter) :
    rp n [2,2,1] ++ (2 :: 2 :: 1 :: Z) = 2 :: 2 :: 1 :: (rp n [2,2,1] ++ Z) := by
  have h2 := congrArg (· ++ Z) (rp_comm n [2,2,1]).symm
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h2

lemma slide01 (n : ℕ) (Z : List Letter) :
    rp n [0,1] ++ (0 :: 1 :: Z) = 0 :: 1 :: (rp n [0,1] ++ Z) := by
  have h2 := congrArg (· ++ Z) (rp_comm n [0,1]).symm
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h2

lemma slide021 (n : ℕ) (Z : List Letter) :
    rp n [0,2,1] ++ (0 :: 2 :: 1 :: Z) = 0 :: 2 :: 1 :: (rp n [0,2,1] ++ Z) := by
  have h2 := congrArg (· ++ Z) (rp_comm n [0,2,1]).symm
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h2

theorem line_gate (s0 g s1 i r : ℕ) :
    Gate R3 (mk i (2 + (g + (3 + r)))) (line s0 g s1) (mk (i + (4 + g)) (1 + r)) (gap (s0 + (5 + (g + (5 + s1))))) := by
  refine (gline s0 g s1 i r).cast ?_ ?_ ?_ ?_
  · simp only [mk, nul, w021, w221, x4, x9, rp_add, rp_succ, rp_zero, List.cons_append, List.nil_append, List.append_nil]
  · simp only [line, w2121, w21, w01, List.append_nil]
  · simp only [mk, nul, w021, w221, x2, x8, rp_add, rp_succ, rp_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
  · simp only [gap, q_x6, ← rp_add, List.append_nil]; rfl

theorem S0_gate (s0 g0 g1 i l p q r : ℕ) :
    Gate R3 (mkcar i (2 + l) (3 + p) (2 + q) (2 + r))
      (rp s0 [2,1] ++ (x1 ++ (rp (l + (2 + g0)) [0,1] ++ (x11 ++ rp (p + (2 + g1)) [2,2]))))
      (port0 (i + (4 + (l + 2))) (1 + p) (1 + q) (2 + r))
      (gap (s0 + (5 + (l + (5 + (g0 + (19 + (p + (5 + g1)))))))) ) := by
  refine (gS0 s0 l g0 p g1 i q r).cast ?_ ?_ ?_ ?_
  · simp only [mkcar, mk, car, nul, w021, w11221221, w221, x20, x4, rp_add, rp_succ, rp_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
  · simp only [w21, w01, w22, List.append_nil]
  · simp only [port0, w102, w11221221, w12100221, w221, x12, x15, rp_add, rp_succ, rp_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil] <;> simp only [slide102]
  · simp only [gap, q_x6, q_x21, ← rp_add, List.append_nil]; rfl

theorem S1_gate (s0 g0 g1 i l q r : ℕ) :
    Gate R3 (mkcar i (2 + l) 1 (2 + q) (2 + r))
      (rp s0 [2,1] ++ (x1 ++ (rp (l + (2 + g0)) [0,1] ++ (x11 ++ rp g1 [2,2]))))
      (port1 (i + (4 + (l + 1))) (1 + q) (2 + r))
      (gap (s0 + (5 + (l + (5 + (g0 + (22 + g1))))))) := by
  refine (gS1 s0 l g0 g1 i q r).cast ?_ ?_ ?_ ?_
  · simp only [mkcar, mk, car, nul, w021, w11221221, w221, x27, x4, rp_add, rp_succ, rp_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
  · simp only [w21, w01, w22, List.append_nil]
  · simp only [port1, w102, w11221221, w221, x12, x22, rp_add, rp_succ, rp_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil] <;> simp only [slide102]
  · simp only [gap, q_x6, q_x26, ← rp_add, List.append_nil]; rfl

theorem L0_gate (g2 g p g1 A q r : ℕ) :
    Gate R3 (port0 A (9 + p) (5 + q) (1 + r)) (lp (p + (2 + g1)) g2 g)
      (port0 (A + 8) (1 + (p + 4)) (1 + q) (1 + r))
      (gap (5 + (g2 + (6 + (g + (72 + (p + (5 + g1)))))))) := by
  refine (gL0 g2 g p g1 A q r).cast ?_ ?_ ?_ ?_
  · simp only [port0, w102, w11221, w221, x45, x52, rp_add, rp_succ, rp_zero, List.cons_append, List.nil_append, List.append_nil]
  · simp only [lp, w10, w01, w22, List.append_nil]
  · simp only [port0, w102, w11221, w221, x35, x48, rp_add, rp_succ, rp_zero, List.cons_append, List.nil_append, List.append_nil] <;> simp only [slide102, slide221]
  · simp only [gap, q_x6, q_x51, q_x53, ← rp_add, List.append_nil]; rfl

/-- What a written symbol looks like, without the blank space behind it. -/
def symc (g : ℕ) : List Letter :=
  [2] ++ (rp g [1,2] ++ ([2] ++ (rp 21 [2,2] ++ ([1] ++ (rp 7 [0,1] ++ ([2] ++ (rp 8 [1,2] ++
    ([2] ++ (rp 6 [2,2] ++ [1])))))))))

theorem L1_gate (q g2 g g1 A r : ℕ) :
    Gate R3 (port1 A (8 + q) (4 + r)) (lp g1 (7 + (q + (2 + g2))) g)
      (port1 (A + 7) (1 + (q + 3)) (1 + r))
      (rp (9 + (q + (5 + (g2 + 3)))) [0,1] ++ (symc (4 + g) ++ rp (29 + g1) [0,1])) := by
  refine (gL1 q g2 g g1 A r).cast ?_ ?_ ?_ ?_
  · simp only [port1, w102, w221, x67, x76, rp_add, rp_succ, rp_zero, List.cons_append, List.nil_append, List.append_nil]
  · simp only [lp, x54, x34, w10, w01, w22, rp_add, rp_succ, rp_zero, List.append_assoc, List.cons_append,
      List.nil_append, List.append_nil]
  · simp only [port1, w102, w221, x55, x70, rp_add, rp_succ, rp_zero, List.cons_append, List.nil_append, List.append_nil] <;> simp only [slide102, slide221]
  · simp only [symc, x6, x64, x69, x75, w01, w21, rp_add, rp_succ, rp_zero, List.append_assoc, List.cons_append,
      List.nil_append, List.append_nil, rot1, comm21] <;> simp only [slide01]

lemma glue (k : ℕ) : w01 ++ rp k w01 = rp (1 + k) w01 := by
  rw [rp_add, rp_succ 0, rp_zero, List.append_nil]

theorem E0_gate (p q g3 s1 A r : ℕ) :
    Gate R3 (port0 A (3 + p) (1 + q) (6 + r))
      (x93 ++ (rp (1 + (p + (1 + (q + (2 + g3))))) [2,2] ++ (x78 ++ rp s1 [2,1])))
      (mk (A + (3 + (p + (3 + (q + 4))))) (1 + r))
      (gap (14 + (p + (1 + (q + (5 + (g3 + (23 + s1)))))))) := by
  refine (gE0 p q g3 s1 A r).cast ?_ ?_ ?_ ?_
  · simp only [port0, w102, w12100221, w221, x81, x92, rp_add, rp_succ, rp_zero, List.cons_append, List.nil_append, List.append_nil]
  · simp only [x79, x93, w22, w21, rp_add, rp_succ, rp_zero, List.append_assoc, List.cons_append,
      List.nil_append, List.append_nil]
  · simp only [mk, nul, w021, w102, w10210210, w210, w221, x80, x89, rp_add, rp_succ, rp_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, rot02, rot0] <;> simp only [slide021]
  · simp only [gap, q_x6, q_x86, q_x91, glue, ← rp_add, List.append_nil]; rfl

theorem E1_gate (q g3 s1 A r : ℕ) :
    Gate R3 (port1 A (2 + q) (6 + r))
      (x93 ++ (rp (q + (2 + g3)) [2,2] ++ (x78 ++ rp s1 [2,1])))
      (mk (A + (4 + (q + 4))) (1 + r)) (gap (12 + (q + (6 + (g3 + (23 + s1)))))) := by
  refine (gE1 q g3 s1 A r).cast ?_ ?_ ?_ ?_
  · simp only [port1, w102, w221, x92, x97, rp_add, rp_succ, rp_zero, List.cons_append, List.nil_append, List.append_nil]
  · simp only [w22, w21, List.append_nil]
  · simp only [mk, nul, w021, w210, w221, x89, x94, rp_add, rp_succ, rp_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, rot0] <;> simp only [slide021]
  · simp only [gap, q_x46, q_x53, q_x91, ← rp_add, List.append_nil]; rfl

lemma gap_app (a b : ℕ) : gap a ++ gap b = gap (a + b) := (rp_add a b _).symm

theorem loops0 (G1 G2 q r : ℕ) (gs : List ℕ) : ∀ (A p : ℕ), 4 * gs.length + p ≤ G1 →
    ∃ n, Gate R3 (port0 A (4 * gs.length + (5 + p)) (4 * gs.length + (1 + q)) (1 + r)) (lps G1 G2 gs)
      (port0 (A + 8 * gs.length) (5 + p) (1 + q) (1 + r)) (gap n) := by
  induction gs with
  | nil =>
    intro A p _
    exact ⟨0, (gate_nil_tape R3 (port0 A (5 + p) (1 + q) (1 + r))).cast (by simp) rfl (by simp) rfl⟩
  | cons g gs ih =>
    intro A p h
    rw [List.length_cons] at h
    obtain ⟨n, hn⟩ := ih (A + 8) p (by omega)
    obtain ⟨g1, rfl⟩ : ∃ g1, G1 = (4 * gs.length + p) + (2 + g1) := ⟨G1 - (4 * gs.length + p) - 2, by omega⟩
    have h1 := L0_gate G2 g (4 * gs.length + p) g1 A (4 * gs.length + q) r
    have e1 : 1 + (4 * gs.length + p + 4) = 4 * gs.length + (5 + p) := by omega
    have e2 : 1 + (4 * gs.length + q) = 4 * gs.length + (1 + q) := by omega
    rw [e1, e2] at h1
    have h2 := h1.tape hn
    rw [gap_app] at h2
    refine ⟨_, h2.cast ?_ rfl ?_ rfl⟩
    · congr 1 <;> rw [List.length_cons] <;> omega
    · congr 1; rw [List.length_cons]; omega

theorem loops1 (G1 G2 q r : ℕ) (gs : List ℕ) : ∀ A : ℕ, 4 * gs.length + q + 5 ≤ G2 →
    Gate R3 (port1 A (4 * gs.length + (4 + q)) (3 * gs.length + (1 + r))) (lps G1 G2 gs)
      (port1 (A + 7 * gs.length) (4 + q) (1 + r))
      (gs.flatMap fun g => gap (G2 + 8) ++ (symc (g + 4) ++ gap (G1 + 29))) := by
  induction gs with
  | nil =>
    intro A _
    exact (gate_nil_tape R3 (port1 A (4 + q) (1 + r))).cast (by simp) rfl (by simp) rfl
  | cons g gs ih =>
    intro A h
    rw [List.length_cons] at h
    have hn := ih (A + 7) (by omega)
    obtain ⟨g2, hg⟩ : ∃ g2, G2 = 7 + ((4 * gs.length + q) + (2 + g2)) :=
      ⟨G2 - (4 * gs.length + q) - 9, by omega⟩
    have h1 := L1_gate (4 * gs.length + q) g2 g G1 A (3 * gs.length + r)
    rw [← hg] at h1
    have e1 : 1 + (4 * gs.length + q + 3) = 4 * gs.length + (4 + q) := by omega
    have e2 : 1 + (3 * gs.length + r) = 3 * gs.length + (1 + r) := by omega
    have e3 : 9 + (4 * gs.length + q + (5 + (g2 + 3))) = G2 + 8 := by omega
    have e4 : 4 + g = g + 4 := by omega
    have e5 : 29 + G1 = G1 + 29 := by omega
    rw [e1, e2, e3, e4, e5] at h1
    refine (h1.tape hn).cast ?_ rfl ?_ ?_
    · congr 1 <;> rw [List.length_cons] <;> omega
    · congr 1; rw [List.length_cons]; omega
    · rw [List.flatMap_cons]; rfl

/-- WRITE with the carrier C0 (bit 0): nothing is left, the marker goes on. -/
theorem write0 (i L a b r s0 G0 G1 G2 G3 s1 : ℕ) (gs : List ℕ) (hL : 2 ≤ L) (hG0 : L ≤ G0)
    (ha : 4 * gs.length + 7 ≤ a) (hb : 4 * gs.length + 2 ≤ b) (hG1 : a ≤ G1) (hG3 : a + b ≤ G3)
    (hr : 6 ≤ r) :
    ∃ n, Gate R3 (mkcar i L a b r) (raw s0 G0 G1 G2 G3 gs s1) (mk (i + L + a + b + 7) (r - 5)) (gap n) := by
  obtain ⟨l, rfl⟩ : ∃ l, L = 2 + l := ⟨L - 2, by omega⟩
  obtain ⟨g0, rfl⟩ : ∃ g0, G0 = l + (2 + g0) := ⟨G0 - l - 2, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, a = 3 + (4 * gs.length + 4 + p) := ⟨a - 4 * gs.length - 7, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, b = 2 + (4 * gs.length + q) := ⟨b - 4 * gs.length - 2, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, r = 2 + (4 + t) := ⟨r - 6, by omega⟩
  obtain ⟨g1, hg1⟩ : ∃ g1, G1 = (4 * gs.length + 4 + p) + (2 + g1) :=
    ⟨G1 - (4 * gs.length + 4 + p) - 2, by omega⟩
  obtain ⟨g3, rfl⟩ : ∃ g3, G3 = 1 + ((2 + p) + (1 + (q + (2 + g3)))) := ⟨G3 - p - q - 6, by omega⟩
  have h1 := S0_gate s0 g0 g1 i l (4 * gs.length + 4 + p) (4 * gs.length + q) (4 + t)
  rw [← hg1] at h1
  obtain ⟨n, h2⟩ := loops0 G1 G2 q (5 + t) gs (i + (4 + (l + 2))) p (by omega)
  have h3 := E0_gate (2 + p) q g3 s1 (i + (4 + (l + 2)) + 8 * gs.length) t
  have h12 := Gate.tape (h1.cast rfl rfl (b' := port0 (i + (4 + (l + 2))) (4 * gs.length + (5 + p))
    (4 * gs.length + (1 + q)) (1 + (5 + t))) (by congr 1 <;> omega) rfl) (Gate.tape h2
      (h3.cast (a' := port0 (i + (4 + (l + 2)) + 8 * gs.length) (5 + p) (1 + q) (1 + (5 + t)))
        (by congr 1 <;> omega) rfl rfl rfl))
  rw [gap_app, gap_app] at h12
  exact ⟨_, h12.cast rfl rfl (by congr 1 <;> omega) rfl⟩

lemma sym_symc (g y : ℕ) : sym g 21 7 8 6 y = symc g ++ gap y := by
  simp only [sym, symc, gap, List.append_assoc]

/-- The tape after a write: blank, the symbols of h7 with the front gaps gs, blank. -/
def written (n0 : ℕ) (gs : List ℕ) (y n1 : ℕ) : List Letter :=
  gap n0 ++ ((gs.flatMap fun g => sym (g + 4) 21 7 8 6 y) ++ gap n1)

lemma shift_gaps (x y : ℕ) (gs : List ℕ) :
    (gs.flatMap fun g => gap x ++ (symc (g + 4) ++ gap y)) ++ gap x =
      gap x ++ gs.flatMap fun g => sym (g + 4) 21 7 8 6 (y + x) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, ih, sym_symc, ← gap_app y x]
    simp only [List.append_assoc]

/-- WRITE with the carrier C1 (bit 1): the production is written, the marker goes on. -/
theorem write1 (i L b r s0 G0 G1 G2 G3 s1 : ℕ) (gs : List ℕ) (hL : 2 ≤ L) (hG0 : L ≤ G0)
    (hb : 4 * gs.length + 5 ≤ b) (hG2 : b ≤ G2) (hG3 : G2 ≤ G3) (hr : 3 * gs.length + 6 ≤ r) :
    Gate R3 (mkcar i L 1 b r) (raw s0 G0 G1 G2 G3 gs s1)
      (mk (i + L + 1 + b + 7 + 3 * gs.length) (r - 3 * gs.length - 5))
      (written (s0 + G0 + G1 + G2 + 38) gs (G1 + G2 + 37) (G3 + s1 + 31 - G2)) := by
  obtain ⟨l, rfl⟩ : ∃ l, L = 2 + l := ⟨L - 2, by omega⟩
  obtain ⟨g0, hg0⟩ : ∃ g0, G0 = l + (2 + g0) := ⟨G0 - l - 2, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, b = 2 + (4 * gs.length + 3 + q) := ⟨b - 4 * gs.length - 5, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, r = 2 + (3 * gs.length + 4 + t) := ⟨r - 3 * gs.length - 6, by omega⟩
  obtain ⟨g3, hg3⟩ : ∃ g3, G3 = (2 + q) + (2 + g3) := ⟨G3 - q - 4, by omega⟩
  have h1 := S1_gate s0 g0 G1 i l (4 * gs.length + 3 + q) (3 * gs.length + 4 + t)
  rw [← hg0] at h1
  have h2 := loops1 G1 G2 q (5 + t) gs (i + (4 + (l + 1))) (by omega)
  have h3 := E1_gate (2 + q) g3 s1 (i + (4 + (l + 1)) + 7 * gs.length) t
  rw [← hg3] at h3
  have h12 := Gate.tape (h1.cast rfl rfl (b' := port1 (i + (4 + (l + 1))) (4 * gs.length + (4 + q))
    (3 * gs.length + (1 + (5 + t)))) (by congr 1 <;> omega) rfl) (Gate.tape h2
      (h3.cast (a' := port1 (i + (4 + (l + 1)) + 7 * gs.length) (4 + q) (1 + (5 + t)))
        (by congr 1 <;> omega) rfl rfl rfl))
  refine h12.cast rfl rfl (by congr 1 <;> omega) ?_
  have e : 12 + (2 + q + (6 + (g3 + (23 + s1)))) = (G2 + 8) + (G3 + s1 + 31 - G2) := by omega
  have e6 : s0 + (5 + (l + (5 + (g0 + (22 + G1))))) + (G2 + 8) = s0 + G0 + G1 + G2 + 38 := by omega
  have e7 : G1 + 29 + (G2 + 8) = G1 + G2 + 37 := by omega
  rw [e, ← gap_app (G2 + 8), ← List.append_assoc (List.flatMap _ _), shift_gaps, written]
  simp only [List.append_assoc]
  rw [← List.append_assoc, gap_app, e6, e7]

end Tail
end Oca
namespace Train
open OMA.S_mo_483436 Oca Oca.Tail

def Z (k : ℕ) := rp k [0,2,1]
def lead (l : ℕ) : Word := M ++ nul l
def polar (t l : ℕ) : Word := Z t ++ lead l
def pulse (c l : ℕ) (a : Bool) : Word := lead l ++ cp c a
def issued (p : Bits) (a : Bool) : Bits := if a then p else []
def waitTime (c l m : ℕ) := l + 5*c + 63 + 3*m
def remTime (c m : ℕ) := c - 5 - 3*m
def leftTime (c m : ℕ) := c - 5 - m
def good (c : ℕ) (p : Bits) := 4*p.length+10 ≤ c

lemma len_Z (k : ℕ) : (Z k).length = 3*k := len_rp _ _
lemma len_M : M.length = 6 := rfl
lemma len_polar (t l : ℕ) : (polar t l).length = 3*t + (6 + 3*l) := by
  rw [polar, lead, List.length_append, List.length_append, len_M, len_Z, nul_length]

lemma Wrote.empty {v : Bits} {x : Word} (h : Wrote v x) (e : v = []) : Bl x := by
  induction h with
  | blank h => exact h
  | bit => contradiction
  | join _ _ i j =>
    obtain ⟨e1,e2⟩ := List.append_eq_nil_iff.1 e
    exact (i e1).tape (j e2)

def gg (b : Bool) := if b then 0 else 6
def tape (c : ℕ) (p : Bits) (r : ℕ) :=
  line 0 (3*c+48) 0 ++ raw 0 (3*c+8) c c (2*c) (p.map gg) r

lemma line_rest (s g t : ℕ) :
    Gate F w021 (line s g t) w021 (line s g t) :=
  (e1.tapes s).tape (e4.tape ((e3.tapes g).tape (e2.tape (e1.tapes t))))

lemma tape_rest (c : ℕ) (p : Bits) (r : ℕ) :
    Gate F w021 (tape c p r) w021 (tape c p r) := by
  have hh : ∀ gs, Gate F w102 (lps c c gs) w102 (lps c c gs) := by
    intro gs
    induction gs with
    | nil => exact gate_nil_tape _ _
    | cons a gs ih =>
      have h : Gate F w102 (lp c c a) w102 (lp c c a) :=
        e59.tape ((e3.tapes c).tape (e58.tape ((e57.tapes a).tape (e56.tape (e16.tapes c)))))
      exact h.tape ih
  exact (line_rest _ _ _).tape (((e1.tapes 0).tape (e4.tape ((e3.tapes (3*c+8)).tape
    (e19.tape (e16.tapes c))))).tape ((hh (p.map gg)).tape
    (e157.tape ((e73.tapes (2*c)).tape (e127.tape (e1.tapes r))))))

lemma delay (g s t i l : ℕ) (h : g+5 ≤ l) :
    ∃ y, Bl y ∧ Gate F (polar i l) (line s g t) (polar (i+(4+g)) (l-(4+g))) y := by
  have e : l = 2 + (g + (3 + (l - (g+5)))) := by omega
  have f : l - (4+g) = 1 + (l - (g+5)) := by omega
  have h0 := line_gate s g t i (l-(g+5))
  rw [← e, ← f] at h0
  exact ⟨_, ⟨_, rfl⟩, h0⟩

lemma wrote_bits (p : Bits) (y : ℕ) (hy : 3 ≤ y) :
    Wrote p ((p.map gg).flatMap fun g => sym (g+4) 21 7 8 6 y) := by
  induction p with
  | nil => exact .blank ⟨0,rfl⟩
  | cons b p ih =>
    have h : Sy 6 b (sym (gg b + 4) 21 7 8 6 y) := by
      cases b
      · exact Sy.far (by decide) (by decide) (by decide) (by decide) (by decide) hy
      · exact Sy.near (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hy
    exact (Wrote.bit h).join ih

lemma write_raw {c : ℕ} {p : Bits} (h : good c p) (a : Bool) (i L r : ℕ)
    (h1 : 2 ≤ L) (h2 : L ≤ 3*c+8) :
    ∃ x, Wrote (issued p a) x ∧
      Gate F (polar i L ++ (car (cb c a) c ++ nul c))
        (raw 0 (3*c+8) c c (2*c) (p.map gg) r)
        (polar (i+L+cb c a+c+7+3*(issued p a).length) (remTime c (issued p a).length)) x := by
  unfold good at h
  have he : (p.map gg).length = p.length := List.length_map _
  cases a with
  | false =>
    obtain ⟨n, hn⟩ := write0 i L c c c 0 (3*c+8) c c (2*c) r (p.map gg)
      h1 h2 (by omega) (by omega) le_rfl (by omega) (by omega)
    exact ⟨_, .blank ⟨n, rfl⟩, hn⟩
  | true =>
    have hn := write1 i L c c 0 (3*c+8) c c (2*c) r (p.map gg)
      h1 h2 (by omega) le_rfl (by omega) (by omega)
    rw [he, show c - 3*p.length - 5 = remTime c p.length by unfold remTime; omega] at hn
    refine ⟨_, ?_, hn⟩
    change Wrote p (written _ _ _ _)
    have hw := (wrote_bits p (c+c+37) (by omega)).join
      (Wrote.blank (x := gap (2*c+r+31-c)) ⟨_,rfl⟩)
    rw [List.append_nil] at hw
    exact (Wrote.blank ⟨_,rfl⟩).join hw

def Fires (c : ℕ) (p : Bits) (u : Word) : Prop :=
  ∀ (l : ℕ), l ≤ c → ∀ a : Bool, ∃ x, Wrote (issued p a) x ∧
    Gate F (pulse c l a) u (polar (waitTime c l (issued p a).length)
      (remTime c (issued p a).length)) x

lemma fires {c : ℕ} {p : Bits} (h : good c p) (r : ℕ) : Fires c p (tape c p r) := by
  intro l hl a
  have hc : 10 ≤ c := by unfold good at h; omega
  have h1 : 3*c+48+5 ≤ l + cap c a := by unfold cap; split <;> omega
  obtain ⟨y,hy,gl⟩ := delay (3*c+48) 0 0 0 (l+cap c a) h1
  obtain ⟨x,hx,gw⟩ := write_raw h a (0+(4+(3*c+48))) (l+cap c a - (4+(3*c+48))) r
    (by unfold cap; split <;> omega) (by unfold cap; split <;> omega)
  have g := (gl.stream ((hy.car (cb c a) c).stream (hy.null.streams c))).tape gw
  have et : 0+(4+(3*c+48)) + (l+cap c a-(4+(3*c+48))) + cb c a + c + 7 + 3*(issued p a).length
      = waitTime c l (issued p a).length := by
    cases a <;> simp only [cap, cb, Bool.false_eq_true, if_false, if_true, waitTime] <;> omega
  have es : pulse c l a = polar 0 (l+cap c a) ++ (car (cb c a) c ++ nul c) := by
    rw [pulse, cp, polar, lead, lead, nul_add]
    change _ = ([] ++ _) ++ _
    simp only [List.append_assoc, List.nil_append]
  rw [et] at g
  exact ⟨_, (Wrote.blank hy).join hx, es.symm ▸ g⟩

end Train

namespace Train
open OMA.S_mo_483436 Oca Oca.Tail

lemma length_tape (c : ℕ) (p : Bits) (r : ℕ) :
    (tape c p r).length = (tape c p 0).length + 2*r := by
  simp only [tape, raw, List.length_append, len_rp, List.length_cons, List.length_nil]
  omega

def padded (c S : ℕ) (p : Bits) := tape c p (3*S - (tape c p 0).length / 2)

lemma len_padded {c S : ℕ} {p : Bits} (h : good c p) (hs : (tape c p 0).length ≤ S) :
    (padded c S p).length = 6*S := by
  obtain ⟨x,hx,hg⟩ := fires h 0 0 (by omega) false
  obtain ⟨n, hn⟩ := hx.empty rfl
  have he := acts_length F (pulse c 0 false) (tape c p 0)
  rw [hg.2, hn, len_gap] at he
  rw [padded, length_tape]
  omega

structure Block (c S : ℕ) (p : Bits) (r u : Word) : Prop where
  fit : Tile r (Z (2*S)) u
  width : r.length = 6*S
  rest : Gate F w021 u w021 u
  fire : Fires c p u
  ok : good c p

lemma block_exists {c S : ℕ} {p : Bits} (h : good c p) (hs : (tape c p 0).length ≤ S) :
    ∃ r, Block c S p r (padded c S p) := by
  have ht : Gate F w021 (padded c S p) w021 (padded c S p) := tape_rest _ _ _
  have hw := len_padded h hs
  have e : (Z (2*S)).length = (padded c S p).length := by rw [len_Z, hw]; omega
  obtain ⟨r, hr⟩ := tile_gate e (ht.streams (2*S))
  exact ⟨r, hr, hr.wd.symm.trans hw, ht, fires h _, h⟩

def stream (c t l : ℕ) (u : Bits) (n : ℕ) := polar t l ++ packets c u n

lemma stream_cons (c t l : ℕ) (a : Bool) (u : Bits) (n : ℕ) :
    stream c t l (a :: u) n = Z t ++ (pulse c l a ++ packets c u n) := by
  rw [stream, polar, packets_cons, pulse, List.append_assoc, List.append_assoc]

lemma stream_add (c i t l : ℕ) (u : Bits) (n : ℕ) :
    stream c (i+t) l u n = Z i ++ stream c t l u n := by
  simp only [stream, polar, Z, rp_add, List.append_assoc]

lemma issued_bound {p : Bits} (a : Bool) : (issued p a).length ≤ p.length := by
  cases a <;> simp [issued]

lemma train_gate {c S : ℕ} {p : Bits} {r v : Word} (h : Block c S p r v)
    (t l : ℕ) (hl : l ≤ c) (a : Bool) (u : Bits) (n : ℕ) :
    ∃ y, Gate F (stream c t l (a :: u) ((issued p a).length+n)) v
      (stream c (t+waitTime c l (issued p a).length) (leftTime c (issued p a).length)
        (u ++ issued p a) n) y := by
  have hc := h.ok
  unfold good at hc
  obtain ⟨z,hz,hg⟩ := h.fire l hl a
  obtain ⟨y,hy,hy'⟩ := hz.pass (by omega : 10 ≤ c) u n
  have g := (h.rest.streams t).stream (hg.stream hy')
  have he : remTime c (issued p a).length + 2 * (issued p a).length = leftTime c (issued p a).length := by
    have := issued_bound (p := p) a
    unfold remTime leftTime; omega
  refine ⟨y, ?_⟩
  rw [stream_cons, stream_add]
  unfold stream polar lead
  rw [← he, nul_add]
  unfold polar lead at g
  simp only [List.append_assoc] at g ⊢
  exact g

end Train

namespace CtsU
open Function

/-! Part A: loop programs over registers, and a fixed universal one. -/

inductive Prog : Type
  | nop : Prog
  | inc : ℕ → Prog
  | seq : Prog → Prog → Prog
  | loop : ℕ → Prog → Prog

/-- One step on (stack of programs still to run, registers).
`loop r p` is: while register r is positive, decrement it and run p. -/
def mstep : List Prog × (ℕ → ℕ) → List Prog × (ℕ → ℕ)
  | ([], s) => ([], s)
  | (Prog.nop :: k, s) => (k, s)
  | (Prog.inc r :: k, s) => (k, update s r (s r + 1))
  | (Prog.seq p q :: k, s) => (p :: q :: k, s)
  | (Prog.loop r p :: k, s) =>
      if s r = 0 then (k, s) else (p :: Prog.loop r p :: k, update s r (s r - 1))

def Does (p : Prog) (s t : ℕ → ℕ) : Prop := ∀ k, ∃ n, mstep^[n] (p :: k, s) = (k, t)

lemma Does.cast {p : Prog} {s t t' : ℕ → ℕ} (h : Does p s t) (e : t = t') : Does p s t' := e ▸ h

lemma does_nop (s : ℕ → ℕ) : Does .nop s s := fun _ => ⟨1, rfl⟩

lemma does_inc (r : ℕ) (s : ℕ → ℕ) : Does (.inc r) s (update s r (s r + 1)) := fun _ => ⟨1, rfl⟩

lemma does_seq {p q : Prog} {s t u : ℕ → ℕ} (h1 : Does p s t) (h2 : Does q t u) :
    Does (.seq p q) s u := by
  intro k
  obtain ⟨a, ha⟩ := h1 (q :: k)
  obtain ⟨b, hb⟩ := h2 k
  refine ⟨b + (a + 1), ?_⟩
  rw [iterate_add_apply, iterate_succ_apply]
  change mstep^[b] (mstep^[a] (p :: q :: k, s)) = _
  rw [ha, hb]

lemma does_loop0 {r : ℕ} {p : Prog} {s : ℕ → ℕ} (h : s r = 0) : Does (.loop r p) s s :=
  fun k => ⟨1, by simp [mstep, h]⟩

lemma does_loop1 {r : ℕ} {p : Prog} {s t u : ℕ → ℕ} (h : s r ≠ 0)
    (h1 : Does p (update s r (s r - 1)) t) (h2 : Does (.loop r p) t u) :
    Does (.loop r p) s u := by
  intro k
  obtain ⟨a, ha⟩ := h1 (.loop r p :: k)
  obtain ⟨b, hb⟩ := h2 k
  refine ⟨b + (a + 1), ?_⟩
  rw [iterate_add_apply, iterate_succ_apply]
  have : mstep (.loop r p :: k, s) = (p :: .loop r p :: k, update s r (s r - 1)) := by
    simp [mstep, h]
  rw [this, ha, hb]

lemma does_loopn {r : ℕ} {p : Prog} (S : ℕ → ℕ → ℕ) (n : ℕ) (h0 : ∀ i ≤ n, S i r = i)
    (h : ∀ i < n, Does p (update (S (i+1)) r i) (S i)) : Does (.loop r p) (S n) (S 0) := by
  induction n with
  | zero => exact does_loop0 (h0 0 le_rfl)
  | succ n ih =>
    refine does_loop1 (t := S n) (by rw [h0 _ le_rfl]; omega) ?_
      (ih (fun i hi => h0 i (by omega)) (fun i hi => h i (by omega)))
    rw [h0 _ le_rfl]
    exact h n (by omega)

lemma does_clear (r : ℕ) (s : ℕ → ℕ) : Does (.loop r .nop) s (update s r 0) := by
  have := does_loopn (r := r) (p := .nop) (fun i => update s r i) (s r) (by simp)
    (fun i _ => by simpa using does_nop _)
  simpa using this

lemma does_move {a o : ℕ} (h : a ≠ o) (s : ℕ → ℕ) :
    Does (.loop a (.inc o)) s (update (update s o (s o + s a)) a 0) := by
  have := does_loopn (r := a) (p := .inc o)
    (fun i => update (update s o (s o + (s a - i))) a i) (s a) (by simp)
    (fun i hi => (does_inc _ _).cast (by
      funext j; simp only [update_apply]; grind))
  have e : update (update s o (s o + (s a - s a))) a (s a) = s := by
    funext j; simp only [update_apply]; grind
  simp only [e] at this
  simpa using this

lemma does_copy {a o b : ℕ} (h : a ≠ o) (h1 : a ≠ b) (h2 : o ≠ b) (s : ℕ → ℕ) (hb : s b = 0) :
    Does (.seq (.loop a (.seq (.inc o) (.inc b))) (.loop b (.inc a))) s
      (update s o (s o + s a)) := by
  have := does_loopn (r := a) (p := .seq (.inc o) (.inc b))
    (fun i => update (update (update s o (s o + (s a - i))) b (s a - i)) a i) (s a) (by simp)
    (fun i hi => (does_seq (does_inc _ _) (does_inc _ _)).cast (by
      funext j; simp only [update_apply]; grind))
  have e : update (update (update s o (s o + (s a - s a))) b (s a - s a)) a (s a) = s := by
    funext j; simp only [update_apply]; grind
  simp only [e] at this
  refine (does_seq this (does_move (Ne.symm h1) _)).cast ?_
  funext j; simp only [update_apply]; grind

/-- `f` is computed by a program from any input registers into any output register,
with every register from `b` on as clean scratch space. -/
def Imp {n : ℕ} (f : List.Vector ℕ n → ℕ) : Prop :=
  ∀ (ins : Fin n → ℕ) (o b : ℕ), (∀ i, ins i < b) → o < b → (∀ i, ins i ≠ o) →
    ∃ p, ∀ s : ℕ → ℕ, s o = 0 → (∀ j, b ≤ j → s j = 0) →
      Does p s (update s o (f (List.Vector.ofFn fun i => s (ins i))))

lemma clear_many (b k : ℕ) :
    ∃ p, ∀ s : ℕ → ℕ, Does p s (fun j => if b ≤ j ∧ j < b + k then 0 else s j) := by
  induction k with
  | zero => exact ⟨.nop, fun s => (does_nop s).cast (by funext j; grind)⟩
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨.seq p (.loop (b+k) .nop), fun s => (does_seq (hp s) (does_clear _ _)).cast ?_⟩
    funext j; simp only [update_apply]; grind

def ext {m n : ℕ} (g : Fin n → List.Vector ℕ m → ℕ) (v : List.Vector ℕ m) (i : ℕ) : ℕ :=
  if h : i < n then g ⟨i, h⟩ v else 0

lemma comp_many {m n : ℕ} (g : Fin n → List.Vector ℕ m → ℕ) (hg : ∀ i, Imp (g i))
    (ins : Fin m → ℕ) (b : ℕ) (hi : ∀ i, ins i < b) (k : ℕ) (hk : k ≤ n) :
    ∃ p, ∀ s : ℕ → ℕ, (∀ j, b ≤ j → s j = 0) → Does p s (fun j =>
      if b ≤ j ∧ j < b + k then ext g (List.Vector.ofFn fun i => s (ins i)) (j - b) else s j) := by
  induction k with
  | zero => exact ⟨.nop, fun s _ => (does_nop s).cast (by funext j; grind)⟩
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih (by omega)
    obtain ⟨q, hq⟩ := hg ⟨k, hk⟩ ins (b + k) (b + n) (fun i => by have := hi i; omega) (by omega)
      (fun i => by have := hi i; omega)
    refine ⟨.seq p q, fun s hs => (does_seq (hp s hs) (hq _ ?_ ?_)).cast ?_⟩
    · rw [if_neg (by omega)]; exact hs _ (by omega)
    · intro j hj
      rw [if_neg (by omega)]; exact hs _ (by omega)
    · have e : ∀ i, (if b ≤ ins i ∧ ins i < b + k then
          ext g (List.Vector.ofFn fun i => s (ins i)) (ins i - b) else s (ins i)) = s (ins i) :=
        fun i => if_neg (by have := hi i; omega)
      simp only [e]
      have e2 : g ⟨k, hk⟩ (List.Vector.ofFn fun i => s (ins i))
          = ext g (List.Vector.ofFn fun i => s (ins i)) k := by
        rw [ext, dif_pos (show k < n from hk)]
      rw [e2]
      funext j
      simp only [update_apply]
      grind

lemma imp_comp {m n : ℕ} {f : List.Vector ℕ n → ℕ} (g : Fin n → List.Vector ℕ m → ℕ)
    (hf : Imp f) (hg : ∀ i, Imp (g i)) : Imp fun a => f (List.Vector.ofFn fun i => g i a) := by
  intro ins o b hi ho hne
  obtain ⟨p, hp⟩ := comp_many g hg ins b hi n le_rfl
  obtain ⟨q, hq⟩ := hf (fun i : Fin n => b + i) o (b + n) (fun i => by have := i.2; omega)
    (by omega) (fun i => by omega)
  obtain ⟨c, hc⟩ := clear_many b n
  refine ⟨.seq p (.seq q c), fun s h0 hs =>
    (does_seq (hp s hs) (does_seq (hq _ ?_ ?_) (hc _))).cast ?_⟩
  · rw [if_neg (by omega)]; exact h0
  · intro j hj
    rw [if_neg (by omega)]; exact hs _ (by omega)
  · have e : ∀ i : Fin n, (if b ≤ b + (i:ℕ) ∧ b + (i:ℕ) < b + n then
        ext g (List.Vector.ofFn fun i => s (ins i)) (b + (i:ℕ) - b) else s (b + (i:ℕ)))
        = g i (List.Vector.ofFn fun i => s (ins i)) := by
      intro i
      rw [if_pos (by have := i.2; omega), Nat.add_sub_cancel_left, ext, dif_pos i.2]
    simp only [e]
    funext j
    simp only [update_apply]
    by_cases hj : b ≤ j ∧ j < b + n
    · rw [if_pos hj, if_neg (by omega), hs j hj.1]
    · rw [if_neg hj, if_neg hj]

lemma imp_prec {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n+2) → ℕ}
    (hf : Imp f) (hg : Imp g) : Imp fun v : List.Vector ℕ (n + 1) =>
      v.head.rec (f v.tail) fun y IH => g (y ::ᵥ IH ::ᵥ v.tail) := by
  intro ins o b hi ho hne
  obtain ⟨pf, hpf⟩ := hf (fun i => ins i.succ) (b+2) (b+4)
    (fun i => by have := hi i.succ; omega) (by omega) (fun i => by have := hi i.succ; omega)
  obtain ⟨pg, hpg⟩ := hg (Fin.cons (b+1) (Fin.cons (b+2) fun i => ins i.succ)) (b+3) (b+4)
    (by
      refine Fin.cases ?_ (Fin.cases ?_ ?_)
      · simp
      · simp
      · intro i; have := hi i.succ; simp only [Fin.cons_succ]; omega)
    (by omega)
    (by
      refine Fin.cases ?_ (Fin.cases ?_ ?_)
      · simp
      · simp
      · intro i; have := hi i.succ; simp only [Fin.cons_succ]; omega)
  have h0b := hi 0
  have h0o := hne 0
  refine ⟨.seq pf (.seq (.seq (.loop (ins 0) (.seq (.inc b) (.inc (b+3)))) (.loop (b+3) (.inc (ins 0))))
    (.seq (.loop b (.seq pg (.seq (.loop (b+2) .nop) (.seq (.loop (b+3) (.inc (b+2))) (.inc (b+1))))))
      (.seq (.loop (b+1) .nop) (.loop (b+2) (.inc o))))), ?_⟩
  intro s hso hs
  have ev : List.Vector.ofFn (fun i => s (ins i))
      = s (ins 0) ::ᵥ List.Vector.ofFn (fun i => s (ins i.succ)) := rfl
  simp only [ev, List.Vector.head_cons, List.Vector.tail_cons]
  generalize hw : List.Vector.ofFn (fun i => s (ins i.succ)) = w
  generalize hH : s (ins 0) = H
  let R : ℕ → ℕ := fun i => Nat.rec (f w) (fun y IH => g (y ::ᵥ IH ::ᵥ w)) i
  have hR0 : R 0 = f w := rfl
  have hRs : ∀ i, R (i+1) = g (i ::ᵥ R i ::ᵥ w) := fun i => rfl
  change Does _ s (update s o (R H))
  have s0 := hs b (by omega)
  have s1 := hs (b+1) (by omega)
  have s2 := hs (b+2) (by omega)
  have s3 := hs (b+3) (by omega)
  let S : ℕ → ℕ → ℕ := fun i j =>
    if j = b then i else if j = b+1 then H - i else if j = b+2 then R (H-i) else s j
  have k1 : Does pf s (update s (b+2) (f w)) := by
    have := hpf s s2 (fun j hj => hs j (by omega))
    rwa [hw] at this
  have k2 : Does (.seq (.loop (ins 0) (.seq (.inc b) (.inc (b+3)))) (.loop (b+3) (.inc (ins 0))))
      (update s (b+2) (f w)) (S H) := by
    refine (does_copy (by omega) (by omega) (by omega) _ ?_).cast ?_
    · rw [update_of_ne (by omega)]; exact s3
    · funext j
      simp only [update_apply, S]
      grind
  have k3 : ∀ i < H, Does (.seq pg (.seq (.loop (b+2) .nop)
      (.seq (.loop (b+3) (.inc (b+2))) (.inc (b+1))))) (update (S (i+1)) b i) (S i) := by
    intro i hiH
    have q := hpg (update (S (i+1)) b i) (by simp [S, s3])
      (fun j hj => by
        simp only [update_apply, S]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact hs j (by omega))
    have ew : List.Vector.ofFn (fun x : Fin (n+2) => update (S (i+1)) b i
        ((Fin.cons (b+1) (Fin.cons (b+2) fun i => ins i.succ) : Fin (n+2) → ℕ) x))
        = (H - (i+1)) ::ᵥ R (H - (i+1)) ::ᵥ w := by
      have e1 : update (S (i+1)) b i (b+1) = H - (i+1) := by simp [S]
      have e2 : update (S (i+1)) b i (b+2) = R (H - (i+1)) := by simp [S]
      have e3 : ∀ x : Fin n, update (S (i+1)) b i (ins x.succ) = s (ins x.succ) := by
        intro x
        have := hi x.succ
        simp only [update_apply, S]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      change update (S (i+1)) b i (b+1) ::ᵥ update (S (i+1)) b i (b+2) ::ᵥ
        List.Vector.ofFn (fun x : Fin n => update (S (i+1)) b i (ins x.succ)) = _
      simp only [e1, e2, e3, hw]
    rw [ew, ← hRs, show H - (i+1) + 1 = H - i by omega] at q
    refine (does_seq q (does_seq (does_clear _ _)
      (does_seq (does_move (by omega) _) (does_inc _ _)))).cast ?_
    funext j
    simp only [update_apply, S]
    grind
  have k4 := does_loopn (r := b) S H (fun i _ => by simp [S]) k3
  refine (does_seq k1 (does_seq k2 (does_seq k4 (does_seq (does_clear _ _)
    (does_move (by omega) _))))).cast ?_
  funext j
  simp only [update_apply, S]
  grind

theorem imp_all {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) : Imp f := by
  induction hf with
  | zero =>
    intro ins o b _ _ _
    exact ⟨.nop, fun s h0 _ => (does_nop s).cast (by
      change s = update s o 0
      rw [← h0, update_eq_self])⟩
  | succ =>
    intro ins o b hi ho hne
    have := hi 0
    refine ⟨.seq (.seq (.loop (ins 0) (.seq (.inc o) (.inc b))) (.loop b (.inc (ins 0)))) (.inc o),
      fun s h0 hs => (does_seq (does_copy (hne 0) (by omega) (by omega) s (hs b le_rfl))
        (does_inc _ _)).cast ?_⟩
    change _ = update s o (s (ins 0) + 1)
    simp [h0]
  | get i =>
    intro ins o b hi ho hne
    have := hi i
    refine ⟨.seq (.loop (ins i) (.seq (.inc o) (.inc b))) (.loop b (.inc (ins i))),
      fun s h0 hs => (does_copy (hne i) (by omega) (by omega) s (hs b le_rfl)).cast ?_⟩
    change _ = update s o ((List.Vector.ofFn fun i => s (ins i)).get i)
    rw [List.Vector.get_ofFn, h0, zero_add]
  | comp g _ _ hf hg => exact imp_comp g hf hg
  | prec _ _ hf hg => exact imp_prec hf hg

lemma mstep_nil (s : ℕ → ℕ) (n : ℕ) : mstep^[n] ([], s) = ([], s) := iterate_fixed rfl n

lemma mstep_shift {c c' : List Prog × (ℕ → ℕ)} {a t : ℕ} (h : mstep^[a] c = c') (hc : c'.1 ≠ [])
    (ht : (mstep^[t] c).1 = []) : a ≤ t ∧ mstep^[t] c = mstep^[t - a] c' := by
  have hle : a ≤ t := by
    by_contra hlt
    apply hc
    rw [← h, show a = (a - t) + t by omega, iterate_add_apply]
    generalize mstep^[t] c = d at ht
    obtain ⟨k, u⟩ := d
    change k = [] at ht
    subst ht
    rw [mstep_nil]
  refine ⟨hle, ?_⟩
  conv_lhs => rw [show t = (t - a) + a by omega, iterate_add_apply, h]

lemma mstep_uniq {c : List Prog × (ℕ → ℕ)} {a t : ℕ} {u : ℕ → ℕ} (h : mstep^[a] c = ([], u))
    (ht : (mstep^[t] c).1 = []) : mstep^[t] c = ([], u) := by
  rcases le_total a t with hl | hl
  · rw [show t = (t - a) + a by omega, iterate_add_apply, h, mstep_nil]
  · have h2 : mstep^[a] c = mstep^[t] c := by
      rw [show a = (a - t) + t by omega, iterate_add_apply]
      generalize mstep^[t] c = d at ht
      obtain ⟨k, u⟩ := d
      change k = [] at ht
      subst ht
      rw [mstep_nil]
    rw [← h2, h]

/-- Registers during the search: 1 and 2 hold the input, 3 the fuel, 4 the flag. -/
def stS (e n k f : ℕ) : ℕ → ℕ := fun j =>
  if j = 1 then e else if j = 2 then n else if j = 3 then k else if j = 4 then f else 0
def stI (e n : ℕ) : ℕ → ℕ := fun j => if j = 1 then e else if j = 2 then n else 0
def stO (y : ℕ) : ℕ → ℕ := fun j => if j = 0 then y else 0

def ptail (pg : Prog) : Prog := .seq pg (.seq (.loop 1 .nop) (.seq (.loop 2 .nop) (.loop 3 .nop)))
def ploop (pf : Prog) : Prog := .loop 4 (.seq (.inc 3) pf)
def pmain (pf pg : Prog) : Prog := .seq pf (.seq (ploop pf) (ptail pg))

/-- Unbounded search: raise the fuel until `ev` gives a value, then print it and clean up. -/
lemma search_loop {pf pg : Prog} {ev : ℕ → Option ℕ} {e n : ℕ} (f1 : ℕ → ℕ)
    (h1 : ∀ k, ev k = none → f1 k = 1) (h0 : ∀ k y, ev k = some y → f1 k = 0)
    (hpf : ∀ s : ℕ → ℕ, s 1 = e → s 2 = n → s 4 = 0 → (∀ j, 5 ≤ j → s j = 0) →
      Does pf s (update s 4 (f1 (s 3))))
    (hpg : ∀ (s : ℕ → ℕ) y, s 1 = e → s 2 = n → ev (s 3) = some y → s 0 = 0 →
      (∀ j, 5 ≤ j → s j = 0) → Does pg s (update s 0 y))
    (huniq : ∀ k k' y z, ev k = some y → ev k' = some z → y = z) :
    (∀ k y, ev k = some y → ∃ t, mstep^[t] ([pmain pf pg], stI e n) = ([], stO y)) ∧
    (∀ t, (mstep^[t] ([pmain pf pg], stI e n)).1 = [] →
      ∃ k y, ev k = some y ∧ mstep^[t] ([pmain pf pg], stI e n) = ([], stO y)) := by
  have d0 : Does pf (stI e n) (stS e n 0 (f1 0)) := by
    refine (hpf _ (by simp [stI]) (by simp [stI]) (by simp [stI])
      (fun j hj => by simp only [stI]; grind)).cast ?_
    have : stI e n 3 = 0 := by simp [stI]
    rw [this]
    generalize f1 0 = v
    funext j; simp only [update_apply, stI, stS]; grind
  have dn : ∀ k v, Does (.seq (.inc 3) pf) (update (stS e n k v) 4 0) (stS e n (k+1) (f1 (k+1))) := by
    intro k v
    refine (does_seq (does_inc _ _) (hpf _ ?_ ?_ ?_ ?_)).cast ?_
    · simp [stS]
    · simp [stS]
    · simp
    · intro j hj; simp only [update_apply, stS]; grind
    · have : update (update (stS e n k v) 4 0) 3 (update (stS e n k v) 4 0 3 + 1) 3 = k + 1 := by
        simp [stS]
      rw [this]
      generalize f1 (k+1) = w
      funext j; simp only [update_apply, stS]; grind
  have dt : ∀ k y, ev k = some y → Does (ptail pg) (stS e n k 0) (stO y) := by
    intro k y hy
    refine (does_seq (hpg _ y (by simp [stS]) (by simp [stS]) (by simpa [stS] using hy)
      (by simp [stS]) ?_) (does_seq (does_clear _ _)
      (does_seq (does_clear _ _) (does_clear _ _)))).cast ?_
    · intro j hj; simp only [stS]; grind
    · funext j; simp only [update_apply, stS, stO]; grind
  have hstop : ∀ k y, ev k = some y →
      ∃ t, mstep^[t] ([ploop pf, ptail pg], stS e n k (f1 k)) = ([], stO y) := by
    intro k y hy
    rw [h0 k y hy]
    obtain ⟨b, hb⟩ := does_loop0 (p := .seq (.inc 3) pf)
      (show stS e n k 0 4 = 0 by simp [stS]) [ptail pg]
    obtain ⟨c, hc⟩ := dt k y hy []
    exact ⟨c + b, by rw [iterate_add_apply, ploop, hb, hc]⟩
  have hgo : ∀ k, ev k = none → ∃ t, mstep^[t+1] ([ploop pf, ptail pg], stS e n k (f1 k))
      = ([ploop pf, ptail pg], stS e n (k+1) (f1 (k+1))) := by
    intro k hk
    rw [h1 k hk]
    obtain ⟨a, ha⟩ := dn k 1 [ploop pf, ptail pg]
    refine ⟨a, ?_⟩
    rw [iterate_succ_apply]
    have : mstep ([ploop pf, ptail pg], stS e n k 1)
        = (.seq (.inc 3) pf :: [ploop pf, ptail pg], update (stS e n k 1) 4 0) := by
      simp [mstep, ploop, stS]
    rw [this, ha]
  obtain ⟨a0, ha0⟩ := d0 [.seq (ploop pf) (ptail pg)]
  have hinit : mstep^[1 + (a0 + 1)] ([pmain pf pg], stI e n)
      = ([ploop pf, ptail pg], stS e n 0 (f1 0)) := by
    rw [iterate_add_apply, iterate_succ_apply]
    change mstep^[1] (mstep^[a0] ([pf, .seq (ploop pf) (ptail pg)], stI e n)) = _
    rw [ha0]; rfl
  constructor
  · intro k0 y hk0
    have key : ∀ d k, k + d = k0 →
        ∃ t, mstep^[t] ([ploop pf, ptail pg], stS e n k (f1 k)) = ([], stO y) := by
      intro d
      induction d with
      | zero => intro k hk; subst hk; exact hstop k y hk0
      | succ d ih =>
        intro k hk
        cases hek : ev k with
        | some z =>
          obtain rfl := huniq _ _ _ _ hek hk0
          exact hstop k z hek
        | none =>
          obtain ⟨t, ht⟩ := hgo k hek
          obtain ⟨u, hu⟩ := ih (k+1) (by omega)
          exact ⟨u + (t+1), by rw [iterate_add_apply, ht, hu]⟩
    obtain ⟨t, ht⟩ := key k0 0 (by omega)
    exact ⟨t + (1 + (a0 + 1)), by rw [iterate_add_apply, hinit, ht]⟩
  · have key : ∀ t k, (mstep^[t] ([ploop pf, ptail pg], stS e n k (f1 k))).1 = [] →
        ∃ k' y, ev k' = some y ∧
          mstep^[t] ([ploop pf, ptail pg], stS e n k (f1 k)) = ([], stO y) := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro k hk
        cases hek : ev k with
        | some z =>
          obtain ⟨a, ha⟩ := hstop k z hek
          exact ⟨k, z, hek, mstep_uniq ha hk⟩
        | none =>
          obtain ⟨a, ha⟩ := hgo k hek
          obtain ⟨h1, h2⟩ := mstep_shift ha (by simp) hk
          rw [h2] at hk ⊢
          exact ih _ (by omega) _ hk
    intro t ht
    obtain ⟨h1, h2⟩ := mstep_shift hinit (by simp) ht
    rw [h2] at ht ⊢
    exact key _ _ ht

/-- Bounded evaluation, the arguments being fuel, code number and argument. -/
def evl (v : List.Vector ℕ 3) : Option ℕ :=
  Nat.Partrec.Code.evaln (v.get 0) (Nat.Partrec.Code.ofNatCode (v.get 1)) (v.get 2)

lemma primrec_evl : Primrec evl :=
  Nat.Partrec.Code.primrec_evaln.comp
    ((Primrec.pair (Primrec.vector_get.comp .id (.const 0))
      ((Primrec.ofNat Nat.Partrec.Code).comp (Primrec.vector_get.comp .id (.const 1)))).pair
      (Primrec.vector_get.comp .id (.const 2)))

lemma evl_at (s : ℕ → ℕ) : evl (List.Vector.ofFn fun i => s ((![3, 1, 2] : Fin 3 → ℕ) i))
    = Nat.Partrec.Code.evaln (s 3) (Nat.Partrec.Code.ofNatCode (s 1)) (s 2) := by
  simp only [evl, List.Vector.get_ofFn, Matrix.cons_val]

/-- One fixed loop program that evaluates every code: the code number is read from register 1, the
argument from register 2, the value is left in register 0, and all other registers end at zero. -/
theorem prog_universal : ∃ p : Prog, ∀ e n : ℕ,
    (∀ y ∈ (Nat.Partrec.Code.ofNatCode e).eval n, ∃ t,
      mstep^[t] ([p], stI e n) = ([], stO y)) ∧
    (∀ t, (mstep^[t] ([p], stI e n)).1 = [] →
      ∃ y ∈ (Nat.Partrec.Code.ofNatCode e).eval n, mstep^[t] ([p], stI e n) = ([], stO y)) := by
  have hf1 : Primrec fun v => ((evl v).map fun _ => 0).getD 1 :=
    Primrec.option_getD.comp (Primrec.option_map primrec_evl (Primrec.const 0).to₂)
      (Primrec.const 1)
  have hg1 : Primrec fun v => (evl v).getD 0 :=
    Primrec.option_getD.comp primrec_evl (Primrec.const 0)
  have b1 : ∀ i, (![3, 1, 2] : Fin 3 → ℕ) i < 5 := by decide
  have b2 : ∀ i, (![3, 1, 2] : Fin 3 → ℕ) i ≠ 4 := by decide
  have b3 : ∀ i, (![3, 1, 2] : Fin 3 → ℕ) i ≠ 0 := by decide
  obtain ⟨pf, hpf⟩ := imp_all (Nat.Primrec'.prim_iff.2 hf1) ![3, 1, 2] 4 5 b1 (by omega) b2
  obtain ⟨pg, hpg⟩ := imp_all (Nat.Primrec'.prim_iff.2 hg1) ![3, 1, 2] 0 5 b1 (by omega) b3
  refine ⟨pmain pf pg, fun e n => ?_⟩
  obtain ⟨c1, c2⟩ := search_loop (pf := pf) (pg := pg) (e := e) (n := n)
    (ev := fun k => Nat.Partrec.Code.evaln k (Nat.Partrec.Code.ofNatCode e) n)
    (fun k => ((Nat.Partrec.Code.evaln k (Nat.Partrec.Code.ofNatCode e) n).map fun _ => 0).getD 1)
    (fun k hk => by rw [hk]; rfl)
    (fun k y hk => by rw [hk]; rfl)
    (fun s s1 s2 s4 hs => by
      have := hpf s s4 hs
      beta_reduce at this ⊢
      rwa [evl_at, s1, s2] at this)
    (fun s y s1 s2 hy s0 hs => by
      have := hpg s s0 hs
      beta_reduce at this hy
      rwa [evl_at, s1, s2, hy] at this)
    (fun k k' y z h h' => Part.mem_unique (Nat.Partrec.Code.evaln_sound (Option.mem_def.2 h))
      (Nat.Partrec.Code.evaln_sound (Option.mem_def.2 h')))
  constructor
  · intro y hy
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.1 hy
    exact c1 k y hk
  · intro t ht
    obtain ⟨k, y, hk, h⟩ := c2 t ht
    exact ⟨y, Nat.Partrec.Code.evaln_sound (Option.mem_def.2 hk), h⟩

/-! Part C: a generalized Collatz map `m k + r ↦ c_r k + d_r` run by one cyclic tag system. -/

def ctsStep (P : List (List Bool)) : ℕ × List Bool → ℕ × List Bool
  | (i, []) => (i, [])
  | (i, b :: w) => ((i+1) % P.length, if b then w ++ P.getD i [] else w)

def zs (n : ℕ) : List Bool := List.replicate n false
/-- A block with a single one, after `a` zeros and before `b` zeros. -/
def blk (a b : ℕ) : List Bool := zs a ++ true :: zs b
def rep (n : ℕ) (u : List Bool) : List Bool := (List.replicate n u).flatten

lemma rep_zero (u : List Bool) : rep 0 u = [] := by simp [rep]
lemma rep_succ (n : ℕ) (u : List Bool) : rep (n+1) u = u ++ rep n u := by
  simp [rep, List.replicate_succ]
lemma rep_add (a b : ℕ) (u : List Bool) : rep (a+b) u = rep a u ++ rep b u := by
  induction a with
  | zero => simp [rep_zero]
  | succ a ih => rw [show a + 1 + b = (a + b) + 1 by omega, rep_succ, ih, rep_succ, List.append_assoc]
lemma rep_rep (k c : ℕ) (u : List Bool) : rep k (rep c u) = rep (c*k) u := by
  induction k with
  | zero => simp [rep_zero]
  | succ k ih => rw [rep_succ, ih, ← rep_add]; congr 1; ring
lemma zs_add (a b : ℕ) : zs a ++ zs b = zs (a + b) := by simp [zs]
lemma rep_zs (k a : ℕ) : rep k (zs a) = zs (a*k) := by
  induction k with
  | zero => simp [rep_zero, zs]
  | succ k ih => rw [rep_succ, ih, zs_add]; congr 1; ring

/-! Positions of two adjacent ones. -/

def DD (w : List Bool) (i : ℕ) : Prop := w[i]? = some true ∧ w[i+1]? = some true
def Normal (u : List Bool) : Prop := ∀ i, ¬ DD (u ++ [true]) i

lemma dd_append {u v : List Bool} {i : ℕ} (hu : Normal u) (h : DD (u ++ v) i) :
    ∃ i', i = u.length + i' ∧ DD v i' := by
  obtain ⟨h1, h2⟩ := h
  by_cases hi : i < u.length
  · exfalso
    apply hu i
    refine ⟨by rw [List.getElem?_append_left hi] at h1 ⊢; exact h1, ?_⟩
    by_cases hj : i+1 < u.length
    · rw [List.getElem?_append_left hj] at h2 ⊢; exact h2
    · have : i + 1 = u.length := by omega
      rw [this]; simp
  · refine ⟨i - u.length, by omega, ?_⟩
    rw [List.getElem?_append_right (by omega)] at h1 h2
    exact ⟨h1, by rwa [show i - u.length + 1 = i + 1 - u.length by omega]⟩

lemma dd_cons {a : Bool} {v : List Bool} {i : ℕ} : DD (a :: v) (i+1) ↔ DD v i := by
  simp [DD]

lemma normal_no_dd {u : List Bool} (hu : Normal u) (i : ℕ) : ¬ DD u i := by
  intro h
  rw [← List.append_nil u] at h
  obtain ⟨i', _, h'⟩ := dd_append hu h
  simp [DD] at h'

lemma normal_append {u v : List Bool} (hu : Normal u) (hv : Normal v) : Normal (u ++ v) := by
  intro i h
  rw [List.append_assoc] at h
  obtain ⟨i', _, h'⟩ := dd_append hu h
  exact hv i' h'

lemma normal_zs (n : ℕ) : Normal (zs n) := by
  rintro i ⟨h1, h2⟩
  by_cases hi : i < n
  · rw [List.getElem?_append_left (by simpa [zs] using hi)] at h1
    simp [zs, List.getElem?_replicate] at h1
  · rw [List.getElem?_eq_none (by simp [zs]; omega)] at h2
    cases h2

lemma normal_nil : Normal [] := normal_zs 0

lemma normal_blk {a b : ℕ} (hb : 0 < b) : Normal (blk a b) := by
  refine normal_append (normal_zs a) ?_
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  intro i h
  cases i with
  | zero => simp [DD, zs, List.replicate_succ] at h
  | succ i => exact normal_zs (c+1) i (dd_cons.1 h)

lemma normal_rep {u : List Bool} (hu : Normal u) (n : ℕ) : Normal (rep n u) := by
  induction n with
  | zero => rw [rep_zero]; exact normal_nil
  | succ n ih => rw [rep_succ]; exact normal_append hu ih

/-- The output word: two ones, `a` zeros, two ones. -/
def outw (a : ℕ) : List Bool := true :: true :: (zs a ++ [true, true])

lemma outw_dd {a : ℕ} {W : List Bool} (h : outw a <:+: W) : ∃ i, DD W i ∧ DD W (i + (a + 2)) := by
  obtain ⟨X, Y, rfl⟩ := h
  have g : ∀ k, (X ++ outw a ++ Y)[X.length + k]? = (outw a ++ Y)[k]? := by
    intro k
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  have g2 : ∀ k, (outw a ++ Y)[a + 2 + k]? = (true :: true :: Y)[k]? := by
    intro k
    have : outw a ++ Y = (true :: true :: zs a) ++ (true :: true :: Y) := by simp [outw]
    rw [this, List.getElem?_append_right (by simp [zs])]
    congr 1
    simp [zs]
  refine ⟨X.length, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have := g 0; rw [Nat.add_zero] at this; rw [this]; simp [outw]
  · rw [g]; simp [outw]
  · rw [g]; have := g2 0; rw [Nat.add_zero] at this; rw [this]; simp
  · rw [Nat.add_assoc, g, g2]; simp

lemma normal_no_out {a : ℕ} {W : List Bool} (h : Normal W) : ¬ outw a <:+: W := by
  intro h'
  obtain ⟨i, h1, _⟩ := outw_dd h'
  exact normal_no_dd h i h1

lemma final_out {a b : ℕ} {U V : List Bool} (hU : Normal U) (hV : Normal (false :: V)) (ha : 0 < a)
    (h : outw b <:+: U ++ (true :: true :: (zs a ++ (true :: true :: false :: V)))) : b = a := by
  have key : ∀ i, DD (U ++ (true :: true :: (zs a ++ (true :: true :: false :: V)))) i →
      i = U.length ∨ i = U.length + a + 2 := by
    intro i hi
    obtain ⟨j, rfl, hj⟩ := dd_append hU hi
    rcases j with _ | _ | j
    · left; rfl
    · obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
      simp [DD, zs, List.replicate_succ] at hj
    · have hj := dd_cons.1 (dd_cons.1 hj)
      obtain ⟨l, hl, hl2⟩ := dd_append (normal_zs a) hj
      rcases l with _ | _ | l
      · right; simp [zs] at hl; omega
      · simp [DD] at hl2
      · exact absurd (dd_cons.1 (dd_cons.1 hl2)) (normal_no_dd hV _)
  obtain ⟨i, h1, h2⟩ := outw_dd h
  have k1 := key _ h1
  have k2 := key _ h2
  omega

/-! Runs whose intermediate words all satisfy `Q`. -/

def Run (P : List (List Bool)) (Q : List Bool → Prop) (k : ℕ) (x y : ℕ × List Bool) : Prop :=
  ∃ t, k ≤ t ∧ (ctsStep P)^[t] x = y ∧ ∀ s < t, Q ((ctsStep P)^[s] x).2

lemma Run.refl {P : List (List Bool)} {Q : List Bool → Prop} (x : ℕ × List Bool) : Run P Q 0 x x :=
  ⟨0, le_rfl, rfl, by simp⟩

lemma Run.trans {P : List (List Bool)} {Q : List Bool → Prop} {a b c : ℕ} {x y z : ℕ × List Bool}
    (h : c ≤ a + b) (h1 : Run P Q a x y) (h2 : Run P Q b y z) : Run P Q c x z := by
  obtain ⟨t, ht, e, hq⟩ := h1
  obtain ⟨t', ht', e', hq'⟩ := h2
  refine ⟨t' + t, by omega, by rw [iterate_add_apply, e, e'], fun s hs => ?_⟩
  by_cases hst : s < t
  · exact hq s hst
  · rw [show s = (s - t) + t by omega, iterate_add_apply, e]
    exact hq' _ (by omega)

lemma Run.one {P : List (List Bool)} {Q : List Bool → Prop} {x y : ℕ × List Bool} (hQ : Q x.2)
    (h : ctsStep P x = y) : Run P Q 1 x y :=
  ⟨1, le_rfl, h, fun s hs => by obtain rfl : s = 0 := by omega
                                exact hQ⟩

section
variable {P : List (List Bool)} {L : ℕ} {Q : List Bool → Prop}

lemma run_zs (hL : P.length = L) (hQ : ∀ a b, a <:+: b → Q b → Q a) (n i : ℕ) (w : List Bool)
    (h : Q (zs n ++ w)) : Run P Q 0 (i % L, zs n ++ w) ((i+n) % L, w) := by
  induction n generalizing i with
  | zero => exact Run.refl _
  | succ n ih =>
    have e : zs (n+1) ++ w = false :: (zs n ++ w) := by simp [zs, List.replicate_succ]
    rw [e] at h ⊢
    refine Run.trans (a := 1) (b := 0) (by omega) (Run.one (y := ((i+1) % L, zs n ++ w)) h ?_) ?_
    · simp [ctsStep, hL]
    · rw [show i + (n+1) = (i+1) + n by omega]
      exact ih (i+1) (hQ _ _ ⟨[false], [], by simp⟩ h)

lemma run_one (hL : P.length = L) (i : ℕ) (w : List Bool) (h : Q (true :: w)) :
    Run P Q 1 (i % L, true :: w) ((i+1) % L, w ++ P.getD (i % L) []) :=
  Run.one h (by simp [ctsStep, hL])

lemma run_blk (hL : P.length = L) (hQ : ∀ a b, a <:+: b → Q b → Q a) (a b i : ℕ) (w : List Bool)
    (h : Q (blk a b ++ w ++ P.getD ((i+a) % L) [])) :
    Run P Q 1 (i % L, blk a b ++ w) ((i+a+1+b) % L, w ++ P.getD ((i+a) % L) []) := by
  generalize hp : P.getD ((i+a) % L) [] = p at h ⊢
  have e : blk a b ++ w = zs a ++ (true :: (zs b ++ w)) := by simp [blk]
  rw [e] at h ⊢
  refine Run.trans (a := 0) (b := 1) (by omega) (run_zs hL hQ a i _ (hQ _ _ ⟨[], p, by simp⟩ h)) ?_
  refine Run.trans (a := 1) (b := 0) (by omega)
    (run_one hL (i+a) _ (hQ _ _ ⟨zs a, p, by simp⟩ h)) ?_
  rw [hp, List.append_assoc]
  exact run_zs hL hQ b (i+a+1) _ (hQ _ _ ⟨zs a ++ [true], [], by simp⟩ h)

end

/-! The concrete system. -/

def bA : List Bool := blk 0 7
def bE (m : ℕ) : List Bool := blk 1 (8*m-2)
def bB (m : ℕ) : List Bool := blk 2 (8*m-3)

def prod (m h : ℕ) (cf df : ℕ → ℕ) (i : ℕ) : List Bool :=
  if i % 8 = 0 then (if i/8+1 = m then bB m else [])
  else if i % 8 = 1 then
    (if i/8 = h then blk 3 1 ++ (true :: true :: zs (8*(m-h)-7)) else blk 3 (8*(m-i/8)-4))
  else if i % 8 = 2 then (if i/8 = h then zs (8*m) else rep (cf (i/8)) bA)
  else if i % 8 = 3 then
    (if i/8 = h then zs 5 ++ (true :: true :: zs (8*m-7)) ++ bE m else rep (df (i/8)) bA ++ bE m)
  else []

def PP (m h : ℕ) (cf df : ℕ → ℕ) : List (List Bool) := (List.range (8*m)).map (prod m h cf df)

section
variable {m h : ℕ} {cf df : ℕ → ℕ} {Q : List Bool → Prop}

lemma len_PP : (PP m h cf df).length = 8*m := by simp [PP]

lemma get_PP {j s : ℕ} (hj : j < m) (hs : s < 8) :
    (PP m h cf df).getD ((8*j+s) % (8*m)) [] = prod m h cf df (8*j+s) := by
  have h1 : 8*j+s < 8*m := by omega
  rw [Nat.mod_eq_of_lt h1]
  simp [PP, List.getD_eq_getElem?_getD, h1]

lemma prod_eq {j s : ℕ} (hs : s < 8) : prod m h cf df (8*j+s) =
  if s = 0 then (if j+1 = m then bB m else [])
  else if s = 1 then
    (if j = h then blk 3 1 ++ (true :: true :: zs (8*(m-h)-7)) else blk 3 (8*(m-j)-4))
  else if s = 2 then (if j = h then zs (8*m) else rep (cf j) bA)
  else if s = 3 then
    (if j = h then zs 5 ++ (true :: true :: zs (8*m-7)) ++ bE m else rep (df j) bA ++ bE m)
  else [] := by
  have h1 : (8*j+s) % 8 = s := by omega
  have h2 : (8*j+s) / 8 = j := by omega
  rw [prod, h1, h2]

lemma get0 {j : ℕ} (hj : j < m) : (PP m h cf df).getD ((8*j+0) % (8*m)) [] =
    if j+1 = m then bB m else [] := (get_PP hj (by omega)).trans ((prod_eq (by omega)).trans rfl)
lemma get1 {j : ℕ} (hj : j < m) : (PP m h cf df).getD ((8*j+1) % (8*m)) [] =
    if j = h then blk 3 1 ++ (true :: true :: zs (8*(m-h)-7)) else blk 3 (8*(m-j)-4) :=
  (get_PP hj (by omega)).trans ((prod_eq (by omega)).trans rfl)
lemma get2 {j : ℕ} (hj : j < m) : (PP m h cf df).getD ((8*j+2) % (8*m)) [] =
    if j = h then zs (8*m) else rep (cf j) bA :=
  (get_PP hj (by omega)).trans ((prod_eq (by omega)).trans rfl)
lemma get3 {j : ℕ} (hj : j < m) : (PP m h cf df).getD ((8*j+3) % (8*m)) [] =
    if j = h then zs 5 ++ (true :: true :: zs (8*m-7)) ++ bE m else rep (df j) bA ++ bE m :=
  (get_PP hj (by omega)).trans ((prod_eq (by omega)).trans rfl)
lemma get5 {j : ℕ} (hj : j < m) : (PP m h cf df).getD ((8*j+5) % (8*m)) [] = [] :=
  (get_PP hj (by omega)).trans ((prod_eq (by omega)).trans rfl)
lemma get6 {j : ℕ} (hj : j < m) : (PP m h cf df).getD ((8*j+6) % (8*m)) [] = [] :=
  (get_PP hj (by omega)).trans ((prod_eq (by omega)).trans rfl)

lemma passA (hQ : ∀ a b, a <:+: b → Q b → Q a) (x j : ℕ) (w : List Bool) (hj : j < m)
    (hh : Q (rep x bA ++ w ++ rep ((j+x)/m) (bB m))) :
    Run (PP m h cf df) Q 0 ((8*j) % (8*m), rep x bA ++ w)
      ((8*(j+x)) % (8*m), w ++ rep ((j+x)/m) (bB m)) := by
  induction x generalizing j w with
  | zero =>
    rw [Nat.add_zero, Nat.div_eq_of_lt hj, rep_zero, rep_zero, List.append_nil]
    exact Run.refl _
  | succ x ih =>
    have g := get0 (h := h) (cf := cf) (df := df) hj
    rw [rep_succ, List.append_assoc] at hh ⊢
    by_cases hjm : j + 1 = m
    · rw [if_pos hjm] at g
      have e : (j + (x+1)) / m = (0 + x)/m + 1 := by
        rw [show j + (x+1) = (0 + x) + m by omega, Nat.add_div_right _ (by omega)]
      rw [e, rep_succ] at hh ⊢
      have r := run_blk (P := PP m h cf df) (Q := Q) len_PP hQ 0 7 (8*j) (rep x bA ++ w)
        (by rw [g]; exact hQ _ _ ⟨[], rep ((0+x)/m) (bB m), by simp [bA]⟩ hh)
      rw [g] at r
      refine Run.trans (a := 1) (b := 0) (by omega) r ?_
      have i := ih 0 (w ++ bB m) (by omega) (hQ _ _ ⟨bA, [], by simp⟩ hh)
      rw [show (8*j+0+1+7) % (8*m) = (8*0) % (8*m) by
        rw [show 8*j+0+1+7 = 8*0 + 8*m by omega, Nat.add_mod_right],
        show (8*(j+(x+1))) % (8*m) = (8*(0+x)) % (8*m) by
        rw [show 8*(j+(x+1)) = 8*(0+x) + 8*m by omega, Nat.add_mod_right]]
      simpa only [List.append_assoc] using i
    · rw [if_neg hjm] at g
      have r := run_blk (P := PP m h cf df) (Q := Q) len_PP hQ 0 7 (8*j) (rep x bA ++ w)
        (by rw [g]; exact hQ _ _ ⟨[], rep ((j+(x+1))/m) (bB m), by simp [bA]⟩ hh)
      rw [g, List.append_nil] at r
      refine Run.trans (a := 1) (b := 0) (by omega) r ?_
      rw [show j + (x+1) = (j+1) + x by omega] at hh ⊢
      exact ih (j+1) w (by omega) (hQ _ _ ⟨bA, [], by simp⟩ hh)

lemma passB (hQ : ∀ a b, a <:+: b → Q b → Q a) (k j : ℕ) (w U : List Bool) (hj : j < m)
    (hU : (PP m h cf df).getD ((8*j+2) % (8*m)) [] = U)
    (hh : Q (rep k (bB m) ++ w ++ rep k U)) :
    Run (PP m h cf df) Q 0 ((8*j) % (8*m), rep k (bB m) ++ w) ((8*j) % (8*m), w ++ rep k U) := by
  induction k generalizing w with
  | zero =>
    rw [rep_zero, rep_zero, List.append_nil]
    exact Run.refl _
  | succ k ih =>
    rw [rep_succ, rep_succ, List.append_assoc] at hh ⊢
    have r := run_blk (P := PP m h cf df) (Q := Q) len_PP hQ 2 (8*m-3) (8*j) (rep k (bB m) ++ w)
      (by rw [hU]; exact hQ _ _ ⟨[], rep k U, by simp [bB]⟩ hh)
    rw [hU, show (8*j+2+1+(8*m-3)) % (8*m) = (8*j) % (8*m) by
      rw [show 8*j+2+1+(8*m-3) = 8*j + 8*m by omega, Nat.add_mod_right]] at r
    refine Run.trans (a := 1) (b := 0) (by omega) r ?_
    have i := ih (w ++ U) (hQ _ _ ⟨bB m, [], by simp⟩ hh)
    simpa only [List.append_assoc] using i

lemma stage1 (hQ : ∀ a b, a <:+: b → Q b → Q a) (x : ℕ) (hm : 0 < m) (V U : List Bool)
    (hV : (PP m h cf df).getD ((8*(x%m)+1) % (8*m)) [] = V)
    (hU : (PP m h cf df).getD ((8*(x%m)+2) % (8*m)) [] = U)
    (hh : Q (rep x bA ++ bE m ++ rep (x/m) (bB m) ++ V ++ rep (x/m) U)) :
    Run (PP m h cf df) Q 1 (0, rep x bA ++ bE m) ((8*(x%m)) % (8*m), V ++ rep (x/m) U) := by
  have hr := Nat.mod_lt x hm
  have a := passA (h := h) (cf := cf) (df := df) hQ x 0 (bE m) hm
    (by rw [Nat.zero_add]; exact hQ _ _ ⟨[], V ++ rep (x/m) U, by simp⟩ hh)
  rw [Nat.zero_add, Nat.mul_zero, Nat.zero_mod,
    show (8*x) % (8*m) = (8*(x%m)) % (8*m) by simp [Nat.mul_mod_mul_left]] at a
  refine Run.trans (a := 0) (b := 1) (by omega) a ?_
  have b := run_blk (P := PP m h cf df) (Q := Q) len_PP hQ 1 (8*m-2) (8*(x%m)) (rep (x/m) (bB m))
    (by rw [hV]; exact hQ _ _ ⟨rep x bA, rep (x/m) U, by simp [bE]⟩ hh)
  rw [hV, show (8*(x%m)+1+1+(8*m-2)) % (8*m) = (8*(x%m)) % (8*m) by
      rw [show 8*(x%m)+1+1+(8*m-2) = 8*(x%m) + 8*m by omega, Nat.add_mod_right]] at b
  refine Run.trans (a := 1) (b := 0) (by omega) b ?_
  exact passB hQ (x/m) (x%m) V U hr hU (hQ _ _ ⟨rep x bA ++ bE m, [], by simp⟩ hh)

lemma normal_bA : Normal bA := normal_blk (by omega)
lemma normal_bE (hm : 0 < m) : Normal (bE m) := normal_blk (by omega)
lemma normal_bB (hm : 0 < m) : Normal (bB m) := normal_blk (by omega)

lemma step_normal (hQ : ∀ a b, a <:+: b → Q b → Q a) (hN : ∀ w, Normal w → Q w) (x : ℕ)
    (hm : 0 < m) (hx : x % m ≠ h) :
    Run (PP m h cf df) Q 1 (0, rep x bA ++ bE m)
      (0, rep (cf (x%m) * (x/m) + df (x%m)) bA ++ bE m) := by
  have hr := Nat.mod_lt x hm
  have g1 := get1 (h := h) (cf := cf) (df := df) hr
  have g2 := get2 (h := h) (cf := cf) (df := df) hr
  have g3 := get3 (h := h) (cf := cf) (df := df) hr
  rw [if_neg hx] at g1 g2 g3
  have nA := normal_bA
  have nE := normal_bE hm
  have nB := normal_bB hm
  have nV : Normal (blk 3 (8*(m-x%m)-4)) := normal_blk (by omega)
  refine Run.trans (a := 1) (b := 0) (by omega) (stage1 hQ x hm _ _ g1 g2 (hN _ ?_)) ?_
  · exact normal_append (normal_append (normal_append (normal_append (normal_rep nA _) nE)
      (normal_rep nB _)) nV) (normal_rep (normal_rep nA _) _)
  · have b := run_blk (P := PP m h cf df) (Q := Q) len_PP hQ 3 (8*(m-x%m)-4) (8*(x%m))
      (rep (x/m) (rep (cf (x%m)) bA))
      (by
        rw [g3]
        exact hN _ (normal_append (normal_append nV (normal_rep (normal_rep nA _) _))
          (normal_append (normal_rep nA _) nE)))
    rw [g3, show (8*(x%m)+3+1+(8*(m-x%m)-4)) % (8*m) = 0 by
      rw [show 8*(x%m)+3+1+(8*(m-x%m)-4) = 8*m by omega, Nat.mod_self],
      ← List.append_assoc] at b
    rw [rep_add, ← rep_rep]
    exact Run.trans (a := 1) (b := 0) (by omega) b (Run.refl _)

/-- Number of zeros in the output word for final quotient `k`. -/
def gapSize (m h k : ℕ) : ℕ := 8*(m-h) - 7 + 8*m*k + 5

lemma to_mid (hQ : ∀ a b, a <:+: b → Q b → Q a) (x : ℕ) (hm : h < m) (hx : x % m = h)
    (hh : Q ((rep x bA ++ bE m ++ rep (x/m) (bB m) ++ blk 3 1) ++
      (true :: true :: (zs (gapSize m h (x/m)) ++ (true :: true :: (zs (8*m-7) ++ bE m)))))) :
    Run (PP m h cf df) Q 1 (0, rep x bA ++ bE m) ((8*h+5) % (8*m),
      true :: true :: (zs (gapSize m h (x/m)) ++ (true :: true :: (zs (8*m-7) ++ bE m)))) := by
  have g1 := get1 (h := h) (cf := cf) (df := df) hm
  have g2 := get2 (h := h) (cf := cf) (df := df) hm
  have g3 := get3 (h := h) (cf := cf) (df := df) hm
  rw [if_pos rfl] at g1 g2 g3
  have ez : ∀ w : List Bool, zs (8*(m-h)-7) ++ (zs (8*m*(x/m)) ++ (zs 5 ++ w))
      = zs (gapSize m h (x/m)) ++ w := by
    intro w
    rw [← List.append_assoc, ← List.append_assoc, zs_add, zs_add, gapSize]
  rw [← ez] at hh ⊢
  subst hx
  refine Run.trans (a := 1) (b := 0) (by omega) (stage1 hQ x (by omega) _ _ g1 g2 ?_) ?_
  · rw [rep_zs]
    exact hQ _ _ ⟨[], zs 5 ++ (true :: true :: (zs (8*m-7) ++ bE m)), by simp⟩ hh
  · rw [rep_zs]
    have b := run_blk (P := PP m (x%m) cf df) (Q := Q) len_PP hQ 3 1 (8*(x%m))
      ((true :: true :: zs (8*(m-x%m)-7)) ++ zs (8*m*(x/m)))
      (by rw [g3]; exact hQ _ _ ⟨rep x bA ++ bE m ++ rep (x/m) (bB m), [], by simp⟩ hh)
    rw [g3] at b
    have b2 := Run.trans (a := 1) (b := 0) (c := 0) (by omega) b (Run.refl _)
    simpa using b2


/-- Stop one deletion before the distinguished pair reaches the front.
The intervening zero guarantees a blank block for reading the output. -/
lemma to_pre (x : ℕ) (hm : h < m) (hx : x % m = h) :
    Run (PP m h cf df) (fun _ => True) 1 (0, rep x bA ++ bE m) ((8*h+4) % (8*m),
      false :: true :: true :: (zs (gapSize m h (x/m)) ++ (true :: true :: (zs (8*m-7) ++ bE m)))) := by
  have g1 := get1 (h := h) (cf := cf) (df := df) hm
  have g2 := get2 (h := h) (cf := cf) (df := df) hm
  have g3 := get3 (h := h) (cf := cf) (df := df) hm
  rw [if_pos rfl] at g1 g2 g3
  have ez : ∀ w : List Bool, zs (8*(m-h)-7) ++ (zs (8*m*(x/m)) ++ (zs 5 ++ w))
      = zs (gapSize m h (x/m)) ++ w := by
    intro w
    rw [← List.append_assoc, ← List.append_assoc, zs_add, zs_add, gapSize]
  rw [← ez]
  subst hx
  have hQ : ∀ a b : List Bool, a <:+: b → True → True := fun _ _ _ _ => trivial
  refine Run.trans (a := 1) (b := 1) (by omega)
    (stage1 (Q := fun _ => True) hQ x (by omega) _ _ g1 g2 trivial) ?_
  rw [rep_zs]
  let W := (true :: true :: zs (8*(m-x%m)-7)) ++ zs (8*m*(x/m))
  have rb := run_zs (P := PP m (x%m) cf df) (Q := fun _ => True) len_PP hQ 3 (8*(x%m))
    (true :: false :: W) trivial
  have rc := run_one (P := PP m (x%m) cf df) (Q := fun _ => True) len_PP (8*(x%m)+3)
    (false :: W) trivial
  rw [g3] at rc
  have rd := Run.trans (c := 1) (by omega) rb rc
  simpa only [W, blk, show zs 1 = [false] by rfl, List.append_assoc,List.cons_append,List.nil_append] using rd

lemma from_mid (hQ : ∀ a b, a <:+: b → Q b → Q a) (k : ℕ) (hm : h < m)
    (hh : Q (true :: true :: (zs (gapSize m h k) ++ (true :: true :: (zs (8*m-7) ++ bE m))))) :
    Run (PP m h cf df) Q 0 ((8*h+5) % (8*m),
      true :: true :: (zs (gapSize m h k) ++ (true :: true :: (zs (8*m-7) ++ bE m)))) (0, bE m) := by
  have m0 : 0 < m := by omega
  have g5 := get5 (h := h) (cf := cf) (df := df) hm
  have g6 := get6 (h := h) (cf := cf) (df := df) hm
  have g5' := get5 (h := h) (cf := cf) (df := df) m0
  have g6' := get6 (h := h) (cf := cf) (df := df) m0
  have hh1 : Q (true :: (zs (gapSize m h k) ++ (true :: true :: (zs (8*m-7) ++ bE m)))) :=
    hQ _ _ ⟨[true], [], by simp⟩ hh
  have hh2 : Q (zs (gapSize m h k) ++ (true :: true :: (zs (8*m-7) ++ bE m))) :=
    hQ _ _ ⟨[true], [], by simp⟩ hh1
  have hh3 : Q (true :: true :: (zs (8*m-7) ++ bE m)) :=
    hQ _ _ ⟨zs (gapSize m h k), [], by simp⟩ hh2
  have hh4 : Q (true :: (zs (8*m-7) ++ bE m)) := hQ _ _ ⟨[true], [], by simp⟩ hh3
  have hh5 : Q (zs (8*m-7) ++ bE m) := hQ _ _ ⟨[true], [], by simp⟩ hh4
  have s1 := run_one (P := PP m h cf df) (Q := Q) len_PP (8*h+5) _ hh
  rw [g5, List.append_nil] at s1
  have s2 := run_one (P := PP m h cf df) (Q := Q) len_PP (8*h+6) _ hh1
  rw [g6, List.append_nil] at s2
  have s3 := run_zs (P := PP m h cf df) (Q := Q) len_PP hQ (gapSize m h k) (8*h+7) _ hh2
  rw [show (8*h+7+gapSize m h k) % (8*m) = (8*0+5) % (8*m) by
    rw [show 8*h+7+gapSize m h k = (8*0 + 5) + 8*m*(k+1) by rw [gapSize, Nat.mul_succ]; omega,
      Nat.add_mul_mod_self_left]] at s3
  have s4 := run_one (P := PP m h cf df) (Q := Q) len_PP (8*0+5) _ hh3
  rw [g5', List.append_nil] at s4
  have s5 := run_one (P := PP m h cf df) (Q := Q) len_PP (8*0+6) _ hh4
  rw [g6', List.append_nil] at s5
  have s6 := run_zs (P := PP m h cf df) (Q := Q) len_PP hQ (8*m-7) (8*0+7) _ hh5
  rw [show (8*0+7+(8*m-7)) % (8*m) = 0 by
    rw [show 8*0+7+(8*m-7) = 8*m by omega, Nat.mod_self]] at s6
  exact Run.trans (a := 1) (b := 0) (by omega) s1 (Run.trans (a := 1) (b := 0) (by omega) s2
    (Run.trans (a := 0) (b := 0) (by omega) s3 (Run.trans (a := 1) (b := 0) (by omega) s4
      (Run.trans (a := 1) (b := 0) (by omega) s5 s6))))

lemma step_any (hQ : ∀ a b, a <:+: b → Q b → Q a) (hN : ∀ w, Normal w → Q w) (x : ℕ)
    (hm : h < m) (hc : cf h = 0) (hd : df h = 0)
    (hh : x % m = h → ∀ w, (∀ b, outw b <:+: w → b = gapSize m h (x/m)) → Q w) :
    Run (PP m h cf df) Q 1 (0, rep x bA ++ bE m)
      (0, rep (cf (x%m) * (x/m) + df (x%m)) bA ++ bE m) := by
  by_cases hx : x % m = h
  · have m0 : 0 < m := by omega
    have big := hh hx ((rep x bA ++ bE m ++ rep (x/m) (bB m) ++ blk 3 1) ++
      (true :: true :: (zs (gapSize m h (x/m)) ++ (true :: true :: (zs (8*m-7) ++ bE m)))))
      (by
        intro b hb
        have e : zs (8*m-7) ++ bE m = false :: (zs (8*m-8) ++ bE m) := by
          rw [show 8*m-7 = (8*m-8)+1 by omega]; simp [zs, List.replicate_succ]
        rw [e] at hb
        refine final_out ?_ ?_ (by rw [gapSize]; omega) hb
        · exact normal_append (normal_append (normal_append (normal_rep normal_bA _)
            (normal_bE m0)) (normal_rep (normal_bB m0) _)) (normal_blk (by omega))
        · rw [← e]; exact normal_append (normal_zs _) (normal_bE m0))
    refine Run.trans (a := 1) (b := 0) (by omega) (to_mid hQ x hm hx big) ?_
    rw [hx, hc, hd, Nat.zero_mul, Nat.zero_add, rep_zero, List.nil_append]
    exact from_mid hQ (x/m) hm (hQ _ _ ⟨_, [], by rw [List.append_nil]⟩ big)
  · exact step_normal hQ hN x (by omega) hx

end

lemma step_nil (P : List (List Bool)) (i n : ℕ) : (ctsStep P)^[n] (i, []) = (i, []) :=
  iterate_fixed rfl n

/-- The cyclic tag system of a generalized Collatz map: the word `outw (gapSize m h k)` appears exactly
when the orbit visits `m k + h`; the word never becomes empty. -/
theorem cts_of_collatz {m h : ℕ} {cf df : ℕ → ℕ} (hm : h < m) (hc : cf h = 0) (hd : df h = 0)
    (F : ℕ → ℕ) (hF : ∀ x, F x = cf (x%m) * (x/m) + df (x%m)) (x : ℕ) :
    (∀ b, (∃ t, outw b <:+: ((ctsStep (PP m h cf df))^[t] (0, rep x bA ++ bE m)).2) ↔
      ∃ t, F^[t] x % m = h ∧ b = gapSize m h (F^[t] x / m)) ∧
    ∀ t, ((ctsStep (PP m h cf df))^[t] (0, rep x bA ++ bE m)).2 ≠ [] := by
  refine ⟨fun b => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨t, ht⟩
    induction t using Nat.strong_induction_on generalizing x with
    | _ t ih =>
      by_contra hno
      push Not at hno
      obtain ⟨t1, h1, e, hq⟩ := step_any (cf := cf) (df := df) (Q := fun w => ¬ outw b <:+: w)
        (fun u v huv hv hu => hv (hu.trans huv)) (fun w hw => normal_no_out hw) x hm hc hd
        (fun hx w hw hb => hno 0 hx (hw b hb))
      by_cases hlt : t < t1
      · exact hq t hlt ht
      · rw [show t = (t - t1) + t1 by omega, iterate_add_apply, e, ← hF] at ht
        obtain ⟨u, hu1, hu2⟩ := ih (t - t1) (by omega) _ ht
        exact hno (u+1) (by rw [iterate_succ_apply]; exact hu1) (by rw [iterate_succ_apply]; exact hu2)
  · rintro ⟨t, ht, rfl⟩
    induction t generalizing x with
    | zero =>
      obtain ⟨t1, _, e, _⟩ := to_mid (cf := cf) (df := df) (Q := fun _ => True)
        (fun _ _ _ _ => trivial) x hm ht trivial
      refine ⟨t1, ?_⟩
      rw [e]
      exact ⟨[], zs (8*m-7) ++ bE m, by simp [outw]⟩
    | succ t ih =>
      obtain ⟨t1, _, e, _⟩ := step_any (cf := cf) (df := df) (Q := fun _ => True)
        (fun _ _ _ _ => trivial) (fun _ _ => trivial) x hm hc hd (fun _ _ _ => trivial)
      obtain ⟨u, hu⟩ := ih (F x) ht
      refine ⟨u + t1, ?_⟩
      rw [iterate_succ_apply, iterate_add_apply (ctsStep _) u t1, e, ← hF]
      exact hu
  · intro t
    induction t using Nat.strong_induction_on generalizing x with
    | _ t ih =>
      obtain ⟨t1, h1, e, _⟩ := step_any (cf := cf) (df := df) (Q := fun _ => True)
        (fun _ _ _ _ => trivial) (fun _ _ => trivial) x hm hc hd (fun _ _ _ => trivial)
      rw [← hF] at e
      by_cases hlt : t < t1
      · intro h0
        rw [show t1 = (t1 - t) + t by omega, iterate_add_apply] at e
        generalize (ctsStep (PP m h cf df))^[t] (0, rep x bA ++ bE m) = c at h0 e
        obtain ⟨i, w⟩ := c
        change w = [] at h0
        subst h0
        rw [step_nil] at e
        have := congrArg (fun p => p.2.length) e
        simp [bE, blk] at this
      · rw [show t = (t - t1) + t1 by omega, iterate_add_apply, e]
        exact ih (t - t1) (by omega) _

/-! Part B: loop programs run by a generalized Collatz map, registers being prime exponents. -/

noncomputable def pr (i : ℕ) : ℕ := Nat.nth Nat.Prime i
lemma pr_prime (i : ℕ) : (pr i).Prime := Nat.prime_nth_prime i
lemma pr_inj : Injective pr := Nat.nth_injective Nat.infinite_setOfPred_prime

def Enc (N : ℕ) (s : ℕ → ℕ) : Prop := N ≠ 0 ∧ ∀ i, N.factorization (pr i) = s i

lemma enc_inc {N : ℕ} {s : ℕ → ℕ} (h : Enc N s) (r : ℕ) :
    Enc (pr r * N) (update s r (s r + 1)) := by
  refine ⟨mul_ne_zero (pr_prime r).ne_zero h.1, fun i => ?_⟩
  rw [Nat.factorization_mul (pr_prime r).ne_zero h.1, (pr_prime r).factorization,
    Finsupp.add_apply, h.2, Finsupp.single_apply, update_apply]
  by_cases hi : i = r
  · subst hi; simp; omega
  · have : pr r ≠ pr i := fun h => hi (pr_inj h).symm
    simp [hi, this]

lemma enc_dvd {N : ℕ} {s : ℕ → ℕ} (h : Enc N s) (r : ℕ) : pr r ∣ N ↔ s r ≠ 0 := by
  rw [(pr_prime r).dvd_iff_one_le_factorization h.1, h.2]; omega

lemma enc_dec {N : ℕ} {s : ℕ → ℕ} (h : Enc N s) {r : ℕ} (hr : pr r ∣ N) :
    Enc (N / pr r) (update s r (s r - 1)) := by
  refine ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h.1) hr) (pr_prime r).pos).ne',
    fun i => ?_⟩
  rw [Nat.factorization_div hr, (pr_prime r).factorization,
    Finsupp.tsub_apply, h.2, Finsupp.single_apply, update_apply]
  by_cases hi : i = r
  · subst hi; simp
  · have : pr r ≠ pr i := fun h => hi (pr_inj h).symm
    simp [hi, this]

lemma enc_final {N y : ℕ} (h : Enc N (stO y)) : N = pr 0 ^ y := by
  apply Nat.eq_of_factorization_eq h.1 (pow_ne_zero _ (pr_prime 0).ne_zero)
  intro p
  rw [(pr_prime 0).factorization_pow, Finsupp.single_apply]
  by_cases hp : p.Prime
  · have e : pr (Nat.count Nat.Prime p) = p := Nat.nth_count hp
    rw [← e, h.2, stO]
    by_cases h0 : Nat.count Nat.Prime p = 0
    · simp [h0]
    · have : pr 0 ≠ pr (Nat.count Nat.Prime p) := fun h => h0 (pr_inj h).symm
      simp [h0, this]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, if_neg]
    rintro rfl; exact hp (pr_prime 0)

lemma enc_init (e n : ℕ) :
    Enc (pr 1 ^ e * pr 2 ^ n) (stI e n) := by
  have h1 := pow_ne_zero e (pr_prime 1).ne_zero
  have h2 := pow_ne_zero n (pr_prime 2).ne_zero
  refine ⟨mul_ne_zero h1 h2, fun i => ?_⟩
  rw [Nat.factorization_mul h1 h2, (pr_prime 1).factorization_pow, (pr_prime 2).factorization_pow,
    Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [pr_inj.eq_iff, stI]
  grind

/-- The stacks reachable from `p :: k` form a finite list, left only through `k`. -/
lemma conts (p : Prog) : ∀ k, ∃ l : List (List Prog), (p :: k) ∈ l ∧
    ∀ c ∈ l, ∀ s, (mstep (c, s)).1 ∈ l ∨ (mstep (c, s)).1 = k := by
  induction p with
  | nop =>
    intro k
    refine ⟨[.nop :: k], by simp, fun c hc s => ?_⟩
    obtain rfl := List.mem_singleton.1 hc
    exact .inr rfl
  | inc r =>
    intro k
    refine ⟨[.inc r :: k], by simp, fun c hc s => ?_⟩
    obtain rfl := List.mem_singleton.1 hc
    exact .inr rfl
  | seq p q hp hq =>
    intro k
    obtain ⟨l1, a1, b1⟩ := hp (q :: k)
    obtain ⟨l2, a2, b2⟩ := hq k
    refine ⟨(.seq p q :: k) :: (l1 ++ l2), by simp, fun c hc s => ?_⟩
    simp only [List.mem_cons, List.mem_append] at hc ⊢
    rcases hc with rfl | hc | hc
    · exact .inl (.inr (.inl a1))
    · rcases b1 c hc s with h | h
      · exact .inl (.inr (.inl h))
      · rw [h]; exact .inl (.inr (.inr a2))
    · rcases b2 c hc s with h | h
      · exact .inl (.inr (.inr h))
      · exact .inr h
  | loop r p hp =>
    intro k
    obtain ⟨l1, a1, b1⟩ := hp (.loop r p :: k)
    refine ⟨(.loop r p :: k) :: l1, by simp, fun c hc s => ?_⟩
    simp only [List.mem_cons] at hc ⊢
    rcases hc with rfl | hc
    · by_cases h : s r = 0
      · right; simp [mstep, h]
      · left; right; simpa [mstep, h] using a1
    · rcases b1 c hc s with h | h
      · exact .inl (.inr h)
      · exact .inl (.inl h)

noncomputable def coef (M W : ℕ) (idx : List Prog → ℕ) (dec : ℕ → List Prog) (r : ℕ) : ℕ × ℕ :=
  if r % M = 0 then (0, 0) else
  match dec (r % M) with
  | [] => (M*W*W, M*W*(r/M) + M)
  | .nop :: k => (M*W, M*(r/M) + idx k)
  | .inc a :: k => (M*(pr a*W), M*(pr a*(r/M)) + idx k)
  | .seq p q :: k => (M*W, M*(r/M) + idx (p :: q :: k))
  | .loop a p :: k =>
      if pr a ∣ r/M then (M*(W/pr a), M*(r/M/pr a) + idx (p :: .loop a p :: k))
      else (M*W, M*(r/M) + idx k)

lemma coef_at {M W : ℕ} {idx : List Prog → ℕ} {dec : ℕ → List Prog} {c : List Prog} (N : ℕ)
    (h0 : 0 < idx c) (hM : idx c < M) :
    (M*N + idx c) % (M*W) % M = idx c ∧ (M*N + idx c) % (M*W) / M = N % W ∧
      (M*N + idx c) / (M*W) = N / W := by
  have h1 : (M*N + idx c) % M = idx c := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hM]
  have h2 : (M*N + idx c) / M = N := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hM, Nat.add_zero]
  refine ⟨by rw [Nat.mod_mul_right_mod, h1], ?_, by rw [← Nat.div_div_eq_div_mul, h2]⟩
  rw [Nat.mod_mul, h1, h2, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hM, Nat.zero_add]

lemma coef_nil {M W : ℕ} {idx : List Prog → ℕ} {dec : ℕ → List Prog} (N : ℕ)
    (h0 : 0 < idx []) (hM : idx [] < M) (hd : dec (idx []) = []) :
    (coef M W idx dec ((M*N + idx []) % (M*W))).1 * ((M*N + idx []) / (M*W)) +
      (coef M W idx dec ((M*N + idx []) % (M*W))).2 = M*W*N + M := by
  obtain ⟨e1, e2, e3⟩ := coef_at (W := W) (dec := dec) N h0 hM
  rw [coef, e1, e2, e3, if_neg (by omega), hd]
  conv_rhs => rw [← Nat.div_add_mod N W]
  ring

lemma coef_step {M W : ℕ} {idx : List Prog → ℕ} {dec : ℕ → List Prog} {c : List Prog} {N : ℕ}
    {s : ℕ → ℕ} (h0 : 0 < idx c) (hM : idx c < M) (hd : dec (idx c) = c) (hc : c ≠ [])
    (hW : ∀ a p k, c = .loop a p :: k → pr a ∣ W) (hN : Enc N s) :
    ∃ N', Enc N' (mstep (c, s)).2 ∧
      (coef M W idx dec ((M*N + idx c) % (M*W))).1 * ((M*N + idx c) / (M*W)) +
      (coef M W idx dec ((M*N + idx c) % (M*W))).2 = M*N' + idx (mstep (c, s)).1 := by
  obtain ⟨e1, e2, e3⟩ := coef_at (W := W) (dec := dec) N h0 hM
  rw [coef, e1, e2, e3, if_neg (by omega), hd]
  have hdm := Nat.div_add_mod N W
  match c, hc with
  | .nop :: k, _ =>
    refine ⟨N, hN, ?_⟩
    change M*W*(N/W) + (M*(N%W) + idx k) = M*N + idx k
    conv_rhs => rw [← hdm]
    ring
  | .inc a :: k, _ =>
    refine ⟨pr a * N, enc_inc hN a, ?_⟩
    change M*(pr a*W)*(N/W) + (M*(pr a*(N%W)) + idx k) = M*(pr a*N) + idx k
    conv_rhs => rw [← hdm]
    ring
  | .seq p q :: k, _ =>
    refine ⟨N, hN, ?_⟩
    change M*W*(N/W) + (M*(N%W) + idx (p :: q :: k)) = M*N + idx (p :: q :: k)
    conv_rhs => rw [← hdm]
    ring
  | .loop a p :: k, _ =>
    have ha := hW a p k rfl
    have hiff : pr a ∣ N % W ↔ s a ≠ 0 := by rw [Nat.dvd_mod_iff ha, enc_dvd hN]
    by_cases hs : s a = 0
    · refine ⟨N, by simpa [mstep, hs] using hN, ?_⟩
      have : ¬ pr a ∣ N % W := by rw [hiff]; simpa using hs
      simp only [this, if_false, mstep, hs, if_true]
      conv_rhs => rw [← hdm]
      ring
    · have h1 : pr a ∣ N % W := hiff.2 hs
      refine ⟨N / pr a, by simpa [mstep, hs] using enc_dec hN ((enc_dvd hN a).2 hs), ?_⟩
      simp only [h1, if_true, mstep, hs, if_false]
      have : N / pr a = W / pr a * (N / W) + N % W / pr a := by
        conv_lhs => rw [← hdm]
        rw [Nat.add_div_of_dvd_left h1, Nat.mul_comm W, Nat.mul_div_assoc _ ha, Nat.mul_comm]
      rw [this]
      ring

lemma primrec_pow (a : ℕ) : Primrec fun n : ℕ => a ^ n :=
  (Primrec.nat_rec₁ 1 ((Primrec.nat_mul.comp Primrec.snd (Primrec.const a)).to₂
    : Primrec₂ fun (_ : ℕ) (x : ℕ) => x * a)).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, ← ih]

/-- One fixed generalized Collatz map evaluates every code: from `x0 (e,n)`
it visits the residue class `h` mod `m` exactly when code `e` halts on `n`, and then at
`m * p0 ^ y + h` with `y` the value. -/
theorem collatz_universal : ∃ (m h p0 : ℕ) (cf df : ℕ → ℕ) (x0 : ℕ × ℕ → ℕ),
    h < m ∧ cf h = 0 ∧ df h = 0 ∧ 1 < p0 ∧ Primrec x0 ∧
    ∀ F : ℕ → ℕ, (∀ x, F x = cf (x%m) * (x/m) + df (x%m)) → ∀ e n,
      (∀ y ∈ (Nat.Partrec.Code.ofNatCode e).eval n, ∃ t, F^[t] (x0 (e, n)) = m * p0 ^ y + h) ∧
      (∀ t, F^[t] (x0 (e, n)) % m = h →
        ∃ y ∈ (Nat.Partrec.Code.ofNatCode e).eval n, F^[t] (x0 (e, n)) = m * p0 ^ y + h) := by
  classical
  obtain ⟨p, hp⟩ := prog_universal
  obtain ⟨l0, hl1, hl2⟩ := conts p []
  let l : List (List Prog) := [] :: l0
  have hpl : [p] ∈ l := List.mem_cons_of_mem _ hl1
  have hnl : [] ∈ l := List.mem_cons_self
  have hcl : ∀ c ∈ l, ∀ s, (mstep (c, s)).1 ∈ l := by
    intro c hc s
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hnl
    · rcases hl2 c hc s with h | h
      · exact List.mem_cons_of_mem _ h
      · rw [h]; exact hnl
  let reg : List Prog → ℕ := fun c => match c with
    | .loop a _ :: _ => a
    | _ => 0
  let W : ℕ := (l.map fun c => pr (reg c)).prod
  have hWd : ∀ c ∈ l, pr (reg c) ∣ W := fun c hc =>
    List.dvd_prod (List.mem_map_of_mem (f := fun c => pr (reg c)) hc)
  have hW0 : 0 < W := List.prod_pos (by
    intro a ha
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha
    exact (pr_prime _).pos)
  have hW2 : 2 ≤ W := (pr_prime _).two_le.trans (Nat.le_of_dvd hW0 (hWd [] hnl))
  let idx : List Prog → ℕ := fun c => l.idxOf c + 1
  let dec : ℕ → List Prog := fun i => (l[i-1]?).getD []
  let M : ℕ := l.length + 1
  have i0 : ∀ c, 0 < idx c := fun c => Nat.succ_pos _
  have iM : ∀ c ∈ l, idx c < M := fun c hc => Nat.succ_lt_succ (List.idxOf_lt_length_of_mem hc)
  have iD : ∀ c ∈ l, dec (idx c) = c := fun c hc => by
    simp only [dec, idx, Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hc), List.getElem_idxOf]; rfl
  have M0 : 0 < M := Nat.succ_pos _
  have hMW : M < M * W := by nlinarith
  have cz : ∀ r, r % M = 0 → coef M W idx dec r = (0, 0) := fun r hr => by rw [coef, if_pos hr]
  refine ⟨M * W, M, pr 0, fun r => (coef M W idx dec r).1, fun r => (coef M W idx dec r).2,
    fun q => M * (pr 1 ^ q.1 * pr 2 ^ q.2) + idx [p], hMW, by simp [cz], by simp [cz],
    (pr_prime 0).one_lt, ?_, ?_⟩
  · exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const M) (Primrec.nat_mul.comp
      ((primrec_pow _).comp Primrec.fst) ((primrec_pow _).comp Primrec.snd))) (Primrec.const _)
  intro F hF e n
  obtain ⟨hA, hB⟩ := hp e n
  have hinit := enc_init e n
  generalize stI e n = s0 at hA hB hinit
  change (∀ y ∈ _, ∃ t, F^[t] (M * (pr 1 ^ e * pr 2 ^ n) + idx [p]) = _) ∧
    (∀ t, F^[t] (M * (pr 1 ^ e * pr 2 ^ n) + idx [p]) % (M*W) = M →
      ∃ y ∈ _, F^[t] (M * (pr 1 ^ e * pr 2 ^ n) + idx [p]) = _)
  generalize hx0 : M * (pr 1 ^ e * pr 2 ^ n) + idx [p] = x0
  have track : ∀ t, (∀ u < t, (mstep^[u] ([p], s0)).1 ≠ []) → (mstep^[t] ([p], s0)).1 ∈ l ∧
      ∃ N, Enc N (mstep^[t] ([p], s0)).2 ∧ F^[t] x0 = M * N + idx (mstep^[t] ([p], s0)).1 := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨hpl, _, hinit, hx0.symm⟩
    | succ t ih =>
      intro hu
      obtain ⟨h1, N, h2, h3⟩ := ih (fun u hut => hu u (by omega))
      have h4 := hu t (by omega)
      rw [iterate_succ_apply', iterate_succ_apply', h3, hF]
      generalize mstep^[t] ([p], s0) = c at h1 h2 h4
      obtain ⟨c, s⟩ := c
      refine ⟨hcl c h1 s, ?_⟩
      exact coef_step (i0 c) (iM c h1) (iD c h1) h4
        (fun a q k hk => by have := hWd c h1; rw [hk] at this; exact this) h2
  have halt : ∀ t, (mstep^[t] ([p], s0)).1 = [] → ∃ u ≤ t,
      ∃ y ∈ (Nat.Partrec.Code.ofNatCode e).eval n, F^[u+1] x0 = M * W * pr 0 ^ y + M := by
    intro t ht
    have hex : ∃ u, (mstep^[u] ([p], s0)).1 = [] := ⟨t, ht⟩
    refine ⟨Nat.find hex, Nat.find_min' hex ht, ?_⟩
    obtain ⟨y, hy, h1⟩ := hB _ (Nat.find_spec hex)
    obtain ⟨_, N, h2, h3⟩ := track (Nat.find hex) (fun u hu => Nat.find_min hex hu)
    refine ⟨y, hy, ?_⟩
    rw [h1] at h2 h3
    rw [iterate_succ_apply', h3, hF, ← enc_final h2]
    exact coef_nil N (i0 []) (iM [] hnl) (iD [] hnl)
  constructor
  · intro y hy
    obtain ⟨t, ht⟩ := hA y hy
    obtain ⟨u, _, z, hz, h⟩ := halt t (by rw [ht])
    obtain rfl := Part.mem_unique hy hz
    exact ⟨u+1, h⟩
  · intro t ht
    by_cases hall : ∀ u < t, (mstep^[u] ([p], s0)).1 ≠ []
    · exfalso
      obtain ⟨h1, N, _, h3⟩ := track t hall
      obtain ⟨e1, _, _⟩ := coef_at (W := W) (dec := dec) N (i0 _) (iM _ h1)
      rw [← h3, ht, Nat.mod_self] at e1
      exact absurd e1.symm (i0 _).ne'
    · push Not at hall
      obtain ⟨u, hu, hn⟩ := hall
      obtain ⟨v, hv, y, hy, h⟩ := halt u hn
      have f0 : F 0 = 0 := by
        rw [hF, Nat.zero_mod]; simp [cz 0 (Nat.zero_mod M)]
      have f1 : F (M * W * pr 0 ^ y + M) = 0 := by
        rw [hF, Nat.mul_add_mod, Nat.mod_eq_of_lt hMW]; simp [cz]
      obtain ⟨d, rfl⟩ : ∃ d, t = d + (v + 1) := ⟨t - (v+1), by omega⟩
      rw [iterate_add_apply, h] at ht ⊢
      cases d with
      | zero => exact ⟨y, hy, rfl⟩
      | succ d =>
        rw [iterate_succ_apply, f1, iterate_fixed f0, Nat.zero_mod] at ht
        omega

/-! Part D: assembly. -/

lemma primrec_rep (u : List Bool) : Primrec fun n : ℕ => rep n u :=
  (Primrec.nat_rec₁ [] ((Primrec.list_append.comp (Primrec.const u) Primrec.snd).to₂
    : Primrec₂ fun (_ : ℕ) (x : List Bool) => u ++ x)).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [rep_succ, ← ih]

lemma primrec_zs : Primrec zs := (primrec_rep [false]).of_eq fun n => by
  rw [show [false] = zs 1 from rfl, rep_zs, Nat.one_mul]

lemma blk_len (a b : ℕ) : (blk a b).length = a + (b + 1) := by simp [blk, zs]

lemma rep_dvd {k : ℕ} {u : List Bool} (h : k ∣ u.length) (n : ℕ) : k ∣ (rep n u).length := by
  induction n with
  | zero => simp [rep_zero]
  | succ n ih => rw [rep_succ, List.length_append]; exact dvd_add h ih

lemma bA_dvd : 8 ∣ bA.length := by rw [bA, blk_len]
lemma bE_dvd {m : ℕ} (hm : 0 < m) : 8 ∣ (bE m).length := by rw [bE, blk_len]; omega

lemma prod_dvd {m h : ℕ} {cf df : ℕ → ℕ} (hm : h < m) {i : ℕ} (hi : i < 8*m) :
    8 ∣ (prod m h cf df i).length := by
  have hE := bE_dvd (show 0 < m by omega)
  unfold prod
  split_ifs
  · rw [bB, blk_len]; omega
  · simp
  · simp only [List.length_append, blk_len, List.length_cons, zs, List.length_replicate]; omega
  · rw [blk_len]; omega
  · simp [zs]
  · exact rep_dvd bA_dvd _
  · simp only [List.length_append, List.length_cons, zs, List.length_replicate]; omega
  · rw [List.length_append]; exact dvd_add (rep_dvd bA_dvd _) hE
  · simp

lemma primrec_outw : Primrec fun a : ℕ => outw (8 * a + 6) :=
  Primrec.list_cons.comp (Primrec.const true) (Primrec.list_cons.comp (Primrec.const true)
    (Primrec.list_append.comp (primrec_zs.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 8) Primrec.id) (Primrec.const 6)))
      (Primrec.const [true, true])))

/-- One fixed cyclic tag system is universal, and the value `y` is read off from the appearance
of the word `11 0^(8 g(y) + 6) 11`. The number of productions, the length of every production and of
every start word are multiples of 8, and the word never becomes empty. -/
theorem cts_universal_out : ∃ (P : List (List Bool)) (enc : ℕ × ℕ → List Bool) (g : ℕ → ℕ),
    P ≠ [] ∧ Primrec enc ∧ Primrec g ∧
    8 ∣ P.length ∧ (∀ p ∈ P, 8 ∣ p.length) ∧ (∀ q, 8 ∣ (enc q).length) ∧
    (∀ q t, ((ctsStep P)^[t] (0, enc q)).2 ≠ []) ∧
    ∀ e n y : ℕ, y ∈ (Nat.Partrec.Code.ofNatCode e).eval n ↔
      ∃ t, outw (8 * g y + 6) <:+: ((ctsStep P)^[t] (0, enc (e, n))).2 := by
  obtain ⟨m, h, p0, cf, df, x0, hm, hc, hd, hp, hx, H⟩ := collatz_universal
  have m0 : 0 < m := by omega
  refine ⟨PP m h cf df, fun q => rep (x0 q) bA ++ bE m, fun y => (m - h - 1) + m * p0 ^ y,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have := len_PP (m := m) (h := h) (cf := cf) (df := df)
    rw [h0] at this
    simp at this
    omega
  · exact Primrec.list_append.comp ((primrec_rep bA).comp hx) (Primrec.const (bE m))
  · exact Primrec.nat_add.comp (Primrec.const (m - h - 1))
      (Primrec.nat_mul.comp (Primrec.const m) (primrec_pow p0))
  · rw [len_PP]; exact dvd_mul_right 8 m
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    exact prod_dvd hm (List.mem_range.1 hi)
  · intro q
    rw [List.length_append]
    exact dvd_add (rep_dvd bA_dvd _) (bE_dvd m0)
  · intro q
    exact (cts_of_collatz hm hc hd (fun x => cf (x%m) * (x/m) + df (x%m)) (fun _ => rfl) (x0 q)).2
  · intro e n y
    obtain ⟨h1, h2⟩ := H (fun x => cf (x%m) * (x/m) + df (x%m)) (fun _ => rfl) e n
    have hgap : 8 * ((m - h - 1) + m * p0 ^ y) + 6 = gapSize m h (p0 ^ y) := by
      have e : 8 * m * p0 ^ y = 8 * (m * p0 ^ y) := Nat.mul_assoc _ _ _
      rw [gapSize, e]
      generalize m * p0 ^ y = z
      omega
    rw [hgap, (cts_of_collatz hm hc hd (fun x => cf (x%m) * (x/m) + df (x%m)) (fun _ => rfl)
      (x0 (e, n))).1]
    have hdiv : ∀ z, (m * p0 ^ z + h) / m = p0 ^ z := fun z => by
      rw [Nat.mul_add_div m0, Nat.div_eq_of_lt hm, Nat.add_zero]
    constructor
    · intro hy
      obtain ⟨t, ht⟩ := h1 y hy
      refine ⟨t, ?_, ?_⟩
      · rw [ht, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
      · rw [ht, hdiv]
    · rintro ⟨t, ht, hg⟩
      obtain ⟨z, hz, he⟩ := h2 t ht
      rw [he, hdiv, gapSize, gapSize] at hg
      have h3 : 8*m*p0^y = 8*m*p0^z := by omega
      have h4 : p0^y = p0^z := Nat.eq_of_mul_eq_mul_left (by omega) h3
      have h5 : y = z := Nat.pow_right_injective hp h4
      rw [h5]; exact hz

/-- One fixed cyclic tag system is universal with a readable output. -/
theorem cts_universal_strong : ∃ (P : List (List Bool)) (enc : ℕ × ℕ → List Bool)
    (out : ℕ → List Bool), P ≠ [] ∧ Computable enc ∧ Computable out ∧ (∀ y, out y ≠ []) ∧
    8 ∣ P.length ∧ (∀ p ∈ P, 8 ∣ p.length) ∧ (∀ q, 8 ∣ (enc q).length) ∧
    (∀ q t, ((ctsStep P)^[t] (0, enc q)).2 ≠ []) ∧
    ∀ e n y : ℕ, y ∈ (Nat.Partrec.Code.ofNatCode e).eval n ↔
      ∃ t, out y <:+: ((ctsStep P)^[t] (0, enc (e, n))).2 := by
  obtain ⟨P, enc, g, h1, h2, h3, h4, h5, h6, h7, h8⟩ := cts_universal_out
  exact ⟨P, enc, fun y => outw (8 * g y + 6), h1, h2.to_comp, (primrec_outw.comp h3).to_comp,
    fun y => by simp [outw], h4, h5, h6, h7, h8⟩


/-! The configuration at the start of the last simulated arithmetic step is known, so everything that is read
shortly before the output word is known as well. -/

lemma cts_prefix (P : List (List Bool)) (s i : ℕ) (w : List Bool) (h : s ≤ w.length) :
    ∃ v, ((ctsStep P)^[s] (i, w)).2 = w.drop s ++ v := by
  induction s generalizing i w with
  | zero => exact ⟨[], by simp⟩
  | succ s ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      have h' : s ≤ w.length := by simpa using h
      rw [iterate_succ_apply, List.drop_succ_cons]
      cases b with
      | false => exact ih ((i+1) % P.length) w h'
      | true =>
        obtain ⟨v, hv⟩ := ih ((i+1) % P.length) (w ++ P.getD i []) (by simp; omega)
        refine ⟨P.getD i [] ++ v, ?_⟩
        change ((ctsStep P)^[s] ((i+1) % P.length, w ++ P.getD i [])).2 = _
        rw [hv, List.drop_append_of_le_length h', List.append_assoc]

lemma normal_late {P : List (List Bool)} {s i a : ℕ} {w V : List Bool} (hw : Normal w)
    (h : ((ctsStep P)^[s] (i, w)).2 = outw a ++ V) : w.length ≤ s := by
  by_contra hs
  push Not at hs
  obtain ⟨v, hv⟩ := cts_prefix P s i w hs.le
  rw [h] at hv
  apply hw s
  have h0 : (w.drop s ++ v)[0]? = some true := by rw [← hv]; rfl
  have h1 : (w.drop s ++ v)[1]? = some true := by rw [← hv]; rfl
  have hl : (w.drop s).length = w.length - s := List.length_drop
  constructor
  · rw [List.getElem?_append_left hs]
    rw [List.getElem?_append_left (by omega), List.getElem?_drop, Nat.add_zero] at h0
    exact h0
  · by_cases h2 : s + 1 < w.length
    · rw [List.getElem?_append_left h2]
      rw [List.getElem?_append_left (by omega), List.getElem?_drop] at h1
      exact h1
    · have e : s + 1 = w.length := by omega
      rw [e, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl

lemma cts_reach {m h : ℕ} {cf df : ℕ → ℕ} (hm : h < m) (hc : cf h = 0) (hd : df h = 0)
    (F : ℕ → ℕ) (hF : ∀ x, F x = cf (x%m) * (x/m) + df (x%m)) (t x : ℕ) :
    ∃ u, (ctsStep (PP m h cf df))^[u] (0, rep x bA ++ bE m) = (0, rep (F^[t] x) bA ++ bE m) := by
  induction t generalizing x with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
    obtain ⟨t1, _, e, _⟩ := step_any (cf := cf) (df := df) (Q := fun _ => True)
      (fun _ _ _ _ => trivial) (fun _ _ => trivial) x hm hc hd (fun _ _ _ => trivial)
    obtain ⟨u, hu⟩ := ih (F x)
    refine ⟨u + t1, ?_⟩
    rw [iterate_succ_apply, iterate_add_apply (ctsStep _) u t1, e, ← hF]
    exact hu

/-- Universality with a known context: if `y` is the value then the queue is exactly `K y` at some
step with production index 0, and from `K y` the output word comes to the front of the queue after
at least as many steps as it is long, up to 2. The other direction needs the output word only. -/
theorem cts_universal_ctx : ∃ (P : List (List Bool)) (enc : ℕ × ℕ → List Bool) (g : ℕ → ℕ)
    (K : ℕ → List Bool), P ≠ [] ∧ Primrec enc ∧ Primrec g ∧ Primrec K ∧
    8 ∣ P.length ∧ (∀ p ∈ P, 8 ∣ p.length) ∧ (∀ q, 8 ∣ (enc q).length) ∧
    (∀ y, 8 ∣ (K y).length) ∧
    (∀ q t, ((ctsStep P)^[t] (0, enc q)).2 ≠ []) ∧ (∀ y t, ((ctsStep P)^[t] (0, K y)).2 ≠ []) ∧
    (∀ y, ∃ s V, ((ctsStep P)^[s] (0, K y)).2 = false :: (outw (8 * g y + 6) ++ V) ∧ 8 * g y + 7 ≤ s) ∧
    ∀ e n y : ℕ, (y ∈ (Nat.Partrec.Code.ofNatCode e).eval n →
        ∃ t, (ctsStep P)^[t] (0, enc (e, n)) = (0, K y)) ∧
      ((∃ t, outw (8 * g y + 6) <:+: ((ctsStep P)^[t] (0, enc (e, n))).2) →
        y ∈ (Nat.Partrec.Code.ofNatCode e).eval n) := by
  obtain ⟨m, h, p0, cf, df, x0, hm, hc, hd, hp, hx, H⟩ := collatz_universal
  have m0 : 0 < m := by omega
  have hgap : ∀ y, 8 * ((m - h - 1) + m * p0 ^ y) + 6 = gapSize m h (p0 ^ y) := by
    intro y
    have e : 8 * m * p0 ^ y = 8 * (m * p0 ^ y) := Nat.mul_assoc _ _ _
    rw [gapSize, e]
    generalize m * p0 ^ y = z
    omega
  have hdiv : ∀ z, (m * p0 ^ z + h) / m = p0 ^ z := fun z => by
    rw [Nat.mul_add_div m0, Nat.div_eq_of_lt hm, Nat.add_zero]
  refine ⟨PP m h cf df, fun q => rep (x0 q) bA ++ bE m, fun y => (m - h - 1) + m * p0 ^ y,
    fun y => rep (m * p0 ^ y + h) bA ++ bE m,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have := len_PP (m := m) (h := h) (cf := cf) (df := df)
    rw [h0] at this
    simp at this
    omega
  · exact Primrec.list_append.comp ((primrec_rep bA).comp hx) (Primrec.const (bE m))
  · exact Primrec.nat_add.comp (Primrec.const (m - h - 1))
      (Primrec.nat_mul.comp (Primrec.const m) (primrec_pow p0))
  · exact Primrec.list_append.comp ((primrec_rep bA).comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const m) (primrec_pow p0)) (Primrec.const h)))
      (Primrec.const (bE m))
  · rw [len_PP]; exact dvd_mul_right 8 m
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    exact prod_dvd hm (List.mem_range.1 hi)
  · intro q
    rw [List.length_append]
    exact dvd_add (rep_dvd bA_dvd _) (bE_dvd m0)
  · intro q
    rw [List.length_append]
    exact dvd_add (rep_dvd bA_dvd _) (bE_dvd m0)
  · intro q
    exact (cts_of_collatz hm hc hd (fun x => cf (x%m) * (x/m) + df (x%m)) (fun _ => rfl) (x0 q)).2
  · intro y
    exact (cts_of_collatz hm hc hd (fun x => cf (x%m) * (x/m) + df (x%m)) (fun _ => rfl) _).2
  · intro y
    obtain ⟨t1, _, e, _⟩ := to_pre (cf := cf) (df := df) (m * p0 ^ y + h) hm
      (by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hm])
    have e2 : ((ctsStep (PP m h cf df))^[t1] (0, rep (m * p0 ^ y + h) bA ++ bE m)).2 =
        false :: (outw (8 * ((m - h - 1) + m * p0 ^ y) + 6) ++ (zs (8*m-7) ++ bE m)) := by
      rw [e, hdiv, hgap]; simp [outw]
    refine ⟨t1, _, e2, ?_⟩
    have e3 : ((ctsStep (PP m h cf df))^[t1+1] (0, rep (m * p0 ^ y + h) bA ++ bE m)).2 =
        outw (8 * ((m - h - 1) + m * p0 ^ y) + 6) ++ (zs (8*m-7) ++ bE m) := by
      rw [iterate_succ_apply', e, hdiv,hgap]
      simp [ctsStep,outw]
    have h1 := normal_late (normal_append (normal_rep normal_bA _) (normal_bE m0)) e3
    have h2 : (rep (m * p0 ^ y + h) bA ++ bE m).length = 8 * (m * p0 ^ y + h) + 8 * m := by
      have h3 : ∀ n, (rep n bA).length = 8 * n := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [rep_succ, List.length_append, ih, bA, blk_len]; omega
      rw [List.length_append, h3, bE, blk_len]; omega
    rw [h2] at h1
    change 8 * ((m - h - 1) + m * p0 ^ y) + 7 ≤ t1
    generalize m * p0 ^ y = z at h1 ⊢
    omega
  · intro e n y
    obtain ⟨h1, h2⟩ := H (fun x => cf (x%m) * (x/m) + df (x%m)) (fun _ => rfl) e n
    constructor
    · intro hy
      obtain ⟨t, ht⟩ := h1 y hy
      obtain ⟨u, hu⟩ := cts_reach hm hc hd (fun x => cf (x%m) * (x/m) + df (x%m)) (fun _ => rfl) t
        (x0 (e, n))
      exact ⟨u, by rw [hu, ht]⟩
    · intro ho
      rw [hgap, (cts_of_collatz hm hc hd (fun x => cf (x%m) * (x/m) + df (x%m)) (fun _ => rfl)
        (x0 (e, n))).1] at ho
      obtain ⟨t, ht, hg⟩ := ho
      obtain ⟨z, hz, he⟩ := h2 t ht
      rw [he, hdiv, gapSize, gapSize] at hg
      have h3 : 8*m*p0^y = 8*m*p0^z := by omega
      have h4 : p0^y = p0^z := Nat.eq_of_mul_eq_mul_left (by omega) h3
      have h5 : y = z := Nat.pow_right_injective hp h4
      rw [h5]; exact hz

end CtsU

namespace Train
open OMA.S_mo_483436 Oca Oca.Tail CtsU Function

abbrev Program := List Bits

def startTape (b : Bool) : Word :=
  sym (if b then 4 else 10) 3 3 3 3 (if b then 11 else 5)

lemma startSy (b : Bool) : Sy 6 b (startTape b) := by
  cases b
  · exact Sy.far (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact Sy.near (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

structure Machine (P : Program) where
  c : ℕ
  S : ℕ
  R : Word
  A : Bool → Word
  pad : Word
  L : Word
  B : Bits → Word
  U : Bits → Word
  pos : 10 ≤ c
  big : 100 * D c ≤ S
  rh : Tile R (hp c) (gap (9*c+90))
  sy : ∀ b, Tile (A b) (nul 20) (startTape b)
  pd : Tile pad (nul 2) (gap 3)
  ln : Tile L (Z 20) (line 0 18 2)
  wr : ∀ p ∈ P, Block c S p (B p) (U p)

theorem machine_exists (P : Program) : Nonempty (Machine P) := by
  classical
  let c := 4*(P.map List.length).sum + 10
  let S := 100 * D c + (P.map (fun p => (tape c p 0).length)).sum
  have hc : 10 ≤ c := by unfold c; omega
  have he : (hp c).length = (gap (9*c+90)).length := by
    rw [len_hp, len_gap, D]; omega
  obtain ⟨R,hR⟩ := tile_gate he (blank_hp hc ⟨_,rfl⟩)
  have ha : ∀ b, ∃ r, Tile r (nul 20) (startTape b) := fun b =>
    tile_gate (by cases b <;> decide) ((startSy b).null.streams 20)
  choose A hA using ha
  obtain ⟨sp,hsp⟩ := tile_gate (by decide) (nul_gap 2 3)
  obtain ⟨L,hL⟩ : ∃ L, Tile L (Z 20) (line 0 18 2) :=
    tile_gate (by decide) ((line_rest 0 18 2).streams 20)
  have hb : ∀ p, ∃ r, p ∈ P → Block c S p r (padded c S p) := by
    intro p
    by_cases h : p ∈ P
    · have h1 : p.length ≤ (P.map List.length).sum :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem h)
      have h2 : (tape c p 0).length ≤ (P.map (fun p => (tape c p 0).length)).sum :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem h)
      obtain ⟨r,hr⟩ := block_exists (c := c) (p := p) (S := S)
        (by unfold good c; omega) (by unfold S; omega)
      exact ⟨r, fun _ => hr⟩
    · exact ⟨[], fun e => (h e).elim⟩
  choose B hB using hb
  exact ⟨⟨c,S,R,A,sp,L,B,padded c S,hc,by unfold S; omega,hR,hA,hsp,hL,hB⟩⟩

variable {P : Program} (m : Machine P)

def centre (u : Bits) : Word := rp u.length m.L ++ (mu ++ (m.pad ++ u.reverse.flatMap m.A))
def seed (u : Bits) : Seed := (P.flatMap (fun p => (m.B p).reverse), centre m u, m.R)
def initial (u : Bits) := start (seed m u)
def Plain (c : ℕ) (x : Row) (i : ℤ) (l : ℕ) (u : Bits) : Prop :=
  ∀ n, Shows x i 0 (nul l ++ packets c u n)
def Port (c : ℕ) (x : Row) (i : ℤ) (t l : ℕ) (u : Bits) : Prop :=
  ∀ n, Shows x i 0 (stream c t l u n)

lemma m_width : m.R.length = 3 * D m.c := m.rh.wc.symm.trans (len_hp _)
lemma m_sy (b : Bool) : (m.A b).length = 60 := (m.sy b).wc.symm.trans (nul_length _)
lemma m_pd : m.pad.length = 6 := m.pd.wc.symm.trans (nul_length _)
lemma m_ln : m.L.length = 60 := m.ln.wc.symm.trans (len_Z _)
lemma m_pos : 0 < m.S := by have := m.big; unfold D at this; omega

lemma right_port {x : Row} (i : ℤ)
    (h : ∀ k : ℕ, Reads x (i + ((m.R.length * k : ℕ) : ℤ)) m.R) :
    Plain m.c x i 0 [] := by
  have e : ∀ n k : ℕ, Shows x (i + ((m.R.length * k : ℕ) : ℤ)) 0 (rp n (hp m.c)) := by
    intro n
    induction n with
    | zero => exact fun k => shows_nil _ _ _
    | succ n ih =>
      intro k
      have h1 := ih (k+1)
      rw [Nat.mul_succ, Nat.cast_add, ← add_assoc] at h1
      rw [rp_succ]
      exact m.rh.pass (h k) h1 ((blank_hp m.pos ⟨_,rfl⟩).streams n)
  intro n
  have h0 := e n 0
  rw [Nat.mul_zero, Nat.cast_zero, add_zero] at h0
  exact h0

lemma symbol_port {x : Row} {i : ℤ} {l : ℕ} {u : Bits} {a : Bool}
    (hr : Reads x i (m.A a)) (h : Plain m.c x (i+(m.A a).length) l u) :
    Plain m.c x i (22+l) (u++[a]) := by
  intro n
  obtain ⟨_,_,hg⟩ := sym_packets m.pos (startSy a) u n
  have z := (m.sy a).pass hr (h (n+1)) (((startSy a).null.streams l).stream hg)
  have e : nul (22+l) = nul 20 ++ (nul l ++ nul 2) := by
    rw [← nul_add, ← nul_add, show 22+l = 20+(l+2) by omega]
  rw [e, List.append_assoc, List.append_assoc]
  exact z

lemma pad_port {x : Row} {i : ℤ} {l : ℕ} {u : Bits}
    (hr : Reads x i m.pad) (h : Plain m.c x (i+m.pad.length) l u) :
    Plain m.c x i (2+l) u := by
  intro n
  have y : Bl (gap 3) := ⟨_,rfl⟩
  rw [nul_add, List.append_assoc]
  exact m.pd.pass hr (h n) ((y.null.streams l).stream (blank_packets m.pos y u n))

lemma marker_port {x : Row} {i : ℤ} {l : ℕ} {u : Bits}
    (hr : Reads x i mu) (h : Plain m.c x (i+mu.length) l u) :
    Port m.c x i 0 l u := by
  intro n
  have y : Bl (gap 3) := ⟨_,rfl⟩
  have g := (y.null.streams l).stream (blank_packets m.pos y u n)
  have z := mu_tile.pass hr (h n) g
  rw [stream, polar, lead, List.append_assoc, List.append_assoc]
  exact z

lemma delay_port {x : Row} {i : ℤ} {t l : ℕ} {u : Bits}
    (hl : 1 ≤ l) (hr : Reads x i m.L) (h : Port m.c x (i+m.L.length) t (22+l) u) :
    Port m.c x i (20+(t+22)) l u := by
  intro n
  obtain ⟨y,hy,hd⟩ := delay 18 0 2 t (22+l) (by omega)
  rw [show 22+l-(4+18) = l by omega] at hd
  have hg := hd.stream (blank_packets m.pos hy u n)
  rw [stream_add]
  exact m.ln.pass hr (h n) hg

lemma block_port {c S : ℕ} {x : Row} {i : ℤ} {p u : Bits} {a : Bool} {r v : Word} {t l : ℕ}
    (b : Block c S p r v) (hr : Reads x i r) (h : Port c x (i+r.length) t l (a::u)) (hl : l ≤ c) :
    Port c x i (2*S+(t+waitTime c l (issued p a).length)) (leftTime c (issued p a).length)
      (u ++ issued p a) := by
  intro n
  obtain ⟨_,hg⟩ := train_gate b t l hl a u n
  rw [stream_add]
  exact b.fit.pass hr (h _) hg

end Train
namespace Train
open OMA.S_mo_483436 Oca Oca.Tail CtsU Function

def stage (P : Program) (u : Bits) (n : ℕ) := (ctsStep P)^[n] (0,u)
def Live (P : Program) (u : Bits) : Prop := ∀ n, (stage P u n).2 ≠ []
def Found (P : Program) (u w : Bits) := ∃ n, w <:+: (stage P u n).2

variable {P : Program} (m : Machine P)

def Valid (u : Bits) (x : Row) (i : ℤ) : Prop :=
  ∃ w l, Found P u w ∧ (Plain m.c x i l w ∨ ∃ t, Port m.c x i t l w)

def Cover (u : Bits) (x : Row) (i j : ℤ) : Prop :=
  ∀ k : ℤ, i ≤ k → k < j → ∃ z, k ≤ z ∧ z < k + 6*m.S ∧ Valid m u x z

variable {m} {x : Row} {i j k : ℤ} {u v w : Bits}

lemma found_init (P : Program) (u : Bits) : Found P u u := ⟨0,List.infix_refl _⟩

lemma Found.sub (h : Found P u v) (e : w <:+: v) : Found P u w := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,e.trans hn⟩

lemma Cover.join (h1 : Cover m u x i j) (h2 : Cover m u x j k) : Cover m u x i k := by
  intro z hz hz'
  by_cases he : z < j
  · exact h1 z hz he
  · exact h2 z (by omega) hz'

lemma from_right (h : Valid m u x j) (e : j < i + 6*m.S) : Cover m u x i j := by
  intro z hz hz'
  exact ⟨j, by omega, by omega, h⟩

lemma big60 (m : Machine P) : 60 < 6 * m.S := by have := m.big; unfold D at this; omega

lemma symbol_region (m : Machine P) (v : Bits) (hv : Found P u v)
    (hr : Reads x i (v.reverse.flatMap m.A))
    (hh : Plain m.c x (i+(v.reverse.flatMap m.A).length) 0 []) :
    Plain m.c x i (22*v.length) v ∧ Cover m u x i (i+(v.reverse.flatMap m.A).length) := by
  induction v using List.reverseRecOn generalizing i with
  | nil =>
    change Plain _ _ (i+((0:ℕ):ℤ)) 0 [] at hh
    simp only [Nat.cast_zero,add_zero] at hh
    refine ⟨hh, ?_⟩
    intro k hl hk
    simp at hk; omega
  | append_singleton v a ih =>
    have e : (v ++ [a]).reverse.flatMap m.A = m.A a ++ v.reverse.flatMap m.A := by simp
    rw [e] at hr hh ⊢
    have el : (m.A a ++ v.reverse.flatMap m.A).length =
        (m.A a).length + (v.reverse.flatMap m.A).length := List.length_append
    rw [el, Nat.cast_add, ← add_assoc] at hh ⊢
    obtain ⟨hra,hrv⟩ := reads_append.1 hr
    have hv' : Found P u v := hv.sub ⟨[],[a],by simp⟩
    obtain ⟨h1,h2⟩ := ih hv' hrv hh
    have h3 := symbol_port m hra h1
    rw [List.length_append, List.length_singleton, Nat.mul_succ, Nat.add_comm (22*v.length) 22]
    refine ⟨h3, Cover.join ?_ h2⟩
    have := big60 m
    exact from_right ⟨v,_,hv',Or.inl h1⟩ (by rw [m_sy]; omega)

lemma delay_region (m : Machine P) (n t : ℕ) (hr : Reads x i (rp n m.L))
    (hh : Port m.c x (i+(rp n m.L).length) t (2+22*n) u) :
    (∃ t', Port m.c x i t' 2 u) ∧ Cover m u x i (i+(rp n m.L).length) := by
  induction n generalizing t with
  | zero =>
    simp only [rp_zero,List.length_nil,Nat.cast_zero,add_zero, Nat.mul_zero] at hh ⊢
    exact ⟨⟨_,hh⟩,fun z h h' => by omega⟩
  | succ n ih =>
    have e : rp (n+1) m.L = rp n m.L ++ m.L := by rw [rp_add, rp_succ 0, rp_zero, List.append_nil]
    rw [e, List.length_append, Nat.cast_add, ← add_assoc, Nat.mul_succ,
      show 2 + (22*n + 22) = 22+(2+22*n) by omega] at hh
    rw [e] at hr ⊢
    rw [List.length_append, Nat.cast_add, ← add_assoc]
    obtain ⟨ha,hb⟩ := reads_append.1 hr
    have h1 := delay_port m (by omega : 1 ≤ 2+22*n) hb hh
    obtain ⟨ht,h2⟩ := ih _ ha h1
    have := big60 m
    exact ⟨ht,h2.join (from_right ⟨u,_,found_init P u,Or.inr ⟨_,hh⟩⟩ (by rw [m_ln]; omega))⟩

lemma centre_run (m : Machine P) (u : Bits) :
    (∃ t, Port m.c (initial m u) 0 t 2 u) ∧
      Cover m u (initial m u) 0 (centre m u).length := by
  let x := initial m u
  let k := (centre m u).length
  have r : Plain m.c x k 0 [] := by
    apply right_port m
    intro j
    rw [← Nat.cast_add]
    exact start_reads_right (seed m u) j
  have hr : Reads x 0 (centre m u) := start_centre (seed m u)
  have hv : Found P u u := found_init P u
  have hz : 12 < 6*m.S := by have := big60 m; omega
  generalize hq : rp u.length m.L = q
  have e : (k : ℤ) = (0:ℤ) + q.length + mu.length + m.pad.length +
      (u.reverse.flatMap m.A).length := by
    unfold k centre
    rw [hq]
    simp only [List.length_append, Nat.cast_add]; omega
  unfold centre at hr
  rw [hq] at hr
  obtain ⟨hq',hr⟩ := reads_append.1 hr
  obtain ⟨hm,hr⟩ := reads_append.1 hr
  obtain ⟨hp,ha⟩ := reads_append.1 hr
  rw [e] at r
  obtain ⟨h1,h2⟩ := symbol_region m u hv ha r
  have h3 := pad_port m hp h1
  have h4 := marker_port m hm h3
  subst q
  obtain ⟨ht,h5⟩ := delay_region m u.length 0 hq' h4
  refine ⟨ht, ?_⟩
  change Cover _ _ _ _ (k:ℤ)
  rw [e]
  have hm6 : mu.length = 6 := rfl
  exact h5.join ((from_right ⟨u,_,hv,Or.inl h3⟩ (by omega)).join
    ((from_right ⟨u,_,hv,Or.inl h1⟩ (by rw [m_pd]; omega)).join h2))

end Train
namespace Train
open OMA.S_mo_483436 Oca CtsU Function

variable {P : Program} (m : Machine P)

def posn (n : ℕ) : ℤ := -((6*m.S*n : ℕ) : ℤ)
lemma posn0 : posn m 0 = 0 := by simp [posn]
lemma posn_next (n : ℕ) : posn m (n+1) + 6*m.S = posn m n := by
  simp only [posn, Nat.mul_succ]; push_cast; omega

def phase (P : Program) (n : ℕ) := P.getD (n % P.length) []

lemma phase_eq (hp : P ≠ []) (n : ℕ) :
    phase P n = P[n % P.length]'(Nat.mod_lt n (List.length_pos_of_ne_nil hp)) := by
  unfold phase
  rw [List.getD_eq_getElem]

lemma phase_mem (hp : P ≠ []) (n : ℕ) : phase P n ∈ P := by
  rw [phase_eq hp]; exact List.getElem_mem _

lemma length_B (w : Program) (hw : ∀ p ∈ w, p ∈ P) :
    (w.flatMap (fun p => (m.B p).reverse)).length = 6*m.S*w.length := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rw [List.flatMap_cons, List.length_append, List.length_reverse, (m.wr p (hw p (by simp))).width,
        ih (fun a ha => hw a (by simp [ha])), List.length_cons, Nat.mul_succ, Nat.add_comm]

lemma left_read (hp : P ≠ []) (u : Bits) (n : ℕ) :
    Reads (initial m u) (posn m (n+1)) (m.B (phase P n)) := by
  let i := n % P.length
  let k := n / P.length
  have hi : i < P.length := Nat.mod_lt _ (List.length_pos_of_ne_nil hp)
  have hl : i + P.length * k = n := Nat.mod_add_div _ _
  have ep : P = P.take i ++ (phase P n :: P.drop (i+1)) := by
    rw [phase_eq hp, List.getElem_cons_drop, List.take_append_drop]
  have hr := start_reads_left (seed m u) k
  let f := fun p => (m.B p).reverse
  have hlen := length_B m P (fun _ h => h)
  change Reads (initial m u) (-(((P.flatMap f).length * k + (P.flatMap f).length : ℕ) : ℤ))
    (P.flatMap f).reverse at hr
  have he : (P.flatMap f).reverse = ((P.drop (i+1)).flatMap f).reverse ++
      (m.B (phase P n) ++ ((P.take i).flatMap f).reverse) := by
    conv => lhs; rw [ep]
    rw [List.flatMap_append, List.flatMap_cons, List.reverse_append, List.reverse_append, List.append_assoc]
    simp only [f, List.reverse_reverse]
  rw [he] at hr
  have h1 := (reads_append.1 (reads_append.1 hr).2).1
  have hcut : ((P.drop (i+1)).flatMap f).length = 6*m.S*(P.length-(i+1)) := by
    rw [length_B m _ (fun p h => List.mem_of_mem_drop h),List.length_drop]
  rw [List.length_reverse, hcut, hlen] at h1
  have ez : 6*m.S*(P.length-(i+1)) + 6*m.S*(n+1) = 6*m.S*P.length*k + 6*m.S*P.length := by
    rw [← Nat.left_distrib, Nat.mul_assoc (6*m.S) P.length k, ← Nat.left_distrib]
    congr 1; omega
  have heq : -(((6*m.S*P.length*k + 6*m.S*P.length : ℕ) : ℤ)) +
        ((6*m.S*(P.length-(i+1)) : ℕ) : ℤ) = posn m (n+1) := by
    rw [← ez, Nat.cast_add, posn]; omega
  rwa [heq] at h1

lemma stage_next (P : Program) (u : Bits) (n : ℕ) :
    stage P u (n+1) = ctsStep P (stage P u n) := iterate_succ_apply' _ _ _

lemma stage_idx {u : Bits} (h : Live P u) (n : ℕ) : (stage P u n).1 = n % P.length := by
  induction n with
  | zero => change 0 = _; rw [Nat.zero_mod]
  | succ n ih =>
    rw [stage_next]
    have h1 := h n
    generalize stage P u n = v at ih h1 ⊢
    obtain ⟨i,w⟩ := v
    cases w with
    | nil => exact (h1 rfl).elim
    | cons a w =>
      change i = _ at ih
      change (i+1)%P.length = _
      rw [ih, Nat.mod_add_mod]

lemma advance {u : Bits} {n : ℕ} {a : Bool} {w : Bits} (h : Live P u)
    (e : (stage P u n).2 = a::w) :
    (stage P u (n+1)).2 = w ++ issued (phase P n) a := by
  have eh : stage P u n = (n % P.length,a::w) := Prod.ext (stage_idx h n) e
  rw [stage_next, eh]
  cases a <;> simp [ctsStep,issued,phase]

structure AtPort (u : Bits) (n t l : ℕ) : Prop where
  seen : Port m.c (initial m u) (posn m n) t l (stage P u n).2
  bound : l ≤ m.c

variable {m} {u : Bits} {n t l : ℕ}

lemma AtPort.next (h : AtPort m u n t l) (hp : P ≠ []) (hl : Live P u)
    {a : Bool} {w : Bits} (he : (stage P u n).2 = a::w) :
    AtPort m u (n+1) (2*m.S+(t+waitTime m.c l (issued (phase P n) a).length))
      (leftTime m.c (issued (phase P n) a).length) := by
  constructor
  · rw [advance hl he]
    have b := m.wr _ (phase_mem hp n)
    refine block_port b (left_read m hp u n) ?_ h.bound
    rw [b.width, Nat.cast_mul, Nat.cast_ofNat, posn_next, ← he]
    exact h.seen
  · unfold leftTime; omega

lemma at_every (m : Machine P) (hp : P ≠ []) (hl : Live P u) (n : ℕ) :
    ∃ t l, AtPort m u n t l := by
  induction n with
  | zero =>
    obtain ⟨t,ht⟩ := (centre_run m u).1
    exact ⟨t,2,by rw [posn0]; exact ht, by have := m.pos; omega⟩
  | succ n ih =>
    obtain ⟨t,l,h⟩ := ih
    have hh := hl n
    cases he : (stage P u n).2 with
    | nil => exact (hh he).elim
    | cons a w => exact ⟨_,_,h.next hp hl he⟩

end Train
namespace Train
open OMA.S_mo_483436 Oca CtsU Function
variable {P : Program} (m : Machine P) {u : Bits}

theorem covered (hp : P ≠ []) (hl : Live P u) (i : ℤ) :
    ∃ z, i ≤ z ∧ z < i + 6*m.S ∧ Valid m u (initial m u) z := by
  by_cases hi : i < 0
  · let k := (-i).toNat / (6*m.S)
    have h0 := m_pos m
    have h1 := Nat.mod_lt (-i).toNat (by omega : 0 < 6*m.S)
    have h2 : (-i).toNat % (6*m.S) + 6*m.S*k = (-i).toNat := Nat.mod_add_div _ _
    obtain ⟨t,l,h⟩ := at_every m hp hl k
    exact ⟨posn m k, by unfold posn; omega, by unfold posn; omega,
      (stage P u k).2,l,⟨k,List.infix_refl _⟩,Or.inr ⟨t,h.seen⟩⟩
  by_cases h : i < (centre m u).length
  · exact (centre_run m u).2 i (by omega) h
  let a := (centre m u).length
  let d := (i - (a:ℤ)).toNat
  let k := d / m.R.length
  let z := a + m.R.length*(k+1)
  have h0 := m_width m
  have h3 := m.big
  have h4 : 0 < m.R.length := by unfold D at h0; omega
  have h5 : (a:ℤ) ≤ i := by exact le_of_not_gt h
  have h6 : (d:ℤ) = i - a := by unfold d; omega
  have h1 := Nat.mod_lt d h4
  have h2 : d % m.R.length + m.R.length*k = d := Nat.mod_add_div _ _
  refine ⟨z, by unfold z; rw [Nat.mul_succ]; omega, by unfold z; rw [Nat.mul_succ]; omega,
    [], 0, (found_init P u).sub ⟨[],u,rfl⟩, Or.inl ?_⟩
  apply right_port m
  intro j
  have hz : (z:ℤ) + ((m.R.length*j : ℕ) : ℤ) =
      ((a + m.R.length * (k+1+j) : ℕ) : ℤ) := by
    unfold z; rw [Nat.mul_add m.R.length (k+1) j, ← Nat.add_assoc, Nat.cast_add (a + m.R.length*(k+1))]
  rw [hz]
  exact start_reads_right (seed m u) _

end Train
namespace Train
open OMA.S_mo_483436 Oca

/-- The first adjacent pair of movers in a true carrier supplies the synchronizing word. -/
def flag : Word := [1,1,1,2,2,1,1,1]
def bad : Word := [0,0,0]
def restC (c : ℕ) : Word := nul c ++ ([1,1] ++ nul c)
def stamp (c : ℕ) (v : Bits) : Word := flag ++ (restC c ++ data c v)
def Safe (c : ℕ) (u : Bits) (x : Word) : Prop :=
  ¬ bad <:+: x ∧ ∀ v, stamp c v <:+: x → (true :: v) <:+: u

variable {c : ℕ} {u v : Bits} {x y : Word}

lemma nul_cons (k : ℕ) (x : Word) : nul (k+1) ++ x = 2 :: 2 :: 1 :: (nul k ++ x) := by
  unfold nul
  rw [rp_succ,List.append_assoc]
  rfl

lemma nul_two (k : ℕ) (h : 2 ≤ k) (x : Word) :
    ∃ y, nul k ++ x = 2::2::1::2::y := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m+1+1 := ⟨k-2,by omega⟩
  rw [nul_cons,nul_cons]
  exact ⟨_,rfl⟩

lemma after_nuls {n m : ℕ} {x y : Word} (h : nul n ++ (1::x) <+: nul m ++ (1::y)) :
    n = m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [nul_cons] at h
      exact False.elim ((by decide : (1:Letter) ≠ 2) (List.cons_prefix_cons.1 h).1)
  | succ n ih =>
    rw [nul_cons] at h
    cases m with
    | zero => exact False.elim ((by decide : (2:Letter) ≠ 1) (List.cons_prefix_cons.1 h).1)
    | succ m =>
      rw [nul_cons] at h
      simp only [List.cons_prefix_cons, true_and] at h
      exact congrArg Nat.succ (ih h)

lemma parse_prefix (hc : 10 ≤ c) (n : ℕ) (h : data c v <+: packets c u n) : v <+: u := by
  induction v generalizing u with
  | nil => exact List.nil_prefix
  | cons b v ih =>
    rw [data_cons] at h
    cases u with
    | nil =>
      cases n with
      | zero => have := h.length_le; rw [List.length_append,len_cp,J] at this; change _ ≤ 0 at this; omega
      | succ n =>
        change cp c b ++ data c v <+: rp (n+1) (hp c) at h
        rw [rp_succ, cp, hp, List.append_assoc, List.append_assoc (nul (3*c+46))] at h
        have e : cap c b = 3*c+46 := after_nuls h
        unfold cap at e; split at e <;> omega
    | cons a u =>
      rw [packets_cons] at h
      have h1 := h
      rw [cp,cp,List.append_assoc,List.append_assoc (nul (cap c a))] at h1
      have e : cap c b = cap c a := after_nuls h1
      have e1 : b = a := by cases a <;> cases b <;> simp [cap] at * <;> omega
      subst a
      exact List.cons_prefix_cons.2 ⟨rfl,ih ((List.prefix_append_right_inj _).1 h)⟩

lemma Safe.empty (c : ℕ) (u : Bits) : Safe c u [] := by
  constructor
  · intro e; have := e.length_le; change 3 ≤ 0 at this; omega
  · intro v e
    have := e.length_le
    rw [stamp,List.length_append] at this
    change 8 + _ ≤ 0 at this
    omega

lemma Safe.ext (h : Safe c u x) {a : Letter} (h0 : ¬bad <+: a :: x)
    (h1 : ∀ v, stamp c v <+: a :: x → (true :: v) <:+: u) :
    Safe c u (a::x) := by
  rw [Safe,List.infix_cons_iff]
  refine ⟨not_or_intro h0 h.1, fun v hv => ?_⟩
  exact (List.infix_cons_iff.1 hv).elim (h1 v) (h.2 v)

lemma Safe.free (h : Safe c u x) {a : Letter} (h0 : ¬bad <+: a :: x)
    (h1 : ¬flag <+: a :: x) : Safe c u (a::x) :=
  h.ext h0 fun _ e => False.elim (h1 ((List.prefix_append _ _).trans e))

lemma Safe.two (h : Safe c u x) : Safe c u (2::x) :=
  h.free (fun e => (by decide : (0:Letter) ≠ 2) (List.cons_prefix_cons.1 e).1)
    (fun e => (by decide : (1:Letter) ≠ 2) (List.cons_prefix_cons.1 e).1)

lemma Safe.one (h : Safe c u x) (e : ¬([1,1,2,2,1,1,1] : Word) <+: x) : Safe c u (1::x) :=
  h.free (fun e => (by decide : (0:Letter) ≠ 1) (List.cons_prefix_cons.1 e).1)
    (fun z => e (List.cons_prefix_cons.1 z).2)

lemma Safe.zero (h : Safe c u x) (e : ¬([0,0] : Word) <+: x) : Safe c u (0::x) :=
  h.free (fun z => e (List.cons_prefix_cons.1 z).2)
    (fun z => (by decide : (1:Letter) ≠ 0) (List.cons_prefix_cons.1 z).1)

lemma Safe.nuls (h : Safe c u x) (e : ¬([1,1,2,2,1,1,1] : Word) <+: x) (k : ℕ) :
    Safe c u (nul k ++ x) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [nul_cons]
    refine (ih.one ?_).two.two
    cases k with
    | zero => exact e
    | succ k => rw [nul_cons]; simp [List.cons_prefix_cons]

lemma Safe.pair {z : Word} (h : Safe c u (2::z)) : Safe c u (1::1::2::z) :=
  (h.one (by simp [List.cons_prefix_cons])).one (by simp [List.cons_prefix_cons])

lemma Safe.pre (h : Safe c u x) (e : x = [] ∨ ∃ z, x = 2::z) (k : ℕ) :
    Safe c u (nul k ++ x) := by
  apply h.nuls _ k
  rcases e with rfl | ⟨z,rfl⟩ <;> simp [List.cons_prefix_cons]

lemma Safe.sep (h : Safe c u x) (e : ∃ z, x = 2::2::1::2::z) (k : ℕ) :
    Safe c u (nul k ++ (1::1::x)) := by
  obtain ⟨z,rfl⟩ := e
  exact h.pair.nuls (by simp [List.cons_prefix_cons]) k

lemma Safe.tails (h : Safe c u x) (e : ¬([0,0] : Word) <+: x) (k : ℕ) :
    Safe c u (rp k [2,1,0] ++ x) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [rp_succ, List.append_assoc]
    change Safe _ _ (2::1::0::_)
    refine ((ih.zero ?_).one (by simp [List.cons_prefix_cons])).two
    cases k with
    | zero => exact e
    | succ k =>
      rw [rp_succ,List.append_assoc]
      simp [List.cons_prefix_cons]

end Train
namespace Train
open OMA.S_mo_483436 Oca
variable {c : ℕ} {u v : Bits} {x y : Word}

def Calm (x : Word) := x = [] ∨ ∃ z, x = 2::2::1::z ∧ (z = [] ∨ ∃ y, z = 2::y)

lemma Calm.weak (h : Calm x) : x = [] ∨ ∃ z, x = 2::z := by
  rcases h with h|⟨z,rfl,_⟩
  · exact Or.inl h
  · exact Or.inr ⟨_,rfl⟩

lemma Calm.pre (h : Calm x) (k : ℕ) : Calm (nul k ++ x) := by
  cases k with
  | zero => exact h
  | succ k =>
    rw [nul_cons]
    exact Or.inr ⟨_,rfl,by
      cases k with
      | zero => exact h.weak
      | succ k => rw [nul_cons]; exact Or.inr ⟨_,rfl⟩⟩

lemma Safe.header (hc : 10 ≤ c) (h : Safe c u x) (hx : Calm x) :
    Safe c u (hp c ++ x) := by
  have h0 := (h.pre hx.weak c).pre (Or.inr (by
    obtain ⟨z,he⟩ := nul_two c (by omega) x
    rw [he]; exact ⟨_,rfl⟩)) 1
  have h1 := h0.tails (by change ¬ _ <+: 2::2::1::_; simp [List.cons_prefix_cons]) (c+1)
  rw [rp_succ,List.append_assoc] at h1
  have h2 := ((h1.one (by simp [List.cons_prefix_cons])).one
    (by simp [List.cons_prefix_cons])).one (by simp [List.cons_prefix_cons])
  have h3 := h2.nuls (by simp [List.cons_prefix_cons]) c
  have h4 : Safe c u (rp 2 [0,2,1] ++ ([0,2,2,1,2,1,0,0] ++
      (nul c ++ ([1,1,1] ++ (rp (c+1) [2,1,0] ++ (nul 1 ++ (nul c ++ x))))))) := by
    rw [rp_succ c,List.append_assoc [2,1,0]]
    obtain ⟨z,hz⟩ := nul_two c (by omega)
        ([1,1,1] ++ (([2,1,0] : Word) ++ (rp c [2,1,0] ++ (nul 1 ++ (nul c ++ x)))))
    change Safe c u (nul c ++ ([1,1,1] ++ (([2,1,0] : Word) ++
      (rp c [2,1,0] ++ (nul 1 ++ (nul c ++ x)))))) at h3
    rw [hz] at h3 ⊢
    change Safe c u (0::2::1::0::2::1::0::2::2::1::2::1::0::0::2::2::1::2::z)
    repeat' first | exact h3 | apply Safe.two | refine Safe.one ?_ (by simp [List.cons_prefix_cons]) |
      refine Safe.zero ?_ (by simp [List.cons_prefix_cons])
  have h5 := h4.tails (by change ¬ _ <+: 0::2::_; simp [List.cons_prefix_cons]) 6
  simp only [hp,hdr,List.append_assoc]
  apply Safe.nuls
  · exact h5.one (by change ¬ _ <+: 2::1::_; simp [List.cons_prefix_cons])
  · change ¬ _ <+: 1::2::_; simp [List.cons_prefix_cons]

lemma hp_start (c : ℕ) (x : Word) : Calm (hp c ++ x) := by
  rw [hp,List.append_assoc]
  obtain ⟨z,hz⟩ := nul_two (3*c+46) (by omega) (hdr 6 2 c (c+1) ++ nul c ++ x)
  exact Or.inr ⟨_,hz,Or.inr ⟨_,rfl⟩⟩

lemma headers_safe (hc : 10 ≤ c) (u : Bits) (n : ℕ) :
    Safe c u (rp n (hp c)) ∧ Calm (rp n (hp c)) := by
  induction n with
  | zero => exact ⟨Safe.empty _ _, Or.inl rfl⟩
  | succ n ih => rw [rp_succ]; exact ⟨ih.1.header hc ih.2,hp_start _ _⟩

end Train
namespace Train
open OMA.S_mo_483436 Oca

variable {c : ℕ} {u v : Bits} {x y : Word}

lemma cp_fmt (c : ℕ) (a : Bool) (x : Word) :
    cp c a ++ x = nul (cap c a) ++
    (1::1::(nul (cb c a) ++ (1::1::(restC c ++ x)))) := by
  simp only [cp,car,restC,List.append_assoc,List.cons_append,List.nil_append]

lemma Safe.more (h : Safe c u x) (a : Bool) : Safe c (a::u) x :=
  ⟨h.1, fun v e => (h.2 v e).trans (List.suffix_cons _ _).isInfix⟩

lemma packets_safe (hc : 10 ≤ c) (u : Bits) (n : ℕ) :
    Safe c u (packets c u n) ∧ Calm (packets c u n) := by
  induction u with
  | nil => exact headers_safe hc [] n
  | cons a u ih =>
    rw [packets_cons,cp_fmt]
    have h0 := (ih.1.more a).pre ih.2.weak c
    have h1 : Safe c (a::u) (restC c ++ packets c u n) := by
      rw [restC,List.append_assoc,List.append_assoc]
      exact h0.sep (nul_two c (by omega) _) c
    have hh : ∃ z, restC c ++ packets c u n = 2::2::1::2::z := by
      rw [restC,List.append_assoc]; exact nul_two _ (by omega) _
    have h2 := h1.sep hh (cb c a)
    constructor
    · cases a with
      | false => exact h2.sep (nul_two c (by omega) _) _
      | true =>
        have h3 : Safe c (true::u) (flag ++ (restC c ++ packets c u n)) := by
          change Safe _ _ (1::1::1::2::2::1::1::1::_)
          apply Safe.ext h2.pair (by simp [bad,List.cons_prefix_cons])
          intro v e
          change flag ++ (restC c ++ data c v) <+: flag ++ (restC c ++ packets c u n) at e
          rw [List.prefix_append_right_inj,List.prefix_append_right_inj] at e
          exact (List.cons_prefix_cons.2 ⟨rfl,parse_prefix hc n e⟩).isInfix
        rw [show cap c true = (4*c+54)+1 by simp [cap], nul_add,List.append_assoc]
        exact h3.two.two.pre (Or.inr ⟨_,rfl⟩) _
    · obtain ⟨z,hz⟩ := nul_two (cap c a) (by unfold cap; split <;> omega)
        (1::1::(nul (cb c a) ++ (1::1::(restC c ++ packets c u n))))
      exact Or.inr ⟨_,hz,Or.inr ⟨_,rfl⟩⟩

lemma plain_safe (hc : 10 ≤ c) (u : Bits) (n l : ℕ) :
    Safe c u (nul l ++ packets c u n) ∧ Calm (nul l ++ packets c u n) :=
  ⟨(packets_safe hc u n).1.pre (packets_safe hc u n).2.weak l,(packets_safe hc u n).2.pre l⟩

lemma Safe.marker (h : Safe c u x) (hx : Calm x) : Safe c u (M ++ x) := by
  have h1 : Safe c u (1::1::1::x) := by
    rcases hx with rfl|⟨z,rfl,hz⟩
    · exact ((h.one (by simp)).one (by simp [List.cons_prefix_cons])).one
        (by simp [List.cons_prefix_cons])
    rcases hz with rfl|⟨y,rfl⟩ <;>
      exact ((h.one (by simp [List.cons_prefix_cons])).one (by simp [List.cons_prefix_cons])).one
        (by simp [List.cons_prefix_cons])
  exact h1.two.two.zero (by simp [List.cons_prefix_cons])

lemma stream_safe (hc : 10 ≤ c) (u : Bits) (n l t : ℕ) :
    Safe c u (stream c t l u n) := by
  simp only [stream, polar, lead, List.append_assoc, Z]
  have h := (plain_safe hc u n l).1.marker (plain_safe hc u n l).2
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [rp_succ,List.append_assoc]
    refine (ih.one ?_).two.zero (by simp [List.cons_prefix_cons])
    cases t with
    | zero => change ¬ _ <+: 0::_; simp [List.cons_prefix_cons]
    | succ t => rw [rp_succ,List.append_assoc]; simp [List.cons_prefix_cons]

lemma stamp_in_data (c : ℕ) (u : Bits) : stamp c u <:+: data c (true::u) := by
  rw [data_cons,cp_fmt,show cap c true = (4*c+54)+1 by simp [cap],nul_add,List.append_assoc]
  refine ⟨nul (4*c+54) ++ [2,2], [], ?_⟩
  rw [List.append_nil,List.append_assoc]; rfl

end Train
namespace Train
open OMA.S_mo_483436 Oca Asm

lemma bad_odd (c : ℕ) (v : Bits) :
    bad <:+: thru F (data c (true::v)) [0] := by
  have h : Gate F (nul (cap c true)) [0] (rp (cap c true) [2,1,0]) [0] :=
    (by decide : Gate F [2,2,1] [0] [2,1,0] [0]).streams _
  rw [data_cons, cp_fmt, thru_append_stream, h.1, h.2,
    show cap c true = (4*c+54)+1 by simp [cap], rp_add, List.append_assoc]
  refine ⟨rp (4*c+54) [2,1,0] ++ [2,1], thru F
    (nul (cb c true) ++ (1::1::(restC c ++ data c v))) [0], ?_⟩
  rw [List.append_assoc,List.append_assoc]
  rfl

variable {x : Row} {i : ℤ} {t : ℕ} {z a b : Word} {P : Program} {m : Machine P} {u v : Bits}
lemma Shows.inside (hb : Shows x i 0 b) (ha : Shows x i t a) (hle : t+a.length ≤ b.length) :
    a <:+: b := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hle
  unfold Shows at hb ha
  rw [hn,col_add,col_add,Nat.zero_add,ha] at hb
  exact ⟨_,_,hb⟩

lemma packets_long (c : ℕ) (w : Bits) (n : ℕ) : n ≤ (packets c w n).length := by
  rw [packets,List.length_append,len_rp,len_hp]
  have hn := Nat.mul_le_mul_right n (by unfold D; omega : 1 ≤ 3 * D c)
  omega

lemma Valid.read (h : Valid m u x i) (ha : Shows x i t a) :
    ¬ bad <:+: a ∧ ∀ v, stamp m.c v <:+: a → Found P u (true::v) := by
  obtain ⟨w,l,hw,hr⟩ := h
  suffices ∃ b, Safe m.c w b ∧ a <:+: b by
    obtain ⟨b,hb,hab⟩ := this
    exact ⟨fun he => hb.1 (he.trans hab), fun v he => hw.sub (hb.2 v (he.trans hab))⟩
  let n := t+a.length
  have hh := packets_long m.c w n
  rcases hr with h0|⟨k,h0⟩
  · exact ⟨_,(plain_safe m.pos w n l).1, (h0 n).inside ha
      (by rw [List.length_append]; exact hh.trans (Nat.le_add_left _ _))⟩
  · exact ⟨_,stream_safe m.pos w n l k, (h0 n).inside ha
      (by rw [stream,List.length_append]; exact hh.trans (Nat.le_add_left _ _))⟩

def Pattern (c : ℕ) (w : Bits) (a : Word) : Prop :=
  a = data c w ∨ a = thru F (data c w) [0]

lemma Valid.report (h : Valid m u x i) (ha : Shows x i t a) (he : Pattern m.c (true::v) a) :
    Found P u (true::v) := by
  have hr := h.read ha
  rcases he with rfl|rfl
  · exact hr.2 v (stamp_in_data _ _)
  · exact (hr.1 (bad_odd _ _)).elim

end Train
namespace Train
open OMA.S_mo_483436 Oca Asm
variable {P : Program} {m : Machine P} {x y : Row} {i j : ℤ} {a b : Word}
    {u v w : Bits} {t s d r : ℕ}

/-- A word whose forward triangle reports the same bit string in a whole block of columns. -/
def Cert (m : Machine P) (w : Bits) (b : Word) := ∃ (x : Row) (i : ℤ) (t : ℕ),
  Reads (evol F x t) i b ∧
    ∀ d : ℕ, d < 6*m.S → ∃ r a, d + r + a.length ≤ b.length ∧
      Shows x (i+d) (t+r) a ∧ Pattern m.c w a

lemma col_copy (hx : Reads (evol F x t) i b) (hy : Reads (evol F y s) j b)
    (d r n : ℕ) (hle : d+r+n ≤ b.length) :
    col F x n (t+r) (i+d) = col F y n (s+r) (j+d) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [col,col,evol_add,evol_add, Nat.add_assoc, Nat.add_assoc s]
    refine congrArg₂ List.cons (evol_copy F r _ _ ?_) (ih _ (by omega))
    intro k hk hk'
    have h1 := hx (d+k.toNat) (by omega)
    have h2 := hy (d+k.toNat) (by omega)
    rw [show i + d + k = i + (↑(d+k.toNat) : ℤ) by omega,
      show j + d + k = j + (↑(d+k.toNat) : ℤ) by omega]
    exact h1.trans h2.symm

lemma Cert.sound (hc : Cert m (true::v) b) (hp : P ≠ []) (hl : Live P u)
    (ho : occurs F (seed m u) b) : Found P u (true::v) := by
  obtain ⟨x,i,t,hx,hr⟩ := hc
  obtain ⟨s,j,hy⟩ := occurs_iff_reads.1 ho
  rw [cell_fun] at hy
  obtain ⟨z,hz,hz',hv⟩ := covered m hp hl j
  let d := (z-j).toNat
  have he : z = j+d := by unfold d; omega
  rw [he] at hv
  obtain ⟨r,a,hle,ha,ha'⟩ := hr d (by omega)
  refine hv.report (t := s+r) ?_ ha'
  unfold Shows initial
  rw [← col_copy hx hy d r a.length hle]
  exact ha

lemma diag_len (x : Row) (n t : ℕ) (i : ℤ) : (diag F x n t i).length = n := by
  induction n generalizing t i with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) (ih (t+1) (i-1))

lemma diag_pre {n : ℕ} (h : diag F x n t i = b) (he : a <+: b)
    (hl : a.length = r) : diag F x r t i = a := by
  have h1 := he.length_le
  rw [← h,diag_len] at h1
  obtain ⟨w,hw⟩ := he
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h1
  rw [hk,diag_add,← hw] at h
  rw [← hl]
  exact (List.append_inj h (diag_len _ _ _ _)).1

lemma gap_add (a b : ℕ) : gap (a+b) = gap a ++ gap b := rp_add a b _

lemma gap_prefix (n r : ℕ) (hr : r ≤ 2*n) :
    ∃ a, a <+: gap n ∧ a.length = r ∧ (∀ c w, Pattern c w (thru F (data c w) a)) := by
  let k := r/2
  have hk : k ≤ n := by unfold k; omega
  by_cases he : r = 2*k
  · refine ⟨gap k, ⟨gap (n-k),by rw [← gap_add,Nat.add_sub_of_le hk]⟩,
      by rw [len_gap,he], fun c w => Or.inl (blank_data ⟨k,rfl⟩ c w).1⟩
  · have he' : r = 2*k+1 := by unfold k at *; omega
    have e : n = k + (1+(n-k-1)) := by omega
    refine ⟨gap k ++ [0],?_, by rw [List.length_append,len_gap]; exact he'.symm,?_⟩
    · refine ⟨[1] ++ gap (n-k-1),?_⟩
      rw [List.append_assoc,← List.append_assoc [0]]
      change gap k ++ (gap 1 ++ gap (n-k-1)) = _
      rw [← gap_add,← gap_add]
      rw [← e]
    · intro c w
      exact Or.inr (by rw [thru_append_tape,(blank_data ⟨k,rfl⟩ c w).1])

lemma blank_read {c n : ℕ} (he : diag F x (2*n) t (i-1) = gap n)
    (ha : Shows x i t (data c w)) (hr : r ≤ 2*n) :
    ∃ a, a.length = (data c w).length ∧ Shows x (i-r) (t+r) a ∧ Pattern c w a := by
  obtain ⟨b,hb,hbl,hg⟩ := gap_prefix n r hr
  refine ⟨_,thru_length F (data c w) b,?_,hg c w⟩
  unfold Shows at ha ⊢
  have h := col_thru F x r (data c w).length t (i-1)
  rw [sub_add_cancel,ha,diag_pre he hb hbl] at h
  rw [thru_length]; exact h

end Train
namespace Train
open OMA.S_mo_483436 Oca Asm
variable {P : Program} {m : Machine P} {u v w : Bits} {t s d r k l n : ℕ}

lemma resting (hp : P ≠ []) (h : Shows (initial m u) (posn m k) 0 (Z r)) :
    diag F (initial m u) (6*m.S) (3*r) (posn m k-1) = m.U (phase P k) ∧
    Shows (initial m u) (posn m (k+1)) 0 (Z (2*m.S+r)) := by
  have b := m.wr _ (phase_mem hp k)
  have he : posn m (k+1) + (m.B (phase P k)).length = posn m k := by
    rw [b.width, Nat.cast_mul, Nat.cast_ofNat,posn_next]
  have hr := left_read m hp u k
  have hg : Gate F (Z r) (m.U (phase P k)) (Z r) (m.U (phase P k)) := b.rest.streams r
  constructor
  · have hd := (b.fit.run _ _ hr).2
    rw [he,b.width] at hd
    have hh := diag_acts F (initial m u) (6*m.S) (Z r).length 0 (posn m k-1)
    unfold Shows at h
    rw [sub_add_cancel,h,hd,hg.2,Nat.zero_add,len_Z] at hh
    exact hh
  · rw [Z,rp_add]
    exact b.fit.pass hr (he.symm ▸ h) hg

def signal (c t l : ℕ) := 3*t + (pulse c l false).length

lemma guard_fire (hp : P ≠ []) (h : AtPort m u k t l)
    (e : (stage P u k).2 = false :: (w ++ v)) :
    diag F (initial m u) (2*(3*m.S)) (signal m.c t l) (posn m k-1) = gap (3*m.S) ∧
    Shows (initial m u) (posn m k) (signal m.c t l) (data m.c w) := by
  have hz := h.seen 0
  rw [e,stream_cons,packets_add] at hz
  obtain ⟨hz,hh⟩ := shows_append.1 hz
  rw [Nat.zero_add,len_Z] at hh
  obtain ⟨hh,hd⟩ := shows_append.1 hh
  refine ⟨?_,(shows_append.1 hd).1⟩
  have b := m.wr _ (phase_mem hp k)
  obtain ⟨y,hy,hg⟩ := b.fire l h.bound false
  obtain ⟨j,rfl⟩ := hy.empty rfl
  have hl := congrArg List.length hg.2
  rw [acts_length,b.fit.wd,b.width,len_gap] at hl
  rw [show j = 3*m.S by omega] at hg
  unfold Shows at hh
  rw [show 2*(3*m.S) = 6*m.S by omega,signal,diag_acts,sub_add_cancel,
    (resting hp hz).1,hh,hg.2]

lemma AtPort.advance_many (hp : P ≠ []) (hl : Live P u)
    (h : AtPort m u k t l) (n : ℕ) :
    ∃ t' l', AtPort m u (k+n) t' l' ∧
      t + (2*m.S)*n ≤ t' ∧ t' ≤ t + (2*m.S + 2*D m.c)*n := by
  induction n with
  | zero => exact ⟨t,l,h, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨t',l',ha,hl',hu'⟩ := ih
    have hh := hl (k+n)
    cases he : (stage P u (k+n)).2 with
    | nil => exact (hh he).elim
    | cons a w =>
      have hb := (m.wr _ (phase_mem hp (k+n))).ok
      have hc := issued_bound (p := phase P (k+n)) a
      have hd := ha.bound
      rw [← Nat.add_assoc, Nat.mul_succ, Nat.mul_succ]
      refine ⟨_,_,ha.next hp hl he,by omega,?_⟩
      unfold good at hb
      unfold D at *
      unfold waitTime
      omega

end Train
namespace Train
open OMA.S_mo_483436 Oca Asm
variable {P : Program} {m : Machine P} {u v w : Bits} {t s d r k l n : ℕ}

def span (S n : ℕ) := 6*S*(n+1)
def epoch (S t n : ℕ) := 3*t+6*S*n

lemma fits {c S : ℕ} (hb : 100*D c ≤ S) (hl : l ≤ c) (hn : 1 ≤ n)
    (hw : w.length ≤ n+4) (h0 : t + 2*S*n ≤ s) (h1 : s ≤ t + (2*S+2*D c)*n) :
    epoch S t n ≤ signal c s l ∧
    signal c s l + 6*S + (data c w).length ≤ epoch S t n + span S n := by
  have hp : (pulse c l false).length ≤ 6*D c := by
    rw [pulse,lead,List.length_append,List.length_append,len_cp,len_M,nul_length,D,J]; omega
  have hu : (data c w).length ≤ 3*D c*(n+4) := by
    rw [len_data]
    exact Nat.mul_le_mul (by unfold D J; omega) hw
  have hm := Nat.mul_le_mul_right n hb
  have hd := Nat.mul_le_mul_left (D c) hn
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc 2] at h1
  rw [Nat.mul_assoc] at h0 hm
  rw [Nat.mul_add, Nat.mul_assoc 3] at hu
  rw [epoch,span,signal,Nat.mul_succ,Nat.mul_assoc 6]
  omega

lemma make_cert {b : Word} (hp : P ≠ []) (hl : Live P u)
    (h : AtPort m u k t l) (hn : 1 ≤ n) (hw : w.length ≤ n+4)
    (e : (stage P u (k+n)).2 = false :: (w ++ v))
    (hb : b.length = span m.S n)
    (hr : Reads (evol F (initial m u) (epoch m.S t n)) (posn m (k+n+1)) b) :
    Cert m w b := by
  obtain ⟨s,l',h',h0,h1⟩ := h.advance_many hp hl n
  obtain ⟨hd,ha⟩ := guard_fire hp h' e
  obtain ⟨h2,h3⟩ := fits m.big h'.bound hn hw h0 h1
  refine ⟨_,_,_,hr,?_⟩
  intro d hd'
  obtain ⟨a,he,hs,hp'⟩ := blank_read hd ha (r := 6*m.S-d) (by omega)
  let z := signal m.c s l' + (6*m.S-d) - epoch m.S t n
  refine ⟨z,a,by unfold z; omega,?_,hp'⟩
  have hpos := posn_next m (k+n)
  rw [show posn m (k+n+1) + (d:ℤ) = posn m (k+n) - ((6*m.S-d:ℕ) : ℤ) by omega,
      show epoch m.S t n + z = signal m.c s l' + (6*m.S-d) by unfold z; omega]
  exact hs

end Train
namespace Train
open OMA.S_mo_483436 Oca Asm
variable {P : Program} {m : Machine P} {u v w : Bits} {t s d r k l n : ℕ}

def belt (m : Machine P) (k n : ℕ) := (List.range n).flatMap fun d => m.U (phase P (k+d))

lemma belt_succ (m : Machine P) (k n : ℕ) :
    belt m k (n+1) = m.U (phase P k) ++ belt m (k+1) n := by
  rw [belt,belt,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
  rw [Nat.add_zero]
  congr 2
  funext d
  rw [show k+d.succ = k+1+d by omega]

lemma belt_reset (m : Machine P) (e : k % P.length = 0) (n : ℕ) :
    belt m (k+1) n = belt m 1 n := by
  have he (d : ℕ) : phase P (k+1+d) = phase P (1+d) := by
    rw [phase,phase,Nat.add_assoc,← Nat.mod_add_mod,e,Nat.zero_add]
  simp only [belt,he]

lemma diag_belt (hp : P ≠ []) (h : Shows (initial m u) (posn m k) 0 (Z r)) (n : ℕ) :
    diag F (initial m u) (6*m.S*n) (3*r) (posn m k-1) = belt m k n := by
  induction n generalizing k r with
  | zero => rw [Nat.mul_zero]; rfl
  | succ n ih =>
    obtain ⟨hd,ha⟩ := resting hp h
    have e := posn_next m k
    rw [Nat.mul_succ, Nat.add_comm (6*m.S*n) _, diag_add, hd, belt_succ,
        show 3*r + 6*m.S = 3*(2*m.S+r) by omega,
        show posn m k - 1 - ((6*m.S : ℕ) : ℤ) = posn m (k+1) - 1 by omega, ih ha]

def sweep (n : ℕ) (a b : Word) : Word :=
  (List.range n).map fun d => (acts F (a.take (d+1)) b).getD (n-1-d) 0

lemma sweep_length (n : ℕ) (a b : Word) : (sweep n a b).length = n := by
  rw [sweep,List.length_map,List.length_range]

lemma sweep_reads {x : Row} {i : ℤ} {a b : Word} (h : Shows x (i+n) t a)
    (hb : diag F x n t (i+n-1) = b) (hl : n ≤ a.length) :
    Reads (evol F x (t+n)) i (sweep n a b) := by
  intro d hd
  rw [sweep_length] at hd
  have ha := h.pre (List.take_prefix (d+1) a)
  unfold Shows at ha
  rw [List.length_take,Nat.min_eq_left (by omega)] at ha
  have hh := evol_get F x n (d+1) t (n-1-d) (i+n-1) (by omega)
  rw [sub_add_cancel,ha,hb,show t+(d+1)+(n-1-d) = t+n by omega,
    show i+n-1-((n-1-d : ℕ) : ℤ) = i+d by omega] at hh
  simp only [sweep,List.getElem_map,List.getElem_range,List.getD_eq_getElem?_getD,hh,Option.getD_some]

def swept (m : Machine P) (n l : ℕ) (u : Bits) :=
  sweep (span m.S n) (stream m.c (2*m.S) l u (span m.S n)) (belt m 1 (n+1))

lemma swept_length (m : Machine P) (n l : ℕ) (u : Bits) :
    (swept m n l u).length = span m.S n := sweep_length _ _ _

lemma swept_reads (hp : P ≠ []) (e : k % P.length = 0) (h : AtPort m u (k+1) t l)
    (ht : 2*m.S ≤ t) (n : ℕ) :
    Reads (evol F (initial m u) (epoch m.S t n)) (posn m (k+1+n+1))
      (swept m n l (stage P u (k+1)).2) := by
  let L := span m.S n
  let j := posn m (k+1+n+1)
  let r := t-2*m.S
  have hj : j + (L:ℤ) = posn m (k+1) := by
    unfold j L span posn
    rw [show k+1+n+1 = k+1+(n+1) by omega,Nat.mul_add, Nat.cast_add]
    omega
  have h0 := h.seen L
  rw [show t = r + 2*m.S by unfold r; omega,stream_add] at h0
  obtain ⟨hz,ha⟩ := shows_append.1 h0
  rw [Nat.zero_add,len_Z,← hj] at ha
  have hd := diag_belt hp hz (n+1)
  rw [belt_reset m e,← hj] at hd
  rw [show epoch m.S t n = 3*r + L by unfold epoch L span r; rw [Nat.mul_succ]; omega]
  exact sweep_reads ha hd (by rw [stream,List.length_append]; exact
    (packets_long _ _ _).trans (Nat.le_add_left _ _))

end Train
namespace Train
open OMA.S_mo_483436 Oca CtsU Function
variable {P : Program} {m : Machine P} {u v w W : Bits} {k n : ℕ}

def startL (m : Machine P) (W : Bits) :=
  leftTime m.c (issued (phase P 0) (W.head?.getD false)).length

def report (m : Machine P) (W : Bits) (n : ℕ) : Word :=
  swept m n (startL m W) (stage P W 1).2

lemma report_ne (m : Machine P) (W : Bits) (n : ℕ) : report m W n ≠ [] := by
  intro e
  have h := congrArg List.length e
  rw [report,swept_length,List.length_nil,span] at h
  have := m_pos m
  exact (by positivity : 0 < 6*m.S*(n+1)).ne' h

lemma realize (hp : P ≠ []) (hl : Live P u) (hk : stage P u k = (0,W))
    (hn : 1 ≤ n) (hw : w.length ≤ n+4)
    (e : (stage P W (1+n)).2 = false :: (w ++ v)) :
    occurs F (seed m u) (report m W n) ∧ Cert m w (report m W n) := by
  have hmod := (stage_idx hl k).symm
  rw [hk] at hmod
  change k % P.length = 0 at hmod
  have he : ∀ j, stage P u (k+j) = stage P W j := by
    intro j
    rw [Nat.add_comm,stage,iterate_add_apply]
    change (ctsStep P)^[j] (stage P u k) = _
    rw [hk]; rfl
  have hlw := hl k
  rw [hk] at hlw
  obtain ⟨t,l,ha⟩ := at_every m hp hl k
  cases W with
  | nil => exact (hlw rfl).elim
  | cons a W =>
    have hb := ha.next hp hl (a := a) (w := W) (by rw [hk])
    have hc := swept_reads hp hmod hb (by omega) n
    have el : startL m (a::W) = leftTime m.c (issued (phase P k) a).length := by
      rw [startL,phase,phase,hmod,Nat.zero_mod]; rfl
    rw [he 1,← el] at hc
    constructor
    · apply occurs_iff_reads.2
      refine ⟨epoch m.S (2*m.S+(t+waitTime m.c l (issued (phase P k) a).length)) n,
        posn m (k+1+n+1),?_⟩
      rw [cell_fun]
      exact hc
    · rw [← el] at hb
      exact make_cert hp hl hb hn hw (by rw [Nat.add_assoc,he]; exact e)
        (swept_length _ _ _ _) hc

end Train
namespace Train
open OMA.S_mo_483436 Oca CtsU Primrec

lemma prim_rp (w : Word) : Primrec fun n => rp n w :=
  (nat_rec₁ [] ((list_append.comp (const w) snd).to₂
    : Primrec₂ fun (_ : ℕ) (x : Word) => w ++ x)).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [rp_succ,← ih]

lemma prim_seed {P : Program} (m : Machine P) : Primrec (seed m) := by
  have ha : Primrec fun u : Bits => u.reverse.flatMap m.A :=
    list_flatMap list_reverse ((dom_bool m.A).comp₂ .right)
  have hc : Primrec (centre m) :=
    list_append.comp ((prim_rp m.L).comp list_length)
      (list_append.comp (const mu) (list_append.comp (const m.pad) ha))
  exact pair (const _) (pair hc (const _))

def tick (p : Letter × Word) (x : Letter) : Letter × Word :=
  (F x p.1,p.2 ++ [F x p.1])

lemma tick_act (w : Word) (s : Letter) (v : Word) :
    (w.foldl tick (s,v)).2 = v ++ act F s w := by
  induction w generalizing s v with
  | nil => rw [List.foldl_nil,act,List.append_nil]
  | cons x w ih =>
    rw [List.foldl_cons,tick,ih,act,List.append_assoc]; rfl

lemma prim_act : Primrec₂ (act F) := by
  have hf : Primrec₂ F := dom_finite _
  have ht : Primrec₂ tick := by
    exact Primrec₂.mk (pair (hf.comp snd (fst.comp fst)) (list_append.comp (snd.comp fst)
      (list_cons.comp (hf.comp snd (fst.comp fst)) (const []))))
  have h : Primrec fun p : Letter × Word => p.2.foldl tick (p.1,[]) :=
    list_foldl (h := fun _ z => tick z.1 z.2) snd (pair fst (const []))
      (ht.comp₂ (fst.comp₂ .right) (snd.comp₂ .right))
  exact (snd.comp h).to₂.of_eq fun s w => tick_act w s []

lemma prim_acts : Primrec₂ (acts F) := by
  have h : Primrec fun p : Word × Word => p.1.foldl (fun w s => act F s w) p.2 :=
    list_foldl (h := fun _ z => act F z.2 z.1) fst snd
      (prim_act.comp₂ (snd.comp₂ .right) (fst.comp₂ .right))
  apply h.to₂.of_eq
  intro a b
  induction a generalizing b with
  | nil => rfl
  | cons s a ih => exact ih (act F s b)

lemma prim_step (P : Program) : Primrec (ctsStep P) := by
  let step := fun (p : ℕ × Bits) (q : Bool × Bits) =>
    ((p.1+1) % P.length, bif q.1 then q.2 ++ P.getD p.1 [] else q.2)
  have hs : Primrec₂ step := by
    exact Primrec₂.mk (pair (nat_mod.comp (succ.comp (fst.comp fst)) (const P.length))
      (Primrec.cond (fst.comp snd) (list_append.comp (snd.comp snd)
        ((list_getD []).comp (const P) (fst.comp fst))) (snd.comp snd)))
  exact (list_casesOn snd Primrec.id hs).of_eq fun ⟨i,u⟩ => by
    cases u with
    | nil => rfl
    | cons a u => cases a <;> rfl

lemma prim_stage (P : Program) : Primrec₂ (stage P) :=
  Primrec₂.mk (nat_iterate (h := fun _ => ctsStep P) snd (pair (const 0) fst)
    ((prim_step P).comp₂ .right))

end Train
namespace Train
open OMA.S_mo_483436 Oca CtsU Primrec

variable {P : Program} (m : Machine P)

lemma prim_belt (k : ℕ) : Primrec (belt m k) := by
  have h : Primrec fun d => m.U (phase P (k+d)) :=
    ((list_getD (m.U [])).comp (const (P.map m.U))
      (nat_mod.comp (nat_add.comp (const k) Primrec.id) (const P.length))).of_eq
        fun d => List.getD_map P [] m.U
  exact list_flatMap list_range (h.comp₂ .right)

lemma prim_sweep {α : Type} [Primcodable α] {n : α → ℕ} {a b : α → Word}
    (hn : Primrec n) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => sweep (n x) (a x) (b x) := by
  exact list_map (list_range.comp hn) (Primrec₂.mk ((list_getD (0:Letter)).comp
    (prim_acts.comp (list_take.comp (succ.comp snd) (ha.comp fst)) (hb.comp fst))
    (nat_sub.comp (nat_sub.comp (hn.comp fst) (const 1)) snd)))

lemma prim_stream {α : Type} [Primcodable α] (c t : ℕ) {l n : α → ℕ} {u : α → Bits}
    (hl : Primrec l) (hu : Primrec u) (hn : Primrec n) :
    Primrec fun x => stream c t (l x) (u x) (n x) := by
  have h1 : Primrec fun x => polar t (l x) :=
    list_append.comp (const (Z t)) (list_append.comp (const M) ((prim_rp _).comp hl))
  have h2 : Primrec fun x => data c (u x) :=
    list_flatMap hu ((dom_bool (cp c)).comp₂ .right)
  exact list_append.comp h1 (list_append.comp h2 ((prim_rp (hp c)).comp hn))

lemma prim_report : Primrec₂ (report m) := by
  have hn : Primrec fun p : Bits × ℕ => span m.S p.2 :=
    nat_mul.comp (const (6*m.S)) (succ.comp snd)
  have hl : Primrec (startL m) :=
    (dom_bool (fun a => leftTime m.c (issued (phase P 0) a).length)).comp
      (option_getD.comp list_head? (const false))
  exact Primrec₂.mk (prim_sweep hn
    (prim_stream m.c (2*m.S) (hl.comp fst) (snd.comp ((prim_stage P).comp fst (const 1))) hn)
    ((prim_belt m 1).comp (succ.comp snd)))

end Train
namespace Train
open OMA.S_mo_483436 Oca CtsU Primrec

lemma choose_index {q : ℕ × ℕ → Prop} (hq : PrimrecPred q) (he : ∀ y, ∃ n, q (y,n)) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ y, q (y,f y) := by
  obtain ⟨hq,hp⟩ := hq
  let p := fun y n => decide (q (y,n))
  have hc : Computable₂ p := hp.to_comp.to₂
  have h := Partrec.rfind hc.partrec₂
  have hh : ∀ y, ∃ n, n ∈ Nat.rfind (p y) := by
    intro y
    obtain ⟨n,hn⟩ := he y
    obtain ⟨j,hj,_⟩ := Nat.rfind_min' (p := p y) (m := n) (by simp [p,hn])
    exact ⟨j,hj⟩
  choose f hf using hh
  exact ⟨f,h.of_eq_tot hf,fun y => of_decide_eq_true (Nat.rfind_spec (hf y)).choose_spec⟩

lemma select_time (P : Program) {K w : ℕ → Bits} (hk : Primrec K) (hw : Primrec w)
    (he : ∀ y, ∃ s V, (stage P (K y) s).2 = false :: (w y ++ V) ∧ (w y).length ≤ s+3 ∧ 2 ≤ s) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ y, 1 ≤ f y ∧ (w y).length ≤ f y+4 ∧
      ∃ V, (stage P (K y) (1+f y)).2 = false :: (w y ++ V) := by
  let q := fun p : ℕ × ℕ => 1 ≤ p.2 ∧ (w p.1).length ≤ p.2+4 ∧
      (stage P (K p.1) (1+p.2)).2.take (false :: w p.1).length = false :: w p.1
  have hq : PrimrecPred q := by
    have h1 : Primrec fun p : ℕ × ℕ => false :: w p.1 :=
      list_cons.comp (const false) (hw.comp fst)
    have h2 : Primrec fun p : ℕ × ℕ => (stage P (K p.1) (1+p.2)).2 :=
      snd.comp ((prim_stage P).comp (hk.comp fst) (nat_add.comp (const 1) snd))
    exact (nat_le.comp (const 1) snd).and
      ((nat_le.comp (list_length.comp (hw.comp fst)) (nat_add.comp snd (const 4))).and
        (Primrec.eq.comp (list_take.comp (list_length.comp h1) h2) h1))
  have hh : ∀ y, ∃ n, q (y,n) := by
    intro y
    obtain ⟨s,V,h0,h1,h2⟩ := he y
    refine ⟨s-1,by change 1 ≤ s-1; omega,by change (w y).length ≤ s-1+4; omega,?_⟩
    change (stage P (K y) (1+(s-1))).2.take (false :: w y).length = _
    rw [show 1+(s-1) = s by omega,h0]
    exact List.take_left (l₁ := false::w y) (l₂ := V)
  obtain ⟨f,hf,hg⟩ := choose_index hq hh
  refine ⟨f,hf,fun y => ⟨(hg y).1,(hg y).2.1,?_⟩⟩
  have ht : (stage P (K y) (1+f y)).2.take (false :: w y).length = false :: w y := (hg y).2.2
  have h3 := List.take_append_drop (false :: w y).length (stage P (K y) (1+f y)).2
  rw [ht] at h3
  exact ⟨_,h3.symm⟩

end Train
open CtsU Train
open OMA.S_mo_483436
theorem OMA.solution : type_of% @OMA.S_mo_483436.main := by
  obtain ⟨P, enc, g, K, hp, henc, hg, hK, _, _, _, _, hne, hneK, hs, H⟩ := cts_universal_ctx
  obtain ⟨m⟩ := machine_exists P
  let w := fun y => outw (8 * g y + 6)
  have hw : Primrec w := primrec_outw.comp hg
  have hready : ∀ y, ∃ s V, (stage P (K y) s).2 = false :: (w y ++ V) ∧
      (w y).length ≤ s+3 ∧ 2 ≤ s := by
    intro y
    obtain ⟨s,V,he,hb⟩ := hs y
    exact ⟨s,V,he,by simp [w,outw,zs]; omega,by omega⟩
  obtain ⟨f,hf,hfront⟩ := select_time P hK hw hready
  refine ⟨Oca.R3, fun q => seed m (enc q), fun y => report m (K y) (f y),
    ((prim_seed m).comp henc).to_comp, (prim_report m).to_comp.comp hK.to_comp hf,
    fun y => report_ne _ _ _, ?_⟩
  intro e n y
  obtain ⟨hn,hl,V,he⟩ := hfront y
  constructor
  · intro hy
    obtain ⟨k,hk⟩ := (H e n y).1 hy
    exact (realize (m := m) (u := enc (e,n)) (k := k) hp (hne _) hk hn hl he).1
  · intro ho
    have hc := (realize (m := m) (u := K y) (k := 0) hp (hneK y) rfl hn hl he).2
    exact (H e n y).2 (hc.sound hp (hne (e,n)) ho)
