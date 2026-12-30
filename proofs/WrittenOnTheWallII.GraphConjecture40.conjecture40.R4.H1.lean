import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R4
import Mathlib

/-!
Finite step, checked by a verified clause checker that runs in the kernel.

A relation `x` on `{0, ..., n-1}` is `Good` if it is reflexive, has no directed Hamiltonian path, and its split
bipartite graph has no induced forest on `n + 2` vertices. A pattern (list of arcs, list of non-arcs) is
`Forb`idden if no good relation contains it. A certificate shows a new pattern to be forbidden: clauses come from
Hamiltonian paths, from elimination orders of forests and from relabelled copies of patterns done before; then follow
resolution steps, up to two contradictory unit clauses. Clauses are natural numbers: bit `2 i` stands for the arc
`(i / n, i % n)`, bit `2 i + 1` for its absence.
-/

namespace OMA.Wow40Fin

/-! ### Evaluation helpers -/

/-- Evaluate `m` before it is used. -/
noncomputable def fc {α : Type} (m : Nat) (f : Nat → α) : α :=
  Nat.rec (f 0) (fun k _ => f (Nat.succ k)) m

/-- Case split on `m = 0`. -/
noncomputable def cs {α : Type} (m : Nat) (z : α) (f : Nat → α) : α :=
  Nat.rec z (fun k _ => f (Nat.succ k)) m

theorem fc_eq {α : Type} (m : Nat) (f : Nat → α) : fc m f = f m := by cases m <;> rfl

theorem cs_zero {α : Type} (z : α) (f : Nat → α) : cs 0 z f = z := rfl

theorem cs_pos {α : Type} {m : Nat} (h : m ≠ 0) (z : α) (f : Nat → α) : cs m z f = f m := by
  cases m
  · exact absurd rfl h
  · rfl

noncomputable def guard (b : Bool) (t : Bool) : Bool := Bool.rec false t b

theorem guard_eq {b t : Bool} (h : guard b t = true) : b = true ∧ t = true := by
  cases b
  · exact absurd h (by simp [guard])
  · exact ⟨rfl, h⟩

/-! ### Good relations and forbidden patterns -/

/-- Each entry of `L` is a vertex (side, index) with an index `p`. The only later vertex of the list that may be
adjacent to it is the vertex of index `p` on the other side, if that vertex occurs later at all. -/
def Ok (x : Nat → Nat → Prop) : List ((Bool × Nat) × Nat) → Prop
  | [] => True
  | a :: r => (∀ w ∈ r, w.1.1 ≠ a.1.1 → w.1.2 ≠ a.2 →
      ¬ (if a.1.1 then x w.1.2 a.1.2 else x a.1.2 w.1.2)) ∧ Ok x r

/-- `s` maps `{0, ..., n-1}` onto itself. -/
def Onto (n : Nat) (s : Nat → Nat) : Prop := ∀ i < n, ∃ u < n, s u = i

structure Good (n : Nat) (x : Nat → Nat → Prop) : Prop where
  diag : ∀ u < n, x u u
  ham : ∀ s, Onto n s → ∃ u, u + 1 < n ∧ ¬ x (s u) (s (u + 1))
  forest : ∀ L : List ((Bool × Nat) × Nat), (L.map Prod.fst).Nodup → (∀ a ∈ L, a.1.2 < n) →
    n + 2 ≤ L.length → ¬ Ok x L

def Match (x : Nat → Nat → Prop) (A B : List Nat) : Prop :=
  (∀ e ∈ A, x (e / 16) (e % 16)) ∧ ∀ e ∈ B, ¬ x (e / 16) (e % 16)

def Forb (n : Nat) (A B : List Nat) : Prop := ∀ x, Good n x → ¬ Match x A B

theorem Onto.lt_inj {n : Nat} {s : Nat → Nat} (h : Onto n s) :
    (∀ u < n, s u < n) ∧ ∀ u < n, ∀ v < n, s u = s v → u = v := by
  classical
  have hsub : Finset.range n ⊆ (Finset.range n).image s := by
    intro i hi
    obtain ⟨u, hu, rfl⟩ := h i (Finset.mem_range.mp hi)
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hu)
  have heq : Finset.range n = (Finset.range n).image s :=
    Finset.eq_of_subset_of_card_le hsub Finset.card_image_le
  constructor
  · intro u hu
    have : s u ∈ (Finset.range n).image s := Finset.mem_image_of_mem _ (Finset.mem_range.mpr hu)
    rw [← heq] at this
    exact Finset.mem_range.mp this
  · intro u hu v hv huv
    have hinj : Set.InjOn s (Finset.range n) := Finset.card_image_iff.mp (by rw [← heq])
    exact hinj (by simpa using hu) (by simpa using hv) huv

theorem Good.relabel {n : Nat} {x : Nat → Nat → Prop} (h : Good n x) {s : Nat → Nat}
    (hs : Onto n s) : Good n (fun u v => x (s u) (s v)) := by
  obtain ⟨hlt, hinj⟩ := hs.lt_inj
  refine ⟨fun u hu => h.diag _ (hlt u hu), ?_, ?_⟩
  · intro t ht
    refine h.ham (fun u => s (t u)) ?_
    intro i hi
    obtain ⟨u, hu, rfl⟩ := hs i hi
    obtain ⟨w, hw, rfl⟩ := ht u hu
    exact ⟨w, hw, rfl⟩
  · intro L hnd hL hlen hok
    refine h.forest (L.map fun a => ((a.1.1, s a.1.2), s a.2)) ?_ ?_ (by simpa using hlen) ?_
    · have : (L.map fun a => ((a.1.1, s a.1.2), s a.2)).map Prod.fst =
          (L.map Prod.fst).map (fun a => (a.1, s a.2)) := by simp [Function.comp_def]
      rw [this]
      refine List.Nodup.map_on ?_ hnd
      intro a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
      have h1 := (Prod.mk.inj hab).1
      have h2 := hinj _ (hL _ ha') _ (hL _ hb') (Prod.mk.inj hab).2
      exact Prod.ext h1 h2
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact hlt _ (hL b hb)
    · clear hnd hL hlen
      induction L with
      | nil => trivial
      | cons a r ih =>
        refine ⟨?_, ih hok.2⟩
        intro w hw h1 h2
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
        exact hok.1 b hb h1 (fun h => h2 (congrArg s h))

theorem Good.swap {n : Nat} {x : Nat → Nat → Prop} (h : Good n x) : Good n (fun u v => x v u) := by
  refine ⟨h.diag, ?_, ?_⟩
  · intro t ht
    obtain ⟨u, hu, hx⟩ := h.ham (fun u => t (n - 1 - u)) (by
      intro i hi
      obtain ⟨u, hu, rfl⟩ := ht i hi
      exact ⟨n - 1 - u, by omega, by dsimp only; congr 1; omega⟩)
    refine ⟨n - 1 - (u + 1), by omega, ?_⟩
    have e : n - 1 - (u + 1) + 1 = n - 1 - u := by omega
    rw [e]
    exact hx
  · intro L hnd hL hlen hok
    refine h.forest (L.map fun a => ((!a.1.1, a.1.2), a.2)) ?_ ?_ (by simpa using hlen) ?_
    · have : (L.map fun a => ((!a.1.1, a.1.2), a.2)).map Prod.fst =
          (L.map Prod.fst).map (fun a => (!a.1, a.2)) := by simp [Function.comp_def]
      rw [this]
      refine List.Nodup.map ?_ hnd
      intro a b hab
      have h1 := (Prod.mk.inj hab).1
      have h2 := (Prod.mk.inj hab).2
      exact Prod.ext (by simpa using h1) h2
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact hL b hb
    · clear hnd hL hlen
      induction L with
      | nil => trivial
      | cons a r ih =>
        refine ⟨?_, ih hok.2⟩
        intro w hw h1 h2
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
        have := hok.1 b hb (by simpa using h1) h2
        cases ha : a.1.1 <;> simp [ha] at this ⊢ <;> exact this

/-! ### Clauses -/

/-- Truth of literal `i`. -/
def Lit (y : Nat → Prop) (i : Nat) : Prop := if i % 2 = 0 then y (i / 2) else ¬ y (i / 2)

def Sat (y : Nat → Prop) (c : Nat) : Prop := ∃ i, c.testBit i = true ∧ Lit y i

def OkC (y : Nat → Prop) (c : Nat) : Prop := c = 0 ∨ Sat y c

theorem Sat.ne {y : Nat → Prop} {c : Nat} (h : Sat y c) : c ≠ 0 := by
  rintro rfl
  obtain ⟨i, hi, _⟩ := h
  simp at hi

theorem lit_clash {y : Nat → Prop} {i : Nat} (hi : i % 2 = 0) (h1 : Lit y i) (h2 : Lit y (i + 1)) :
    False := by
  have e : (i + 1) / 2 = i / 2 := by omega
  have e' : (i + 1) % 2 ≠ 0 := by omega
  rw [Lit, if_pos hi] at h1
  rw [Lit, if_neg e', e] at h2
  exact h2 h1

/-- Resolution on the single bit `a` (positive in `D`, negative in `C`). -/
theorem resolve {y : Nat → Prop} {E C D a : Nat} (hE : ∀ j, E.testBit j = true → j % 2 = 0)
    (ha : a = Nat.land (Nat.shiftRight C 1) (Nat.land D E)) (_h0 : a ≠ 0)
    (h1 : Nat.beq (Nat.pow 2 (Nat.log2 a)) a = true) (hC : OkC y C) (hD : OkC y D) :
    Sat y (Nat.lor (Nat.xor C (Nat.shiftLeft a 1)) (Nat.xor D a)) := by
  have hp : a = 2 ^ Nat.log2 a := (Nat.eq_of_beq_eq_true h1).symm
  set k := Nat.log2 a with hk
  have hbit : ∀ j, a.testBit j = true ↔ j = k := by
    intro j
    rw [hp, Nat.testBit_two_pow]
    simp [eq_comm]
  have hak : (C >>> 1 &&& (D &&& E)).testBit k = true := by
    have : a.testBit k = true := (hbit k).mpr rfl
    rw [ha] at this
    exact this
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at hak
  have hke := hE k hak.2.2
  have hC' : Sat y C := hC.resolve_left (by rintro rfl; simp at hak)
  have hD' : Sat y D := hD.resolve_left (by rintro rfl; simp at hak)
  obtain ⟨i, hi, hli⟩ := hC'
  obtain ⟨j, hj, hlj⟩ := hD'
  change Sat y ((C ^^^ (a <<< 1)) ||| (D ^^^ a))
  by_cases hik : i = k + 1
  · by_cases hjk : j = k
    · subst hik; subst hjk
      exact (lit_clash hke hlj hli).elim
    · refine ⟨j, ?_, hlj⟩
      have : a.testBit j = false := by
        rw [Bool.eq_false_iff]; exact fun h => hjk ((hbit j).mp h)
      simp [Nat.testBit_or, Nat.testBit_xor, hj, this]
  · refine ⟨i, ?_, hli⟩
    have : (a <<< 1).testBit i = false := by
      rw [Bool.eq_false_iff]
      intro h
      rw [Nat.testBit_shiftLeft] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have := (hbit _).mp h.2
      omega
    simp [Nat.testBit_or, Nat.testBit_xor, hi, this]

theorem okc_or {y : Nat → Prop} {C D : Nat} (hC : OkC y C) (hD : OkC y D) :
    OkC y (Nat.lor C D) := by
  change OkC y (C ||| D)
  rcases hC with rfl | ⟨i, hi, hl⟩
  · simpa using hD
  · exact Or.inr ⟨i, by simp [Nat.testBit_or, hi], hl⟩

noncomputable def single (a : Nat) (t : Bool) : Bool :=
  guard (Nat.beq (Nat.pow 2 (Nat.log2 a)) a) t

/-- One hint. Take the first nonzero one of the two masks of clashing variables (positive in `D` and negative in
`C`, then the reverse). If it is a single bit, resolve `C` with `D` on it, otherwise reject. If both masks are zero,
take the union. -/
noncomputable def res (E C D : Nat) (k : Nat → Bool) : Bool :=
  cs (Nat.land (Nat.shiftRight C 1) (Nat.land D E))
    (cs (Nat.land (Nat.shiftRight D 1) (Nat.land C E))
      (fc (Nat.lor C D) k)
      (fun b => single b (fc (Nat.lor (Nat.xor D (Nat.shiftLeft b 1)) (Nat.xor C b)) k)))
    (fun a => single a (fc (Nat.lor (Nat.xor C (Nat.shiftLeft a 1)) (Nat.xor D a)) k))

theorem res_sound {y : Nat → Prop} {E C D : Nat} {k : Nat → Bool}
    (hE : ∀ j, E.testBit j = true → j % 2 = 0) (hC : OkC y C) (hD : OkC y D)
    (h : res E C D k = true) : ∃ C', OkC y C' ∧ k C' = true := by
  unfold res at h
  by_cases h1 : Nat.land (Nat.shiftRight C 1) (Nat.land D E) = 0
  · rw [h1, cs_zero] at h
    by_cases h2 : Nat.land (Nat.shiftRight D 1) (Nat.land C E) = 0
    · rw [h2, cs_zero, fc_eq] at h
      exact ⟨_, okc_or hC hD, h⟩
    · rw [cs_pos h2] at h
      obtain ⟨hs, h⟩ := guard_eq h
      rw [fc_eq] at h
      exact ⟨_, Or.inr (resolve hE rfl h2 hs hD hC), h⟩
  · rw [cs_pos h1] at h
    obtain ⟨hs, h⟩ := guard_eq h
    rw [fc_eq] at h
    exact ⟨_, Or.inr (resolve hE rfl h1 hs hC hD), h⟩

/-! ### The clause list, packed in one number -/

noncomputable def get (W M db h : Nat) : Nat := Nat.land (Nat.shiftRight db (Nat.mul W h)) M

def OkDb (y : Nat → Prop) (W M db : Nat) : Prop := ∀ h, OkC y (get W M db h)

noncomputable def push (W db c : Nat) (k : Nat → Bool) : Bool :=
  guard (Nat.beq (Nat.shiftRight c W) 0) (fc (Nat.shiftLeft (Nat.lor db c) W) k)

theorem push_sound {y : Nat → Prop} {W db c : Nat} {k : Nat → Bool}
    (hdb : OkDb y W (2 ^ W - 1) db) (hlow : db % 2 ^ W = 0) (hc : OkC y c)
    (h : push W db c k = true) :
    ∃ db', OkDb y W (2 ^ W - 1) db' ∧ db' % 2 ^ W = 0 ∧ k db' = true := by
  obtain ⟨h1, h⟩ := guard_eq h
  rw [fc_eq] at h
  have hcW : c < 2 ^ W := by
    have h2 : c >>> W = 0 := Nat.eq_of_beq_eq_true h1
    rw [Nat.shiftRight_eq_div_pow] at h2
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos W)).mp h2
  refine ⟨_, ?_, ?_, h⟩
  · intro i
    change OkC y ((((db ||| c) <<< W) >>> (W * i)) &&& (2 ^ W - 1))
    rcases i with _ | _ | i
    · left
      apply Nat.eq_of_testBit_eq
      intro j
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
      by_cases hj : j < W
      · simp [hj]
      · simp [hj]
    · have : (((db ||| c) <<< W) >>> (W * (0 + 1))) &&& (2 ^ W - 1) = c := by
        apply Nat.eq_of_testBit_eq
        intro j
        simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
          Nat.testBit_two_pow_sub_one, Nat.testBit_or]
        by_cases hj : j < W
        · have h3 : db.testBit j = false := by
            have h4 : (db % 2 ^ W).testBit j = db.testBit j := by
              rw [Nat.testBit_mod_two_pow]; simp [hj]
            rw [← h4, hlow]; simp
          simp [hj, h3]
        · have h3 : c.testBit j = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hcW (Nat.pow_le_pow_right (by norm_num) (by omega)))
          simp [hj, h3]
      rw [this]
      exact hc
    · have : (((db ||| c) <<< W) >>> (W * (i + 1 + 1))) &&& (2 ^ W - 1) =
          (db >>> (W * (i + 1))) &&& (2 ^ W - 1) := by
        apply Nat.eq_of_testBit_eq
        intro j
        simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
          Nat.testBit_two_pow_sub_one, Nat.testBit_or]
        have e : W * (i + 1 + 1) + j - W = W * (i + 1) + j := by
          rw [Nat.mul_succ]; omega
        have e2 : W ≤ W * (i + 1 + 1) + j := by
          rw [Nat.mul_succ]; omega
        have h3 : c.testBit (W * (i + 1) + j) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hcW (Nat.pow_le_pow_right (by norm_num) (by
            rw [Nat.mul_succ]; omega)))
        simp [e, e2, h3]
      rw [this]
      exact hdb (i + 1)
  · change ((db ||| c) <<< W) % 2 ^ W = 0
    rw [Nat.shiftLeft_eq]
    exact Nat.mul_mod_left _ _

/-- Hints are base 2048 digits of `H`, lowest first. -/
noncomputable def run (W E M db : Nat) (k : Nat → Bool) (fuel : Nat) : Nat → Nat → Bool :=
  Nat.rec (fun _ _ => false)
    (fun _ ih H C => cs H (k C) (fun H =>
      fc (get W M db (Nat.land H 2047)) (fun D => res E C D (ih (Nat.shiftRight H 11))))) fuel

theorem run_sound {y : Nat → Prop} {W E M db : Nat} {k : Nat → Bool}
    (hE : ∀ j, E.testBit j = true → j % 2 = 0) (hdb : OkDb y W M db) (fuel : Nat) :
    ∀ H C, OkC y C → run W E M db k fuel H C = true → ∃ C', OkC y C' ∧ k C' = true := by
  induction fuel with
  | zero => intro H C _ h; exact absurd h (by simp [run])
  | succ f ih =>
    intro H C hC h
    change cs H (k C) (fun H => fc (get W M db (Nat.land H 2047))
      (fun D => res E C D (run W E M db k f (Nat.shiftRight H 11)))) = true at h
    by_cases hH : H = 0
    · rw [hH, cs_zero] at h
      exact ⟨C, hC, h⟩
    · rw [cs_pos hH, fc_eq] at h
      obtain ⟨C', hC', h'⟩ := res_sound hE hC (hdb _) h
      exact ih _ C' hC' h'

noncomputable def lemmasF (fuel W E M : Nat) (k : Nat → Bool) (l : List Nat) : Nat → Bool :=
  List.rec k (fun H _ ih db =>
    run W E M db (fun C => push W db C ih) fuel H 0) l

noncomputable def lemmas (W E M : Nat) (k : Nat → Bool) (l : List Nat) : Nat → Bool :=
  lemmasF 100000 W E M k l

theorem lemmasF_sound (fuel : Nat) {y : Nat → Prop} {W E : Nat} {k : Nat → Bool}
    (hE : ∀ j, E.testBit j = true → j % 2 = 0) (l : List Nat) :
    ∀ db, OkDb y W (2 ^ W - 1) db → db % 2 ^ W = 0 → lemmasF fuel W E (2 ^ W - 1) k l db = true →
      ∃ db', OkDb y W (2 ^ W - 1) db' ∧ k db' = true := by
  induction l with
  | nil => intro db h1 _ h; exact ⟨db, h1, h⟩
  | cons H l ih =>
    intro db h1 h2 h
    obtain ⟨C, hC, h'⟩ := run_sound (k := fun C => push W db C (lemmasF fuel W E (2 ^ W - 1) k l)) hE h1
      fuel H 0 (Or.inl rfl) h
    obtain ⟨db', h3, h4, h5⟩ := push_sound h1 h2 hC h'
    exact ih db' h3 h4 h5

theorem lemmas_sound {y : Nat → Prop} {W E : Nat} {k : Nat → Bool}
    (hE : ∀ j, E.testBit j = true → j % 2 = 0) (l : List Nat) :
    ∀ db, OkDb y W (2 ^ W - 1) db → db % 2 ^ W = 0 → lemmas W E (2 ^ W - 1) k l db = true →
      ∃ db', OkDb y W (2 ^ W - 1) db' ∧ k db' = true :=
  lemmasF_sound 100000 hE l

/-- The last clause and clause `h` are contradictory unit clauses. -/
noncomputable def final (W E M h db : Nat) : Bool :=
  fc (get W M db 1) fun c => fc (get W M db h) fun d =>
    guard (Nat.beq c 0) false || (
    (guard (Nat.beq (Nat.land c E) c) (guard (Nat.beq (Nat.pow 2 (Nat.log2 c)) c)
      (Nat.beq d (Nat.shiftLeft c 1)))) ||
    (guard (Nat.beq (Nat.land d E) d) (guard (Nat.beq (Nat.pow 2 (Nat.log2 d)) d)
      (Nat.beq c (Nat.shiftLeft d 1)))))

theorem unit_clash {y : Nat → Prop} {E c : Nat} (hE : ∀ j, E.testBit j = true → j % 2 = 0)
    (h1 : Nat.beq (Nat.land c E) c = true) (h2 : Nat.beq (Nat.pow 2 (Nat.log2 c)) c = true)
    (hc : OkC y c) (hd : OkC y (Nat.shiftLeft c 1)) : False := by
  have hp : c = 2 ^ Nat.log2 c := (Nat.eq_of_beq_eq_true h2).symm
  set k := Nat.log2 c
  have hbit : ∀ j, c.testBit j = true ↔ j = k := by
    intro j
    rw [hp, Nat.testBit_two_pow]
    simp [eq_comm]
  have h0 : c ≠ 0 := by rw [hp]; exact (Nat.two_pow_pos k).ne'
  have hke : k % 2 = 0 := by
    apply hE
    have h3 : c &&& E = c := Nat.eq_of_beq_eq_true h1
    have h4 : (c &&& E).testBit k = true := by rw [h3]; exact (hbit k).mpr rfl
    simp only [Nat.testBit_and, Bool.and_eq_true] at h4
    exact h4.2
  obtain ⟨i, hi, hli⟩ := hc.resolve_left h0
  obtain rfl := (hbit i).mp hi
  have hd0 : c <<< 1 ≠ 0 := by rw [Nat.shiftLeft_eq]; simp [h0]
  obtain ⟨j, hj, hlj⟩ := hd.resolve_left hd0
  have hj' : (c <<< 1).testBit j = true := hj
  rw [Nat.testBit_shiftLeft] at hj'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj'
  have := (hbit _).mp hj'.2
  obtain rfl : j = k + 1 := by omega
  exact lit_clash hke hli hlj

theorem final_sound {y : Nat → Prop} {W E M h db : Nat}
    (hE : ∀ j, E.testBit j = true → j % 2 = 0) (hdb : OkDb y W M db)
    (hf : final W E M h db = true) : False := by
  unfold final at hf
  rw [fc_eq, fc_eq] at hf
  have h1 := hdb 1
  have h2 := hdb h
  rw [Bool.or_eq_true, Bool.or_eq_true] at hf
  rcases hf with hf | hf | hf
  · exact absurd (guard_eq hf).2 (by simp)
  · obtain ⟨a, hf⟩ := guard_eq hf
    obtain ⟨b, hf⟩ := guard_eq hf
    rw [Nat.eq_of_beq_eq_true hf] at h2
    exact unit_clash hE a b h1 h2
  · obtain ⟨a, hf⟩ := guard_eq hf
    obtain ⟨b, hf⟩ := guard_eq hf
    rw [Nat.eq_of_beq_eq_true hf] at h1
    exact unit_clash hE a b h2 h1

/-! ### Input clauses -/

/-- Remove the literals in `K`, which are known to be false. -/
noncomputable def strip (K c : Nat) : Nat := Nat.xor c (Nat.land c K)

def FalseLits (y : Nat → Prop) (K : Nat) : Prop := ∀ i, K.testBit i = true → ¬ Lit y i

theorem strip_ok {y : Nat → Prop} {K c : Nat} (hK : FalseLits y K) (hc : Sat y c) :
    OkC y (strip K c) := by
  obtain ⟨i, hi, hl⟩ := hc
  refine Or.inr ⟨i, ?_, hl⟩
  change (c ^^^ (c &&& K)).testBit i = true
  have : K.testBit i = false := by
    rw [Bool.eq_false_iff]; exact fun h => hK i h hl
  simp [Nat.testBit_xor, Nat.testBit_and, hi, this]

/-- Bit number `i`. -/
noncomputable def bit (i : Nat) : Nat := Nat.shiftLeft 1 i

theorem testBit_bit (i j : Nat) : (bit i).testBit j = true ↔ j = i := by
  change (1 <<< i).testBit j = true ↔ j = i
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  simp [eq_comm]

theorem testBit_lor (a b j : Nat) : (Nat.lor a b).testBit j = (a.testBit j || b.testBit j) :=
  Nat.testBit_or a b j

noncomputable def pos (n u v : Nat) : Nat := Nat.mul 2 (Nat.add (Nat.mul u n) v)

/-- Valuation of the variables. -/
def val (n : Nat) (x : Nat → Nat → Prop) (i : Nat) : Prop := x (i / n) (i % n)

theorem lit_pos {n u v : Nat} {x : Nat → Nat → Prop} (hv : v < n) :
    Lit (val n x) (pos n u v) ↔ x u v := by
  have hn : 0 < n := by omega
  have e : pos n u v = 2 * (u * n + v) := rfl
  have e1 : 2 * (u * n + v) % 2 = 0 := by omega
  have e2 : 2 * (u * n + v) / 2 = u * n + v := by omega
  have e3 : (u * n + v) / n = u := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hv, Nat.zero_add]
  have e4 : (u * n + v) % n = v := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
  rw [Lit, e, if_pos e1, e2, val, e3, e4]

theorem lit_neg {n u v : Nat} {x : Nat → Nat → Prop} (hv : v < n) :
    Lit (val n x) (Nat.succ (pos n u v)) ↔ ¬ x u v := by
  rw [← lit_pos (n := n) (u := u) (x := x) hv]
  have e : pos n u v = 2 * (u * n + v) := rfl
  rw [Lit, Lit, e, if_neg (by omega), if_pos (by omega)]
  have : Nat.succ (2 * (u * n + v)) / 2 = 2 * (u * n + v) / 2 := by omega
  rw [this]

/-- The map written in base 16 in `c`. -/
noncomputable def sig (c u : Nat) : Nat := Nat.land (Nat.shiftRight c (Nat.mul 4 u)) 15

noncomputable def ontoMask (c n : Nat) : Nat :=
  Nat.rec 0 (fun u ih => Nat.lor (bit (sig c u)) ih) n

theorem ontoMask_bit {c : Nat} (n i : Nat) (h : (ontoMask c n).testBit i = true) :
    ∃ u < n, sig c u = i := by
  induction n with
  | zero => simp [ontoMask] at h
  | succ m ih =>
    change (Nat.lor (bit (sig c m)) (ontoMask c m)).testBit i = true at h
    rw [testBit_lor, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨m, by omega, ((testBit_bit _ _).mp h).symm⟩
    · obtain ⟨u, hu, e⟩ := ih h
      exact ⟨u, by omega, e⟩

noncomputable def isOnto (n c : Nat) : Bool := Nat.beq (ontoMask c n) (Nat.sub (Nat.pow 2 n) 1)

theorem isOnto_sound {n c : Nat} (h : isOnto n c = true) : Onto n (sig c) := by
  intro i hi
  apply ontoMask_bit
  have : ontoMask c n = 2 ^ n - 1 := Nat.eq_of_beq_eq_true h
  rw [this, Nat.testBit_two_pow_sub_one]
  simpa using hi

/-- Clause of a Hamiltonian path: `m` arcs of the path with map `c`. -/
noncomputable def hamC (n c m : Nat) : Nat :=
  Nat.rec 0 (fun u ih => Nat.lor (bit (Nat.succ (pos n (sig c u) (sig c (Nat.succ u))))) ih) m

theorem hamC_bit {n c : Nat} (m u : Nat) (hu : u < m) :
    (hamC n c m).testBit (Nat.succ (pos n (sig c u) (sig c (u + 1)))) = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    change (Nat.lor (bit _) (hamC n c m)).testBit _ = true
    rw [testBit_lor, Bool.or_eq_true]
    by_cases h : u = m
    · subst h; exact Or.inl ((testBit_bit _ _).mpr rfl)
    · exact Or.inr (ih (by omega))

theorem hamC_sat {n c : Nat} {x : Nat → Nat → Prop} (hx : Good n x) (h : isOnto n c = true) :
    Sat (val n x) (hamC n c (Nat.sub n 1)) := by
  have ho := isOnto_sound h
  obtain ⟨u, hu, hn⟩ := hx.ham _ ho
  exact ⟨_, hamC_bit (n - 1) u (by omega), (lit_neg (ho.lt_inj.1 _ hu)).mpr hn⟩

/-- Clause of a relabelled pattern; `r` reverses the arcs. -/
noncomputable def patC (n c : Nat) (r : Bool) (add : Nat) (l : List Nat) : Nat :=
  List.rec 0 (fun e _ ih => Nat.lor (bit (Nat.add (Bool.rec
    (pos n (sig c (Nat.shiftRight e 4)) (sig c (Nat.land e 15)))
    (pos n (sig c (Nat.land e 15)) (sig c (Nat.shiftRight e 4))) r) add)) ih) l

def small (n : Nat) (l : List Nat) : Prop := ∀ e ∈ l, e / 16 < n ∧ e % 16 < n

theorem land15 (e : Nat) : Nat.land e 15 = e % 16 := Nat.and_two_pow_sub_one_eq_mod e 4

theorem shift4 (e : Nat) : Nat.shiftRight e 4 = e / 16 := Nat.shiftRight_eq_div_pow e 4

theorem patC_bit {n c add : Nat} {r : Bool} {l : List Nat} {e : Nat} (he : e ∈ l) :
    (patC n c r add l).testBit (Nat.add (Bool.rec
      (pos n (sig c (e / 16)) (sig c (e % 16)))
      (pos n (sig c (e % 16)) (sig c (e / 16))) r) add) = true := by
  induction l with
  | nil => simp at he
  | cons a l ih =>
    change (Nat.lor (bit _) (patC n c r add l)).testBit _ = true
    rw [testBit_lor, Bool.or_eq_true]
    rcases List.mem_cons.mp he with rfl | h
    · left
      rw [testBit_bit, land15, shift4]
    · exact Or.inr (ih h)

theorem patC_sat {n c : Nat} {r : Bool} {A B : List Nat} {x : Nat → Nat → Prop} (hx : Good n x)
    (h : isOnto n c = true) (hA : small n A) (hB : small n B) (hf : Forb n A B) :
    Sat (val n x) (Nat.lor (patC n c r 1 A) (patC n c r 0 B)) := by
  have ho := isOnto_sound h
  have hlt := ho.lt_inj.1
  have key : ∀ x' : Nat → Nat → Prop, Good n x' →
      (∃ e ∈ A, ¬ x' (e / 16) (e % 16)) ∨ ∃ e ∈ B, x' (e / 16) (e % 16) := by
    intro x' hx'
    by_contra hcon
    push Not at hcon
    exact hf x' hx' ⟨hcon.1, hcon.2⟩
  have fin : ∀ e, e / 16 < n ∧ e % 16 < n → sig c (e / 16) < n ∧ sig c (e % 16) < n :=
    fun e h => ⟨hlt _ h.1, hlt _ h.2⟩
  cases r
  · rcases key _ (hx.relabel ho) with ⟨e, he, hn⟩ | ⟨e, he, hn⟩
    · refine ⟨_, ?_, (lit_neg (fin e (hA e he)).2).mpr hn⟩
      rw [testBit_lor, Bool.or_eq_true]
      exact Or.inl (patC_bit (r := false) he)
    · refine ⟨_, ?_, (lit_pos (fin e (hB e he)).2).mpr hn⟩
      rw [testBit_lor, Bool.or_eq_true]
      exact Or.inr (patC_bit (r := false) (add := 0) he)
  · rcases key _ (hx.swap.relabel ho) with ⟨e, he, hn⟩ | ⟨e, he, hn⟩
    · refine ⟨_, ?_, (lit_neg (fin e (hA e he)).1).mpr hn⟩
      rw [testBit_lor, Bool.or_eq_true]
      exact Or.inl (patC_bit (r := true) he)
    · refine ⟨_, ?_, (lit_pos (fin e (hB e he)).1).mpr hn⟩
      rw [testBit_lor, Bool.or_eq_true]
      exact Or.inr (patC_bit (r := true) (add := 0) he)

/-! ### Forest clauses -/

/-- Remove bit `i` from `m`. -/
noncomputable def drop (m i : Nat) : Nat := Nat.xor m (Nat.land m (bit i))

theorem testBit_drop {m i j : Nat} (h : m.testBit j = true) (hj : j ≠ i) :
    (drop m i).testBit j = true := by
  change (m ^^^ (m &&& bit i)).testBit j = true
  have : (bit i).testBit j = false := by
    rw [Bool.eq_false_iff]; exact fun h' => hj ((testBit_bit _ _).mp h')
  simp [Nat.testBit_xor, Nat.testBit_and, h, this]

/-- One vertex (side, index `v`) is put before the list. Its only allowed neighbour in the list is the vertex of
index `p` on the other side, if present. `R` has bit `2 n u` for the
rows `u` so far, `Q` has bit `2 v` for the columns `v` so far, `c` is the clause so far. -/
noncomputable def stepF (n v p : Nat) (side : Bool) (R Q c : Nat)
    (k : Nat → Nat → Nat → Bool) : Bool :=
  guard (Nat.blt v n) (Bool.rec
    (guard (Nat.beq (Nat.land R (bit (Nat.mul v (Nat.mul 2 n)))) 0)
      (fc (Nat.lor R (bit (Nat.mul v (Nat.mul 2 n)))) fun R' =>
       fc (Nat.lor c (Nat.shiftLeft (drop Q (Nat.mul 2 p)) (Nat.mul v (Nat.mul 2 n)))) fun c' =>
       k R' Q c'))
    (guard (Nat.beq (Nat.land Q (bit (Nat.mul 2 v))) 0)
      (fc (Nat.lor Q (bit (Nat.mul 2 v))) fun Q' =>
       fc (Nat.lor c (Nat.shiftLeft (drop R (Nat.mul p (Nat.mul 2 n))) (Nat.mul 2 v))) fun c' =>
       k R Q' c')) side)

/-- State of the forest reader. -/
structure FInv (n : Nat) (x : Nat → Nat → Prop) (len R Q c : Nat)
    (L : List ((Bool × Nat) × Nat)) : Prop where
  nd : (L.map Prod.fst).Nodup
  lt : ∀ a ∈ L, a.1.2 < n
  len : L.length = len
  rows : ∀ a ∈ L, a.1.1 = false → R.testBit (a.1.2 * (2 * n)) = true
  cols : ∀ a ∈ L, a.1.1 = true → Q.testBit (2 * a.1.2) = true
  sat : ¬ Ok x L → Sat (val n x) c

theorem Sat.mono {y : Nat → Prop} {c d : Nat} (h : Sat y c) : Sat y (Nat.lor c d) := by
  obtain ⟨i, hi, hl⟩ := h
  exact ⟨i, by rw [testBit_lor, hi]; rfl, hl⟩

theorem not_mem_of_land {m i : Nat} (h : Nat.beq (Nat.land m (bit i)) 0 = true)
    (h' : m.testBit i = true) : False := by
  have h1 : m &&& bit i = 0 := Nat.eq_of_beq_eq_true h
  have h2 : (m &&& bit i).testBit i = true := by
    rw [Nat.testBit_and, h', (testBit_bit i i).mpr rfl]; rfl
  rw [h1] at h2
  simp at h2

theorem stepF_sound {n v p len R Q c : Nat} {side : Bool} {x : Nat → Nat → Prop}
    {k : Nat → Nat → Nat → Bool} {L : List ((Bool × Nat) × Nat)} (hL : FInv n x len R Q c L)
    (h : stepF n v p side R Q c k = true) :
    ∃ R' Q' c' L', FInv n x (len + 1) R' Q' c' L' ∧ k R' Q' c' = true := by
  obtain ⟨hv, h⟩ := guard_eq h
  have hv : v < n := by simpa [Nat.blt] using hv
  have hn : 0 < n := by omega
  cases side
  · obtain ⟨hR, h⟩ := guard_eq h
    rw [fc_eq, fc_eq] at h
    refine ⟨_, _, _, ((false, v), p) :: L, ⟨?_, ?_, by simp [hL.len], ?_, ?_, ?_⟩, h⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, hL.nd⟩
      obtain ⟨a, ha, hav⟩ := List.mem_map.mp hm
      have := hL.rows a ha (by rw [hav])
      rw [hav] at this
      exact not_mem_of_land hR this
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hv
      · exact hL.lt a ha
    · intro a ha hs
      rw [testBit_lor, Bool.or_eq_true]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inr ((testBit_bit _ _).mpr rfl)
      · exact Or.inl (hL.rows a ha hs)
    · intro a ha hs
      rcases List.mem_cons.mp ha with rfl | ha
      · exact absurd hs (by simp)
      · exact hL.cols a ha hs
    · intro hno
      by_cases hok : Ok x L
      · have : ∃ w ∈ L, w.1.1 ≠ false ∧ w.1.2 ≠ p ∧ x v w.1.2 := by
          by_contra hcon
          push Not at hcon
          exact hno ⟨fun w hw h1 h2 h3 => hcon w hw h1 h2 (by simpa using h3), hok⟩
        obtain ⟨w, hw, h1, h2, h3⟩ := this
        have hb := testBit_drop (i := 2 * p) (hL.cols w hw (by simpa using h1)) (by omega)
        refine ⟨pos n v w.1.2, ?_, (lit_pos (hL.lt w hw)).mpr h3⟩
        rw [testBit_lor, Bool.or_eq_true]
        right
        change ((drop Q (2 * p)) <<< (v * (2 * n))).testBit _ = true
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
        have e : pos n v w.1.2 = v * (2 * n) + 2 * w.1.2 := by
          change 2 * (v * n + w.1.2) = _; ring
        rw [e, Nat.add_sub_cancel_left]
        exact ⟨by simp, hb⟩
      · exact (hL.sat hok).mono
  · obtain ⟨hQ, h⟩ := guard_eq h
    rw [fc_eq, fc_eq] at h
    refine ⟨_, _, _, ((true, v), p) :: L, ⟨?_, ?_, by simp [hL.len], ?_, ?_, ?_⟩, h⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, hL.nd⟩
      obtain ⟨a, ha, hav⟩ := List.mem_map.mp hm
      have := hL.cols a ha (by rw [hav])
      rw [hav] at this
      exact not_mem_of_land hQ this
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hv
      · exact hL.lt a ha
    · intro a ha hs
      rcases List.mem_cons.mp ha with rfl | ha
      · exact absurd hs (by simp)
      · exact hL.rows a ha hs
    · intro a ha hs
      rw [testBit_lor, Bool.or_eq_true]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inr ((testBit_bit _ _).mpr rfl)
      · exact Or.inl (hL.cols a ha hs)
    · intro hno
      by_cases hok : Ok x L
      · have : ∃ w ∈ L, w.1.1 ≠ true ∧ w.1.2 ≠ p ∧ x w.1.2 v := by
          by_contra hcon
          push Not at hcon
          exact hno ⟨fun w hw h1 h2 h3 => hcon w hw h1 h2 (by simpa using h3), hok⟩
        obtain ⟨w, hw, h1, h2, h3⟩ := this
        have hb := testBit_drop (i := p * (2 * n)) (hL.rows w hw (by simpa using h1)) (by
          intro h
          exact h2 (Nat.eq_of_mul_eq_mul_right (by omega) h))
        refine ⟨pos n w.1.2 v, ?_, (lit_pos hv).mpr h3⟩
        rw [testBit_lor, Bool.or_eq_true]
        right
        change ((drop R (p * (2 * n))) <<< (2 * v)).testBit _ = true
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
        have e : pos n w.1.2 v = 2 * v + w.1.2 * (2 * n) := by
          change 2 * (w.1.2 * n + v) = _; ring
        rw [e, Nat.add_sub_cancel_left]
        exact ⟨by simp, hb⟩
      · exact (hL.sat hok).mono

/-- Read `m` vertices from the base 256 digits `100 side + 10 v + p` of `F`. -/
noncomputable def forC (n : Nat) (k : Nat → Bool) (m : Nat) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (fun _ _ _ c => k c)
    (fun _ ih F R Q c => fc (Nat.land F 255) fun d =>
      stepF n (Nat.mod (Nat.div d 10) 10) (Nat.mod d 10) (Nat.ble 100 d) R Q c
        (ih (Nat.shiftRight F 8))) m

theorem forC_sound {n : Nat} {x : Nat → Nat → Prop} {k : Nat → Bool} (m : Nat) :
    ∀ len F R Q c L, FInv n x len R Q c L → forC n k m F R Q c = true →
      ∃ R' Q' c' L', FInv n x (len + m) R' Q' c' L' ∧ k c' = true := by
  induction m with
  | zero => intro len F R Q c L hL h; exact ⟨R, Q, c, L, hL, h⟩
  | succ m ih =>
    intro len F R Q c L hL h
    change fc (Nat.land F 255) (fun d =>
      stepF n (Nat.mod (Nat.div d 10) 10) (Nat.mod d 10) (Nat.ble 100 d) R Q c
        (forC n k m (Nat.shiftRight F 8))) = true at h
    rw [fc_eq] at h
    obtain ⟨R', Q', c', L', hL', h'⟩ := stepF_sound hL h
    obtain ⟨R2, Q2, c2, L2, hL2, h2⟩ := ih _ _ _ _ _ _ hL' h'
    exact ⟨R2, Q2, c2, L2, by rwa [Nat.add_assoc, Nat.add_comm 1 m] at hL2, h2⟩

theorem forC_sat {n F : Nat} {x : Nat → Nat → Prop} {k : Nat → Bool} (hx : Good n x)
    (h : forC n k (Nat.add n 2) F 0 0 0 = true) : ∃ c, Sat (val n x) c ∧ k c = true := by
  obtain ⟨R, Q, c, L, hL, hk⟩ := forC_sound (x := x) (n + 2) 0 F 0 0 0 []
    ⟨by simp, by simp, rfl, by simp, by simp, fun h => absurd trivial h⟩ h
  exact ⟨c, hL.sat (hx.forest L hL.nd hL.lt (by rw [hL.len]; omega)), hk⟩

/-! ### The checker -/

/-- Generic list reader: every entry gives one clause, which is stripped and stored. -/
noncomputable def load (W K : Nat) (g : Nat → (Nat → Bool) → Bool) (k : Nat → Bool)
    (l : List Nat) : Nat → Bool :=
  List.rec k (fun a _ ih db => g a (fun c => push W db (strip K c) ih)) l

theorem load_sound {y : Nat → Prop} {W K : Nat} {g : Nat → (Nat → Bool) → Bool} {k : Nat → Bool}
    (hK : FalseLits y K) (hg : ∀ a k', g a k' = true → ∃ c, Sat y c ∧ k' c = true) (l : List Nat) :
    ∀ db, OkDb y W (2 ^ W - 1) db → db % 2 ^ W = 0 → load W K g k l db = true →
      ∃ db', OkDb y W (2 ^ W - 1) db' ∧ db' % 2 ^ W = 0 ∧ k db' = true := by
  induction l with
  | nil => intro db h1 h2 h; exact ⟨db, h1, h2, h⟩
  | cons a l ih =>
    intro db h1 h2 h
    obtain ⟨c, hc, h'⟩ := hg a _ h
    obtain ⟨db', h3, h4, h5⟩ := push_sound h1 h2 (strip_ok hK hc) h'
    exact ih db' h3 h4 h5

/-- A pattern used before: arcs, non-arcs, and the two lists of relabellings (plain, reversed). -/
structure Use where
  A : List Nat
  B : List Nat
  P : List Nat
  Q : List Nat

noncomputable def gHam (n c : Nat) (k : Nat → Bool) : Bool :=
  guard (isOnto n c) (k (hamC n c (Nat.sub n 1)))

noncomputable def gFor (n F : Nat) (k : Nat → Bool) : Bool := forC n k (Nat.add n 2) F 0 0 0

noncomputable def gPat (n : Nat) (A B : List Nat) (r : Bool) (c : Nat) (k : Nat → Bool) : Bool :=
  guard (isOnto n c) (k (Nat.lor (patC n c r 1 A) (patC n c r 0 B)))

noncomputable def loadU (n W K : Nat) (k : Nat → Bool) (l : List Use) : Nat → Bool :=
  List.rec k (fun a _ ih => load W K (gPat n a.A a.B false) (load W K (gPat n a.A a.B true) ih a.Q)
    a.P) l

theorem loadU_sound {n : Nat} {x : Nat → Nat → Prop} {W K : Nat} {k : Nat → Bool} (hx : Good n x)
    (hK : FalseLits (val n x) K) (l : List Use)
    (hl : ∀ a ∈ l, small n a.A ∧ small n a.B ∧ Forb n a.A a.B) :
    ∀ db, OkDb (val n x) W (2 ^ W - 1) db → db % 2 ^ W = 0 → loadU n W K k l db = true →
      ∃ db', OkDb (val n x) W (2 ^ W - 1) db' ∧ db' % 2 ^ W = 0 ∧ k db' = true := by
  induction l with
  | nil => intro db h1 h2 h; exact ⟨db, h1, h2, h⟩
  | cons a l ih =>
    intro db h1 h2 h
    obtain ⟨hA, hB, hF⟩ := hl a (by simp)
    have hg : ∀ r c k', gPat n a.A a.B r c k' = true → ∃ c, Sat (val n x) c ∧ k' c = true := by
      intro r c k' h
      obtain ⟨h1, h2⟩ := guard_eq h
      exact ⟨_, patC_sat hx h1 hA hB hF, h2⟩
    obtain ⟨d1, a1, a2, a3⟩ := load_sound hK (hg false) a.P db h1 h2 h
    obtain ⟨d2, b1, b2, b3⟩ := load_sound hK (hg true) a.Q d1 a1 a2 a3
    exact ih (fun a ha => hl a (by simp [ha])) d2 b1 b2 b3

/-- Literals that are false because of the pattern and the diagonal. The identity is `idm`. -/
noncomputable def known (n idm : Nat) (A B : List Nat) : Nat :=
  Nat.lor (Nat.lor (patC n idm false 1 A) (patC n idm false 0 B))
    (Nat.rec 0 (fun u ih => Nat.lor (bit (Nat.succ (pos n u u))) ih) n)

noncomputable def check (n W E M : Nat) (A B : List Nat) (hs fs : List Nat) (us : List Use)
    (ls : List Nat) (h : Nat) : Bool :=
  fc (known n 0x9876543210 A B) fun K =>
    load W K (gHam n) (load W K (gFor n) (loadU n W K (lemmas W E M (final W E M h) ls) us) fs) hs 0

theorem patC_false {n c add : Nat} {l : List Nat} {i : Nat}
    (h : (patC n c false add l).testBit i = true) :
    ∃ e ∈ l, i = Nat.add (pos n (sig c (e / 16)) (sig c (e % 16))) add := by
  induction l with
  | nil => simp [patC] at h
  | cons a l ih =>
    change (Nat.lor (bit _) (patC n c false add l)).testBit i = true at h
    rw [testBit_lor, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [testBit_bit, land15, shift4] at h
      exact ⟨a, by simp, h⟩
    · obtain ⟨e, he, h⟩ := ih h
      exact ⟨e, by simp [he], h⟩

theorem known_false {n : Nat} {x : Nat → Nat → Prop} {A B : List Nat} (hn : n ≤ 10)
    (hx : Good n x) (hA : small n A) (hB : small n B) (hm : Match x A B) :
    FalseLits (val n x) (known n 0x9876543210 A B) := by
  have hid : ∀ u < 10, sig 0x9876543210 u = u := by decide
  intro i hi hl
  unfold known at hi
  rw [testBit_lor, testBit_lor, Bool.or_eq_true, Bool.or_eq_true] at hi
  rcases hi with (hi | hi) | hi
  · obtain ⟨e, he, rfl⟩ := patC_false hi
    have h1 := hA e he
    rw [hid _ (by omega), hid _ (by omega)] at hl
    exact (lit_neg h1.2).mp hl (hm.1 e he)
  · obtain ⟨e, he, rfl⟩ := patC_false hi
    have h1 := hB e he
    rw [hid _ (by omega), hid _ (by omega)] at hl
    exact hm.2 e he ((lit_pos h1.2).mp hl)
  · have : ∀ m, m ≤ n → (Nat.rec (motive := fun _ => Nat) 0
        (fun u ih => Nat.lor (bit (Nat.succ (pos n u u))) ih) m).testBit i = true → False := by
      intro m
      induction m with
      | zero => intro _ h; simp at h
      | succ m ih =>
        intro hm h
        change (Nat.lor (bit _) _).testBit i = true at h
        rw [testBit_lor, Bool.or_eq_true] at h
        rcases h with h | h
        · obtain rfl := (testBit_bit _ _).mp h
          exact (lit_neg (by omega)).mp hl (hx.diag m (by omega))
        · exact ih (by omega) h
    exact this n le_rfl hi

theorem check_sound {n W E : Nat} {A B hs fs : List Nat} {us : List Use} {ls : List Nat} {h : Nat}
    (hn : n ≤ 10) (hE : ∀ j, E.testBit j = true → j % 2 = 0) (hA : small n A) (hB : small n B)
    (hu : ∀ a ∈ us, small n a.A ∧ small n a.B ∧ Forb n a.A a.B)
    (hc : check n W E (2 ^ W - 1) A B hs fs us ls h = true) : Forb n A B := by
  intro x hx hm
  unfold check at hc
  rw [fc_eq] at hc
  have hK := known_false hn hx hA hB hm
  have h0 : OkDb (val n x) W (2 ^ W - 1) 0 := by
    intro i; left; change (0 >>> (W * i)) &&& _ = 0; simp
  obtain ⟨d1, a1, a2, a3⟩ := load_sound hK (fun c k' h => by
    obtain ⟨h1, h2⟩ := guard_eq h
    exact ⟨_, hamC_sat hx h1, h2⟩) hs 0 h0 (by simp) hc
  obtain ⟨d2, b1, b2, b3⟩ := load_sound hK (fun F k' h => forC_sat hx h) fs d1 a1 a2 a3
  obtain ⟨d3, c1, c2, c3⟩ := loadU_sound hx hK us hu d2 b1 b2 b3
  obtain ⟨d4, e1, e2⟩ := lemmas_sound hE ls d3 c1 c2 c3
  exact final_sound hE e1 e2

/-- A pattern with small entries that is forbidden. -/
def Done (n : Nat) (A B : List Nat) : Prop := small n A ∧ small n B ∧ Forb n A B

noncomputable def smallB (n : Nat) (l : List Nat) : Bool :=
  List.rec true (fun e _ ih => guard (Nat.blt (Nat.div e 16) n) (guard (Nat.blt (Nat.mod e 16) n) ih)) l

theorem smallB_sound {n : Nat} (l : List Nat) (h : smallB n l = true) : small n l := by
  induction l with
  | nil => intro e he; simp at he
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := guard_eq h
    obtain ⟨h2, h3⟩ := guard_eq h2
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · simp only [Nat.blt, Nat.ble_eq] at h1 h2
      exact ⟨h1, h2⟩
    · exact ih h3 e he

/-- The constants for one value of `n`. -/
structure Consts (n W E M : Nat) : Prop where
  hn : n ≤ 10
  hM : M = 2 ^ W - 1
  hE : ∀ j, E.testBit j = true → j % 2 = 0

theorem Consts.mk' {n W E M : Nat} (hn : n ≤ 10) (hM : M = 2 ^ W - 1) (h1 : E < 2 ^ W)
    (h2 : ∀ j < W, E.testBit j = true → j % 2 = 0) : Consts n W E M := by
  refine ⟨hn, hM, fun j hj => ?_⟩
  by_cases h : j < W
  · exact h2 j h hj
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hj
    exact absurd hj (by simp)

theorem done {n W E M : Nat} (hc : Consts n W E M) {A B hs fs : List Nat} {us : List Use}
    {ls : List Nat} {h : Nat} (hu : ∀ a ∈ us, Done n a.A a.B)
    (hk : guard (smallB n A) (guard (smallB n B) (check n W E M A B hs fs us ls h)) = true) :
    Done n A B := by
  obtain ⟨h1, hk⟩ := guard_eq hk
  obtain ⟨h2, hk⟩ := guard_eq hk
  have hA := smallB_sound A h1
  have hB := smallB_sound B h2
  obtain ⟨hn, rfl, hE⟩ := hc
  exact ⟨hA, hB, check_sound hn hE hA hB hu hk⟩

end OMA.Wow40Fin

/-! ### From digraphs to good relations -/

namespace OMA.Wow40Fin

open SimpleGraph

/-- The split bipartite graph of a digraph. -/
abbrev Split {V : Type} (adj : V → V → Prop) : SimpleGraph (V ⊕ V) :=
  SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))

/-- The digraph with loops, on the numbers below `n`. -/
def rel {V : Type} {n : Nat} (e : V ≃ Fin n) (adj : V → V → Prop) (u v : Nat) : Prop :=
  ∃ (hu : u < n) (hv : v < n), u = v ∨ adj (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩)

/-- The vertex of the split graph with a given side and number. -/
def vtx {V : Type} {n : Nat} (e : V ≃ Fin n) (hn : 0 < n) (a : Bool × Nat) : V ⊕ V :=
  if a.1 then Sum.inr (e.symm ⟨a.2 % n, Nat.mod_lt _ hn⟩) else Sum.inl (e.symm ⟨a.2 % n, Nat.mod_lt _ hn⟩)

theorem vtx_inj {V : Type} {n : Nat} (e : V ≃ Fin n) (hn : 0 < n) {a b : Bool × Nat}
    (ha : a.2 < n) (hb : b.2 < n) (h : vtx e hn a = vtx e hn b) : a = b := by
  obtain ⟨s, i⟩ := a
  obtain ⟨t, j⟩ := b
  simp only at ha hb
  cases s <;> cases t <;>
    simp [vtx, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h ⊢ <;> exact h

theorem adj_vtx {V : Type} {n : Nat} (e : V ≃ Fin n) (hn : 0 < n) {adj : V → V → Prop}
    {a b : Bool × Nat} (ha : a.2 < n) (hb : b.2 < n)
    (h : (Split adj).Adj (vtx e hn a) (vtx e hn b)) :
    b.1 ≠ a.1 ∧ (if a.1 then rel e adj b.2 a.2 else rel e adj a.2 b.2) := by
  obtain ⟨s, i⟩ := a
  obtain ⟨t, j⟩ := b
  simp only at ha hb
  rw [SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h⟩ := h
  have key : ∀ {i j : Nat} (hi : i < n) (hj : j < n),
      (e.symm ⟨i, hi⟩ = e.symm ⟨j, hj⟩ ∨ adj (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩)) → rel e adj i j := by
    intro i j hi hj h
    refine ⟨hi, hj, h.imp_left fun h => ?_⟩
    simpa using h
  cases s <;> cases t <;>
    simp [vtx, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h ⊢
  · exact key ha hb (by simpa using h)
  · exact key hb ha (by simpa using h)

theorem two_nbrs {α : Type*} {G : SimpleGraph α} {u : α} (c : G.Walk u u) (hc : c.IsCycle) {x : α}
    (hx : x ∈ c.support) : ∃ y z, y ∈ c.support ∧ z ∈ c.support ∧ y ≠ z ∧ G.Adj x y ∧ G.Adj x z := by
  classical
  have hr := hc.rotate hx
  refine ⟨(c.rotate x hx).snd, (c.rotate x hx).penultimate, ?_, ?_, hr.snd_ne_penultimate,
    Walk.adj_snd hr.not_nil, (Walk.adj_penultimate hr.not_nil).symm⟩
  · exact (Walk.mem_support_rotate_iff _ _ hx).mp (Walk.getVert_mem_support _ _)
  · exact (Walk.mem_support_rotate_iff _ _ hx).mp (Walk.getVert_mem_support _ _)

theorem no_cycle {V : Type} {n : Nat} (e : V ≃ Fin n) (hn : 0 < n) {adj : V → V → Prop}
    (L : List ((Bool × Nat) × Nat)) (hlt : ∀ a ∈ L, a.1.2 < n) (hok : Ok (rel e adj) L) :
    ∀ u (c : (Split adj).Walk u u), c.IsCycle → (∀ z ∈ c.support, ∃ a ∈ L, vtx e hn a.1 = z) →
      False := by
  induction L with
  | nil =>
    intro u c _ h
    obtain ⟨a, ha, _⟩ := h u c.start_mem_support
    simp at ha
  | cons a r ih =>
    intro u c hc h
    by_cases ha : vtx e hn a.1 ∈ c.support
    · obtain ⟨y, z, hy, hz, hyz, hay, haz⟩ := two_nbrs c hc ha
      have key : ∀ w ∈ c.support, (Split adj).Adj (vtx e hn a.1) w →
          w = vtx e hn (!a.1.1, a.2) := by
        intro w hw haw
        obtain ⟨b, hb, rfl⟩ := h w hw
        obtain ⟨h1, h2⟩ := adj_vtx e hn (hlt a (by simp)) (hlt b hb) haw
        rcases List.mem_cons.mp hb with rfl | hb
        · exact absurd rfl h1
        · have h3 : b.1.2 = a.2 := by
            by_contra h3
            exact hok.1 b hb h1 h3 h2
          have h4 : b.1.1 = !a.1.1 := by
            cases h5 : b.1.1 <;> cases h6 : a.1.1 <;> simp_all
          have : b.1 = (!a.1.1, a.2) := Prod.ext h4 h3
          rw [this]
      exact hyz ((key y hy hay).trans (key z hz haz).symm)
    · refine ih (fun b hb => hlt b (by simp [hb])) hok.2 u c hc fun z hz => ?_
      obtain ⟨b, hb, rfl⟩ := h z hz
      rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd hz ha
      · exact ⟨b, hb, rfl⟩

theorem good_rel {V : Type} [Fintype V] [DecidableEq V] {n : Nat} (e : V ≃ Fin n) (hn : 0 < n)
    {adj : V → V → Prop} (hP : ∀ P : List V, P.Nodup → P.IsChain adj → ∃ v, v ∉ P)
    (hF : (Split adj).largestInducedForestSize ≤ n + 1) : Good n (rel e adj) := by
  refine ⟨fun u hu => ⟨hu, hu, Or.inl rfl⟩, ?_, ?_⟩
  · intro s hs
    obtain ⟨hlt, hinj⟩ := hs.lt_inj
    by_contra hcon
    push Not at hcon
    obtain ⟨v, hv⟩ := hP (List.ofFn fun i : Fin n => e.symm ⟨s i, hlt i i.2⟩) (by
      rw [List.nodup_ofFn]
      intro i j hij
      have : s i = s j := by simpa using hij
      exact Fin.ext (hinj i i.2 j j.2 this)) (by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_ofFn] at hi
      obtain ⟨h1, h2, h3⟩ := hcon i hi
      simp only [List.getElem_ofFn]
      refine h3.resolve_left fun h => ?_
      have := hinj i (by omega) (i + 1) hi h
      omega)
    apply hv
    obtain ⟨u, hu, h⟩ := hs (e v) (e v).2
    rw [List.mem_ofFn]
    refine ⟨⟨u, hu⟩, ?_⟩
    rw [Equiv.symm_apply_eq]
    exact Fin.ext h
  · intro L hnd hlt hlen hok
    let S : Finset (V ⊕ V) := ((L.map Prod.fst).map (vtx e hn)).toFinset
    have hcard : S.card = L.length := by
      rw [List.toFinset_card_of_nodup]
      · simp
      · refine List.Nodup.map_on ?_ hnd
        intro a ha b hb hab
        obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
        obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
        exact vtx_inj e hn (hlt _ ha') (hlt _ hb') hab
    have hac : ((Split adj).induce (S : Set (V ⊕ V))).IsAcyclic := by
      intro u c hc
      let f : (Split adj).induce (S : Set (V ⊕ V)) →g Split adj :=
        ⟨fun z => z.1, fun h => h⟩
      have hf : Function.Injective f := fun a b h => Subtype.ext h
      refine no_cycle e hn L hlt hok _ (c.map f) (hc.map hf) ?_
      intro z hz
      rw [Walk.support_map] at hz
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hz
      have hw : w.1 ∈ S := w.2
      simp only [S, List.mem_toFinset, List.mem_map] at hw
      obtain ⟨b, ⟨a, ha, rfl⟩, h⟩ := hw
      exact ⟨a, ha, h⟩
    have : S.card ≤ (Split adj).largestInducedForestSize := by
      unfold SimpleGraph.largestInducedForestSize
      apply le_csSup
      · exact ⟨Fintype.card (V ⊕ V), fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
      · exact ⟨S, hac, rfl⟩
    omega

theorem not_good_one (x : Nat → Nat → Prop) : ¬ Good 1 x := by
  intro h
  obtain ⟨u, hu, _⟩ := h.ham id (fun i hi => ⟨i, hi, rfl⟩)
  omega

theorem not_good {n : Nat} (h : Done n [] []) (x : Nat → Nat → Prop) : ¬ Good n x :=
  fun hx => h.2.2 x hx ⟨by simp, by simp⟩

theorem ac : Consts 2 8 0x55
    0xff := Consts.mk' (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

abbrev aA0 : List Nat := []
abbrev aB0 : List Nat := []
theorem a0 : Done 2 aA0 aB0 := done ac (hs := [16]) (fs := [0x6f0a6400]) (us := []) (ls := [2]) (h
  := 2) (List.forall_mem_nil _) (by decide +kernel)

theorem bc : Consts 3 18 0x15555
    0x3ffff := Consts.mk' (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

abbrev bA0 : List Nat := [1]
abbrev bB0 : List Nat := []
theorem b0 : Done 3 bA0 bB0 := done bc (hs := [528, 258]) (fs := [0x160a786400]) (us := []) (ls :=
  [6145, 3]) (h := 2) (List.forall_mem_nil _) (by decide +kernel)

abbrev bA1 : List Nat := []
abbrev bB1 : List Nat := []
theorem b1 : Done 3 bA1 bB1 := done bc (hs := []) (fs := [0x160b786e00]) (us := [⟨bA0, bB0, [18,
  33], []⟩]) (ls := [4099]) (h := 2) (List.forall_mem_cons.2 ⟨b0, List.forall_mem_nil _⟩) (by decide +kernel)

theorem cc : Consts 4 32 0x55555555
    0xffffffff := Consts.mk' (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

abbrev cA0 : List Nat := [1, 35]
abbrev cB0 : List Nat := []
theorem c0 : Done 4 cA0 cB0 := done cc (hs := [12801, 4896, 306, 12576, 4146]) (fs :=
  [0x200c7a146400, 0x7b21826e6400, 0x1f0b146e6400, 0x210b826e6400]) (us := []) (ls :=
  [0x280301200800806, 2057, 4105, 0x404007]) (h := 3) (List.forall_mem_nil _) (by decide +kernel)

abbrev cA1 : List Nat := [1, 18]
abbrev cB1 : List Nat := []
theorem c1 : Done 4 cA1 cB1 := done cc (hs := [8211]) (fs := [0x2016790a6400, 0x2183150b6e00,
  0x210d14826400]) (us := [⟨cA0, cB0, [12321, 531, 801, 12816], []⟩]) (ls := [0x401005, 0x1401007,
  0x40100a, 0x40280a, 2055]) (h := 4) (List.forall_mem_cons.2 ⟨c0, List.forall_mem_nil _⟩) (by
  decide +kernel)

abbrev cA2 : List Nat := [1]
abbrev cB2 : List Nat := []
theorem c2 : Done 4 cA2 cB2 := done cc (hs := []) (fs := [0x857a1f156f0a, 0x851e140a6400]) (us :=
  [⟨cA1, cB1, [8976], []⟩, ⟨cA0, cB0, [4146, 4131, 12321], []⟩]) (ls := [0x601001006, 0x1002806,
  2051]) (h := 3) (List.forall_mem_cons.2 ⟨c1, List.forall_mem_cons.2 ⟨c0, List.forall_mem_nil _⟩⟩)
  (by decide +kernel)

abbrev cA3 : List Nat := []
abbrev cB3 : List Nat := []
theorem c3 : Done 4 cA3 cB3 := done cc (hs := []) (fs := [0xb701e146400]) (us := [⟨cA2, cB2, [12816,
  8211, 12801], []⟩]) (ls := [0x401004]) (h := 4) (List.forall_mem_cons.2 ⟨c2, List.forall_mem_nil
  _⟩) (by decide +kernel)

theorem dc : Consts 5 50 0x1555555555555
    0x3ffffffffffff := Consts.mk' (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

abbrev dA0 : List Nat := [1, 18, 52]
abbrev dB0 : List Nat := []
theorem d0 : Done 5 dA0 dB0 := done dc (hs := [0x21034, 66115, 8515, 0x23410, 0x21043, 0x42103,
  0x34102, 0x34120, 0x34210, 74800, 0x43210, 0x24310, 4675, 0x21430]) (fs := [0x852a20160c7800,
  0x862a16796f650a, 0x862a0c7a146400, 0x8571228e7a6614, 0x9029847a706614, 0x2c22140a8c6400,
  0x201679280a6400, 0x85291f156e6400, 0x2c8f857b71671e]) (us := []) (ls := [38917, 40965, 0x3c0a804,
  45060, 0xb81103604c0181802a0280a0070240400780b, 0x10300480d81101c03c0980d, 0x401006, 0x801804,
  4122, 4126, 6164, 0x600803809]) (h := 2) (List.forall_mem_nil _) (by decide +kernel)

abbrev dA1 : List Nat := [1, 18, 35]
abbrev dB1 : List Nat := []
theorem d1 : Done 5 dA1 dB1 := done dc (hs := []) (fs := [0x90281e140a6400, 0x2c228e160c7800]) (us
  := [⟨dA0, dB0, [66340, 66595, 0x43210, 0x32410, 0x40321], []⟩]) (ls := [0x200801807, 2053,
  0x800403808]) (h := 4) (List.forall_mem_cons.2 ⟨d0, List.forall_mem_nil _⟩) (by decide +kernel)

abbrev dA2 : List Nat := [1, 35]
abbrev dB2 : List Nat := []
theorem d2 : Done 5 dA2 dB2 := done dc (hs := []) (fs := [0x7c2c8d210d8200, 0x2c22140a8c6400,
  0x867c2c8d6f650a]) (us := [⟨dA0, dB0, [0x32140, 0x32410, 66370, 66610, 0x42310, 0x32104, 66595],
  []⟩, ⟨dA1, dB1, [0x43210, 0x41032, 0x31420], []⟩]) (ls := [0x120080280c, 2057, 4104, 6151,
  0xe0080480f, 2063, 0x803007, 0x100a00803803014]) (h := 2) (List.forall_mem_cons.2 ⟨d0,
  List.forall_mem_cons.2 ⟨d1, List.forall_mem_nil _⟩⟩) (by decide +kernel)

abbrev dA3 : List Nat := [1, 18]
abbrev dB3 : List Nat := []
theorem d3 : Done 5 dA3 dB3 := done dc (hs := []) (fs := [0x218d83140a6400, 0x21170d862c8c00]) (us
  := [⟨dA2, dB2, [0x24103, 0x31042, 0x21043, 0x41032, 0x42130, 0x32140], []⟩]) (ls := [0x401402007,
  0x180400c00802809, 4104]) (h := 2) (List.forall_mem_cons.2 ⟨d2, List.forall_mem_nil _⟩) (by decide +kernel)

abbrev dA4 : List Nat := [1]
abbrev dB4 : List Nat := []
theorem d4 : Done 5 dA4 dB4 := done dc (hs := []) (fs := [0x2c22160c8c7800, 0x2c21168d83790a]) (us
  := [⟨dA3, dB3, [0x20341], []⟩, ⟨dA2, dB2, [0x41032, 0x31042, 0x41023, 0x21043, 0x31024], []⟩]) (ls
  := [0x80500800c01007, 0x401402009, 2056]) (h := 3) (List.forall_mem_cons.2 ⟨d3,
  List.forall_mem_cons.2 ⟨d2, List.forall_mem_nil _⟩⟩) (by decide +kernel)

abbrev dA5 : List Nat := []
abbrev dB5 : List Nat := []
theorem d5 : Done 5 dA5 dB5 := done dc (hs := []) (fs := [0x229028140a6400]) (us := [⟨dA4, dB4,
  [0x31042, 74755, 0x30241, 0x31240], []⟩]) (ls := [0x401001805]) (h := 2) (List.forall_mem_cons.2
  ⟨d4, List.forall_mem_nil _⟩) (by decide +kernel)

theorem ec : Consts 6 72 0x555555555555555555
    0xffffffffffffffffff := Consts.mk' (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

abbrev eA0 : List Nat := [1, 18, 52, 69]
abbrev eB0 : List Nat := []
theorem e0 : Done 6 eA0 eB0 := done ec (hs := [0x245310, 0x345210, 0x543210, 0x231045, 0x501243,
  0x210435, 0x125430, 0x524310, 74580, 0x543021, 0x521043, 0x213450, 0x254103, 0x504312, 0x210354,
  0x354210, 0x210453, 74805, 0x210345, 0x254301, 0x215403, 0x201543, 0x543120, 0x534210, 0x542130,
  0x543102, 0x254310, 0x251043, 0x210543, 0x215430, 0x542103, 0x435210, 0x431520, 75075, 0x21543,
  0x354012, 0x452103, 0x204315, 0x102543]) (fs := [0x37968c82786e6400, 0x21863228140a6400,
  0x9b877a33156e6400, 0x9b87348d796f650a, 0x21178332280a6400, 0x372d2319970a6400,
  0x913798847a706614, 0x21332915836f650a, 0x85673720987a7014, 0x84371696786e6400,
  0x9b913382786e6400, 0x998f8571207a6614, 0x352b1683790a6400, 0x8f8567331f156f0a,
  0x90863329156f650a, 0x362c228d160c7800, 0x9b8769338e7a7014, 0x3690862a16786400,
  0x8416968c786e6400, 0x9a908672682a7a14, 0x9b873416796f650a, 0x352b17851e0a6400,
  0x352b210d14826400, 0x1785372d230f9600, 0x35211683790a6400, 0x85201696786e6400]) (us := []) (ls :=
  [0x1f818, 0x20014, 0x20814, 0x21012, 0x21812, 0x22012, 0x22812, 0x23011, 0x23811, 0x24010,
  0x12417810, 98320, 0x12c18810, 0x1301900f, 0x2680f, 0x12c2104106200c0602f05a1201f81a,
  0x6a0100603c, 0xb427804, 0x185106e1482082b0020181380209013c29804,
  0x80e0008290800d81802303602c0b047, 0xe019801, 0xa80181d02e0561541f82602610025815,
  0x7601c0083f02810023815, 0x2b00800213c1f830, 0x1e8090080b01d801, 0xa0b00c82a04701a1401f80f,
  0x2c1e8370920440e855, 0x2d00c0020d00103f, 0x810c1b801, 0xb80042100e06c048290400a80601283d,
  0x10c078020021081a80508814c20818, 0x1181d001, 0x108a0440203a, 2117, 4161, 0x201c0201c, 2139,
  0x20100181a, 0x201801847, 0x802061, 0x40200700c13404824]) (h := 3) (List.forall_mem_nil _) (by
  decide +kernel)

abbrev eA1 : List Nat := [1, 18, 35, 69]
abbrev eB1 : List Nat := []
theorem e1 : Done 6 eA1 eB1 := done ec (hs := [0x453210, 87075]) (fs := [0x362c8d1f150b6e00,
  0x342a200c7a146400, 0x372d9821170d8200, 0x3521862c8d0c7800, 0x7d69379a90867228,
  0x9b7d338c826e6400, 0x85239b9169336f0a, 0x35858d1f0b6e6400, 0x91379783796f650a,
  0x201679362c0e8c00, 0x85209a907c286400, 0x90867c2d966e6400, 0x90372d230b966e00]) (us := [⟨eA0,
  eB0, [0x501324, 0x321504, 0x103254, 0x320154, 0x301254, 0x32154, 0x32541, 0x45321, 0x310254,
  0x450321, 0x325014, 0x210354, 0x320541, 0x320451, 0x130254, 0x540321, 0x325104, 0x321054,
  0x542013, 0x510324, 0x210543, 0x542301], [0x245013, 75075]⟩]) (ls :=
  [0x68070080241380f00208c0581102c0900d814, 0x1c0200280a0500400102400c0300081d0240940e004,
  0x3c048020020540a01f, 0x800a0320580a820, 0x1006003820, 0x90030120380e8260340040f81304201c15827,
  0x1e0100180a01a04c1501b02409c1180b02c09412010, 0x2002c0280e0280081381c0260a01200c02a0b01000d,
  4097, 2080, 4114, 0x20240600482b, 2081, 4121, 0x202a0100d82b]) (h := 2) (List.forall_mem_cons.2
  ⟨e0, List.forall_mem_nil _⟩) (by decide +kernel)

abbrev eA2 : List Nat := [1, 18, 35, 52]
abbrev eB2 : List Nat := []
theorem e2 : Done 6 eA2 eB2 := done ec (hs := []) (fs := [0x9b338e847a706614, 0x379a2b21170d8200])
  (us := [⟨eA0, eB0, [0x432105, 0x432510, 0x321450, 0x453210, 0x210435], []⟩, ⟨eA1, eB1, [0x104325],
  [0x340125]⟩]) (ls := [0x300e00800809, 2054, 4102, 0x90080040300b]) (h := 3)
  (List.forall_mem_cons.2 ⟨e0, List.forall_mem_cons.2 ⟨e1, List.forall_mem_nil _⟩⟩) (by decide +kernel)

abbrev eA3 : List Nat := [1, 35, 69]
abbrev eB3 : List Nat := []
theorem e3 : Done 6 eA3 eB3 := done ec (hs := []) (fs := [0x9a7c2c218d83650a, 0x69379a90297b711e,
  0x7b21978d836f650a, 0x73379a90867c6828, 0x876937978d796f0a, 0x9b7d338c826e6400,
  0x342a20160a786400, 0x3479220e90286400, 0x37229a902a16790a]) (us := [⟨eA0, eB0, [0x132504,
  0x150324, 0x102354, 0x532014, 0x352104, 0x320154, 0x532104], []⟩, ⟨eA1, eB1, [0x103542, 0x321504,
  0x102354, 0x104532, 0x541023, 0x325104, 0x105432, 0x320154, 0x103254, 0x541032, 0x501324,
  0x321054], [0x205431, 0x452013, 0x235401, 0x450231, 0x230451, 0x450123]⟩, ⟨eA2, eB2, [0x235410],
  [0x23154]⟩]) (ls := [22557, 26653, 0x160400280d01004c1002402400c05026,
  0xc00c03800817038054028210240600d002, 0x102003401025, 0x100802000c070120360241201803e08c02815,
  0x403c048110020480201b03c0901300d, 0x102405405029, 2061, 0x102401803828, 0x401825, 0x802015,
  0x20680b80600e0600502f]) (h := 3) (List.forall_mem_cons.2 ⟨e0, List.forall_mem_cons.2 ⟨e1,
  List.forall_mem_cons.2 ⟨e2, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

abbrev eA4 : List Nat := [1, 18, 52]
abbrev eB4 : List Nat := []
theorem e4 : Done 6 eA4 eB4 := done ec (hs := []) (fs := [0x9a902a847a706614, 0x3797281e140a6400,
  0x98847a2c148c6400]) (us := [⟨eA0, eB0, [0x534210, 0x214530, 0x210543], []⟩, ⟨eA3, eB3, [0x210543,
  0x205314, 0x521043, 0x105324, 0x215043, 0x421053], []⟩, ⟨eA2, eB2, [0x521043], []⟩]) (ls :=
  [0x300a0200380c, 2059, 4102, 6149, 0x100a02401811, 0x40280e, 0x80300c, 0x40280200800a01807812]) (h
  := 2) (List.forall_mem_cons.2 ⟨e0, List.forall_mem_cons.2 ⟨e3, List.forall_mem_cons.2 ⟨e2,
  List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

abbrev eA5 : List Nat := [1, 18, 35]
abbrev eB5 : List Nat := []
theorem e5 : Done 6 eA5 eB5 := done ec (hs := []) (fs := [0x9a902883796f650a, 0x342a200c7a146400])
  (us := [⟨eA4, eB4, [0x532410, 0x405321, 0x432510, 0x534210, 0x504321], [0x501423, 0x541023,
  0x541230, 0x523410]⟩]) (ls := [16394, 0xa0100140380c, 2051, 4102, 6150, 0x600405005]) (h := 3)
  (List.forall_mem_cons.2 ⟨e4, List.forall_mem_nil _⟩) (by decide +kernel)

abbrev eA6 : List Nat := [1, 35]
abbrev eB6 : List Nat := []
theorem e6 : Done 6 eA6 eB6 := done ec (hs := []) (fs := [0x37232c180e968c00, 0x902a7d853723970a])
  (us := [⟨eA4, eB4, [0x410352, 0x410523, 0x452310, 0x532410, 0x432510, 0x510432], []⟩, ⟨eA5, eB5,
  [0x543210], []⟩, ⟨eA3, eB3, [0x341052, 0x104532, 0x541032], []⟩]) (ls := [0x500c0040100c, 2059,
  4107, 6150, 8204, 0x101800c0500200c01003810]) (h := 10) (List.forall_mem_cons.2 ⟨e4,
  List.forall_mem_cons.2 ⟨e5, List.forall_mem_cons.2 ⟨e3, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

abbrev eA7 : List Nat := [1, 18]
abbrev eB7 : List Nat := []
theorem e7 : Done 6 eA7 eB7 := done ec (hs := []) (fs := [0x21342a160c827800, 0x9b913382786e6400])
  (us := [⟨eA6, eB6, [0x432150, 0x452310, 0x453210, 0x253410, 0x421035, 0x432105, 0x431025],
  [0x250413]⟩]) (ls := [0x400e0180280a, 2050, 0xa00a0100300b]) (h := 2) (List.forall_mem_cons.2 ⟨e6,
  List.forall_mem_nil _⟩) (by decide +kernel)

abbrev eA8 : List Nat := [1]
abbrev eB8 : List Nat := []
theorem e8 : Done 6 eA8 eB8 := done ec (hs := []) (fs := [0x362c1e140a8c6400, 0x9a902b857b1e650a])
  (us := [⟨eA6, eB6, [0x241053, 0x351024, 0x243105, 0x251043], [0x352401]⟩, ⟨eA7, eB7, [0x534210,
  0x532104, 0x324051, 0x532410], []⟩]) (ls := [0x100a00c0300b, 2056, 4100, 0x4010008090180180580d])
  (h := 8) (List.forall_mem_cons.2 ⟨e6, List.forall_mem_cons.2 ⟨e7, List.forall_mem_nil _⟩⟩) (by
  decide +kernel)

abbrev eA9 : List Nat := []
abbrev eB9 : List Nat := []
theorem e9 : Done 6 eA9 eB9 := done ec (hs := []) (fs := [0x2a0c7a3723199600]) (us := [⟨eA8, eB8,
  [0x41523], [0x143502, 0x143052, 0x130245, 0x430215]⟩]) (ls := [0x100a00801806]) (h := 5)
  (List.forall_mem_cons.2 ⟨e8, List.forall_mem_nil _⟩) (by decide +kernel)

theorem done_empty (n : Nat) (h2 : 2 ≤ n) (h6 : n ≤ 6) : Done n [] [] := by
  obtain rfl | rfl | rfl | rfl | rfl : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  · exact a0
  · exact b1
  · exact c3
  · exact d5
  · exact e9

end OMA.Wow40Fin

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R4.H1 := by
  intro V _ _ adj _ _ h1 h6 hF
  by_contra hcon
  push Not at hcon
  have hg := OMA.Wow40Fin.good_rel (Fintype.equivFin V) (by omega) hcon hF
  rcases Nat.lt_or_ge (Fintype.card V) 2 with h | h
  · have e : Fintype.card V = 1 := by omega
    generalize OMA.Wow40Fin.rel (Fintype.equivFin V) adj = x at hg
    rw [e] at hg
    exact OMA.Wow40Fin.not_good_one x hg
  · exact OMA.Wow40Fin.not_good (OMA.Wow40Fin.done_empty _ h h6) _ hg
