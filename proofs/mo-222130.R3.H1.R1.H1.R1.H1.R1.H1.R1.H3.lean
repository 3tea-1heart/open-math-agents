import OMAReductions.R_mo_222130_R3_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
-- Source: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ABC
-- Credit: OpenAI (openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache License 2.0)
Adapted under Apache License 2.0 into a shallow 4-ary reduction tree (4 levels below H1).
-/

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLLogic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}
theorem Makes.iUnion [Finite I] {D : I → Signals σ} (h : ∀ i, Makes w S k (D i)) :
    Makes w S (Nat.card I * k) (⋃ i, D i) := by
  let := Fintype.ofFinite I
  have aux (a : Finset I) : Makes w S (a.card * k) (⋃ i ∈ a, D i) := by
    induction a using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
      exact Makes.stop (Set.empty_subset _)
    | @insert i a hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      simpa using (h i).union ih
  simpa [Nat.card_eq_fintype_card] using aux Finset.univ
theorem Makes.range [Finite I] {a : I → σ → Bool} (h : ∀ i, Bit w S k (a i)) :
    Makes w S (Nat.card I * k) (Set.range a) := by
  simpa only [Set.iUnion_singleton_eq_range] using Makes.iUnion h
theorem Codec.Easy.make {c : Codec α} {x : σ → α} (h : c.Easy w S k x) :
    Makes w S (c.len * k) (c.ofFn x) :=
  Makes.range h
theorem Makes.gateFin {D : Signals σ} (h : Makes w S k D) {n : ℕ} (hn : n ≤ max 4 w)
    (a : Fin n → σ → Bool) (ha : ∀ i, a i ∈ D) (f : (Fin n → Bool) → Bool) :
    Bit w S (k+1) (fun s => f (a · s)) :=
  h.trans (.step hn a (fun i => .inl (ha i)) f
    (.stop (Set.singleton_subset_iff.mpr (.inl (Set.mem_insert ..)))))
namespace Bit
theorem gate [Finite I] {a : I → σ → Bool}
    (h : ∀ i, Bit w S k (a i)) (hw : Nat.card I ≤ max 4 w) (f : (I → Bool) → Bool) :
    Bit w S (Nat.card I * k + 1) (fun s => f (a · s)) := by
  let e := Finite.equivFin I
  simpa using (Makes.range h).gateFin hw (fun i => a (e.symm i))
    (fun i => ⟨_, rfl⟩) (fun u => f fun i => u (e i))
variable {a b c : σ → Bool}
theorem map (h : Bit w S k a) (f : Bool → Bool) :
    Bit w S (k+1) (fun s => f (a s)) :=
  Makes.gateFin h (n:=1) (by omega) (fun _ => a) (by simp) (fun x => f (x 0))
theorem map₂ (h : Bit w S k a) (g : Bit w S l b) (f : Bool → Bool → Bool) :
    Bit w S (k+l+1) (fun s => f (a s) (b s)) :=
  (Makes.union h g).gateFin (n:=2) (by omega) ![a, b]
    (by simp [Fin.forall_fin_two]) (fun x => f (x 0) (x 1))
theorem map₃ (h : Bit w S k a) (g : Bit w S l b) (i : Bit w S m c)
    (f : Bool → Bool → Bool → Bool) :
    Bit w S (k+l+m+1) (fun s => f (a s) (b s) (c s)) :=
  ((Makes.union h g).union i).gateFin (n:=3) (by omega) ![a, b, c]
    (by simp [Fin.forall_fin_succ]) (fun x => f (x 0) (x 1) (x 2))
theorem not (h : Bit w S k a) : Bit w S (k+1) (fun s => !(a s)) := h.map _
theorem and (h : Bit w S k a) (g : Bit w S l b) :
    Bit w S (k+l+1) (fun s => a s && b s) := h.map₂ g _
theorem or (h : Bit w S k a) (g : Bit w S l b) :
    Bit w S (k+l+1) (fun s => a s || b s) := h.map₂ g _
theorem eq (h : Bit w S k a) (g : Bit w S l b) :
    Test w S (k+l+1) (fun s => a s = b s) :=
  (h.map₂ g (· == ·)).test.congr (by simp)
end Bit
namespace Test
variable {P Q : σ → Prop}
theorem map (h : Test w S k P) (f : Prop → Prop) : Test w S (k+1) (fun s => f (P s)) :=
  (h.bit.map (fun b => decide (f (b = true)))).test.congr (by simp)
theorem map₂ (h : Test w S k P) (g : Test w S l Q) (f : Prop → Prop → Prop) :
    Test w S (k+l+1) (fun s => f (P s) (Q s)) :=
  (h.bit.map₂ g.bit (fun b c => decide (f (b = true) (c = true)))).test.congr (by simp)
theorem not (h : Test w S k P) : Test w S (k+1) (fun s => ¬ P s) := h.map _
theorem and (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s ∧ Q s) := h.map₂ g (· ∧ ·)
theorem or (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s ∨ Q s) := h.map₂ g (· ∨ ·)
theorem imp (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s → Q s) := h.map₂ g (· → ·)
theorem iff (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s ↔ Q s) := h.map₂ g (· ↔ ·)
theorem ball (t : Finset I) {R : I → σ → Prop}
    (h : ∀ i ∈ t, Test w S k (R i)) :
    Test w S (t.card * (k+1)) (fun s => ∀ i ∈ t, R i s) := by
  induction t using Finset.induction_on with
  | empty =>
    simpa using (const True : Test w S 0 _)
  | @insert i t hi ih =>
    have g := (h i (by simp)).and (ih (fun j hj => h j (by simp [hj])))
    refine (g.congr (by simp)).mono ?_
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    omega
theorem bex (t : Finset I) {R : I → σ → Prop}
    (h : ∀ i ∈ t, Test w S k (R i)) :
    Test w S (t.card * (k+1)) (fun s => ∃ i ∈ t, R i s) := by
  induction t using Finset.induction_on with
  | empty =>
    simpa using (const False : Test w S 0 _)
  | @insert i t hi ih =>
    have g := (h i (by simp)).or (ih (fun j hj => h j (by simp [hj])))
    refine (g.congr (by simp)).mono ?_
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    omega
theorem all [Finite I] {R : I → σ → Prop} (h : ∀ i, Test w S k (R i)) :
    Test w S (Nat.card I * (k+1)) (fun s => ∀ i, R i s) := by
  let := Fintype.ofFinite I
  simpa [Nat.card_eq_fintype_card] using ball Finset.univ (fun i _ => h i)
theorem ex [Finite I] {R : I → σ → Prop} (h : ∀ i, Test w S k (R i)) :
    Test w S (Nat.card I * (k+1)) (fun s => ∃ i, R i s) := by
  let := Fintype.ofFinite I
  simpa [Nat.card_eq_fintype_card] using bex Finset.univ (fun i _ => h i)
end Test
public def Signals.pull (S : Signals σ) (f : τ → σ) : Signals τ :=
  (fun b => b ∘ f) '' S
theorem Signals.pull_insert (a : σ → Bool) (f : τ → σ) :
    Signals.pull (insert a S) f = insert (a ∘ f) (S.pull f) := Set.image_insert_eq
theorem Signals.available_pull (S : Signals σ) (f : τ → σ) :
    available (S.pull f) = (available S).pull f := by
  unfold pull available
  rw [Set.image_union, ← Set.range_comp]
  rfl
theorem Signals.pull_range (a : I → σ → Bool) (f : τ → σ) :
    Signals.pull (Set.range a) f = Set.range (fun i => a i ∘ f) := by
  unfold pull
  rw [← Set.range_comp]
  rfl
theorem Codec.pull_src (c : Codec σ) (f : τ → σ) :
    c.src.pull f = c.ofFn f := Signals.pull_range ..
theorem Makes.pull {D : Signals σ} (h : Makes w S k D) (f : τ → σ) :
    Makes w (S.pull f) k (D.pull f) := by
  induction h with
  | stop hd =>
    apply stop
    rw [Signals.available_pull]
    exact Set.image_mono hd
  | step hn a ha gate _ ih =>
    rw [Signals.pull_insert] at ih
    refine step hn (fun i => a i ∘ f) ?_ gate ih
    rw [Signals.available_pull]
    exact fun i => ⟨_, ha i, rfl⟩
theorem Bit.pull {b : σ → Bool} (h : Bit w S k b) (f : τ → σ) :
    Bit w (S.pull f) k (fun t => b (f t)) :=
  (Makes.pull h f).bit ⟨b, rfl, rfl⟩
theorem Test.pull {P : σ → Prop} (h : Test w S k P) (f : τ → σ) :
    Test w (S.pull f) k (fun t => P (f t)) := Bit.pull h f
theorem Digits.pull {z : σ → ℤ} (h : Digits w S k z) (f : τ → σ) :
    Digits w (S.pull f) k (fun t => z (f t)) :=
  fun i => (h i).pull f
theorem Codec.Easy.pull {c : Codec α} {x : σ → α} (h : c.Easy w S k x) (f : τ → σ) :
    c.Easy w (S.pull f) k (fun t => x (f t)) :=
  fun i => (h i).pull f
section Comp
variable {c : Codec τ} {y : σ → τ}
theorem Bit.comp {b : τ → Bool} (h : Bit w c.src k b) (g : c.Easy w S l y) :
    Bit w S (c.len*l + k) (fun s => b (y s)) := by
  have a := h.pull y
  rw [c.pull_src] at a
  exact a.after g.make
theorem Test.comp {P : τ → Prop} (h : Test w c.src k P) (g : c.Easy w S l y) :
    Test w S (c.len*l + k) (fun s => P (y s)) := Bit.comp h g
theorem Digits.comp {z : τ → ℤ} (h : Digits w c.src k z) (g : c.Easy w S l y) :
    Digits w S (c.len*l + k) (fun s => z (y s)) :=
  fun i => (h i).comp g
theorem Codec.Easy.comp {d : Codec α} {x : τ → α} (h : d.Easy w c.src k x)
    (g : c.Easy w S l y) :
    d.Easy w S (c.len*l + k) (fun s => x (y s)) :=
  fun i => (h i).comp g
end Comp
section CompWord
variable [Finite I] {u : σ → I → Bool}
theorem Bit.comp_word {b : (I → Bool) → Bool} (h : Bit w (coords I) k b) (g : ∀ i, Bit w S l (u · i)) :
    Bit w S (Nat.card I*l + k) (fun s => b (u s)) :=
  Bit.comp (c := Codec.word I) h g
theorem Test.comp_word {P : (I → Bool) → Prop} (h : Test w (coords I) k P)
    (g : ∀ i, Bit w S l (u · i)) :
    Test w S (Nat.card I*l + k) (fun s => P (u s)) :=
  Test.comp (c := Codec.word I) h g
theorem Test.rewire {P : (I → Bool) → Prop} (h : Test w (coords I) k P)
    (g : ∀ i, Bit w S 0 (u · i)) :
    Test w S k (fun s => P (u s)) := by
  simpa using h.comp_word g
end CompWord
theorem Makes.extend {D : Signals σ} (h : Makes w S k D) {f : σ → τ}
    {T : Signals τ} (hs : S ⊆ T.pull f) :
    ∃ E : Signals τ, Makes w T k E ∧ D ⊆ E.pull f := by
  induction h generalizing T with
  | stop hd =>
    refine ⟨_, stop (Set.Subset.refl _), hd.trans ?_⟩
    rw [← Signals.available_pull]
    exact available_sup (hs.trans Set.subset_union_left)
  | step hn a ha gate _ ih =>
    have hex (i) : a i ∈ (available T).pull f := by
      rw [← Signals.available_pull]
      exact available_sup (hs.trans Set.subset_union_left) (ha i)
    choose b hb he using hex
    rw [← funext he] at ih
    obtain ⟨E, hE, hsub⟩ :=
      ih (T := insert (fun y => gate (b · y)) T)
        (by rw [Signals.pull_insert]; exact Set.insert_subset_insert hs)
    exact ⟨E, step hn b hb gate hE, hsub⟩
theorem Bit.extend {f : τ → σ} {b : τ → Bool} (h : Bit w (S.pull f) k b) :
    ∃ a, Bit w S k a ∧ ∀ t, a (f t) = b t := by
  obtain ⟨_, hE, hsub⟩ := Makes.extend h (Set.Subset.refl _)
  obtain ⟨a, ha, he⟩ := hsub (Set.mem_singleton b)
  exact ⟨a, hE.bit ha, congrFun he⟩
theorem Test.extend {f : τ → σ} {P : τ → Prop} (h : Test w (S.pull f) k P) :
    ∃ Q, Test w S k Q ∧ ∀ t, Q (f t) ↔ P t := by
  obtain ⟨_, ha, he⟩ := h.bit.extend
  exact ⟨_, ha.test, by simp [he]⟩
theorem coords_pull_val (c : Codec α) : (coords c.idx).pull c.val = c.src :=
  Signals.pull_range ..
theorem Bit.extend_src {c : Codec α} {b : α → Bool} (h : Bit w c.src k b) :
    ∃ a, Bit w (coords c.idx) k a ∧ ∀ x, a (c.val x) = b x :=
  Bit.extend (by rwa [coords_pull_val])
theorem Test.extend_src {c : Codec α} {P : α → Prop} (h : Test w c.src k P) :
    ∃ Q, Test w (coords c.idx) k Q ∧ ∀ x, Q (c.val x) ↔ P x :=
  Test.extend (by rwa [coords_pull_val])
theorem Bit.ite {P : σ → Prop} [DecidablePred P] {a b : σ → Bool}
    (h : Test w S k P) (g : Bit w S l a) (i : Bit w S m b) :
    Bit w S (k+l+m+1) (fun s => if P s then a s else b s) :=
  (h.bit.map₃ g i (fun d u v => if d then u else v)).congr (by simp)
theorem Test.ite {P : σ → Prop} [DecidablePred P] {A B : σ → Prop}
    (h : Test w S k P) (g : Test w S l A) (i : Test w S m B) :
    Test w S (k+l+m+1) (fun s => if P s then A s else B s) :=
  (Bit.ite h g.bit i.bit).test.congr (by intro s; by_cases t : P s <;> simp [t])
theorem Digits.ite {P : σ → Prop} [DecidablePred P] {x y : σ → ℤ}
    (h : Test w S k P) (g : Digits w S l x) (i : Digits w S m y) :
    Digits w S (k+l+m+1) (fun s => if P s then x s else y s) :=
  fun j => (Bit.ite h (g j) (i j)).congr (by intro s; by_cases t : P s <;> simp [t])
theorem Codec.Easy.ite {c : Codec α} {P : σ → Prop} [DecidablePred P] {x y : σ → α}
    (h : Test w S k P) (g : c.Easy w S l x) (i : c.Easy w S m y) :
    c.Easy w S (k+l+m+1) (fun s => if P s then x s else y s) :=
  fun j => (Bit.ite h (g j) (i j)).congr (by intro s; by_cases t : P s <;> simp [t])
theorem Bit.by_cases {P : σ → Prop} {a : σ → Bool}
    (h : Test w S k P)
    (yes : Bit w (S.pull Subtype.val) l (fun s : {s // P s} => a s.val))
    (no : Bit w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => a s.val)) :
    Bit w S (k+l+m+1) a := by
  obtain ⟨_, hy, hy'⟩ := yes.extend
  obtain ⟨_, hn, hn'⟩ := no.extend
  apply (ite h hy hn).congr
  intro s
  split
  · exact hy' ⟨_, by assumption⟩
  · exact hn' ⟨_, by assumption⟩
theorem Test.by_cases {P Q : σ → Prop}
    (h : Test w S k P)
    (yes : Test w (S.pull Subtype.val) l (fun s : {s // P s} => Q s.val))
    (no : Test w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => Q s.val)) :
    Test w S (k+l+m+1) Q :=
  Bit.by_cases h yes no
theorem Digits.by_cases {P : σ → Prop} {x : σ → ℤ}
    (h : Test w S k P)
    (yes : Digits w (S.pull Subtype.val) l (fun s : {s // P s} => x s.val))
    (no : Digits w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => x s.val)) :
    Digits w S (k+l+m+1) x :=
  fun j => Bit.by_cases h (yes j) (no j)
theorem Codec.Easy.by_cases {c : Codec α} {P : σ → Prop} {x : σ → α}
    (h : Test w S k P)
    (yes : c.Easy w (S.pull Subtype.val) l (fun s : {s // P s} => x s.val))
    (no : c.Easy w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => x s.val)) :
    c.Easy w S (k+l+m+1) x :=
  fun j => Bit.by_cases h (yes j) (no j)
section Cover
variable [Finite I] {P : I → σ → Prop}
theorem Bit.cover {a : σ → Bool}
    (h : ∀ i, Test w S k (P i)) (hall : ∀ s, ∃ i, P i s)
    (g : ∀ i, Bit w (S.pull Subtype.val) l (fun s : {s // P i s} => a s.val)) :
    Bit w S (Nat.card I * (k+l+2)) a := by
  choose b hb he using fun i => (g i).extend
  apply test_bit_iff.mp
  apply (Test.ex (fun i => (h i).and (hb i).test)).congr
  intro s
  constructor
  · rintro ⟨i, hi, hi'⟩
    exact (he i ⟨s,hi⟩).symm.trans hi'
  · intro hs
    obtain ⟨i, hi⟩ := hall s
    exact ⟨i, hi, (he i ⟨s,hi⟩).trans hs⟩
theorem Test.cover {Q : σ → Prop}
    (h : ∀ i, Test w S k (P i)) (hall : ∀ s, ∃ i, P i s)
    (g : ∀ i, Test w (S.pull Subtype.val) l (fun s : {s // P i s} => Q s.val)) :
    Test w S (Nat.card I * (k+l+2)) Q :=
  Bit.cover h hall g
theorem Digits.cover {x : σ → ℤ}
    (h : ∀ i, Test w S k (P i)) (hall : ∀ s, ∃ i, P i s)
    (g : ∀ i, Digits w (S.pull Subtype.val) l (fun s : {s // P i s} => x s.val)) :
    Digits w S (Nat.card I * (k+l+2)) x :=
  fun j => Bit.cover h hall (fun i => g i j)
theorem Codec.Easy.cover {c : Codec α} {x : σ → α}
    (h : ∀ i, Test w S k (P i)) (hall : ∀ s, ∃ i, P i s)
    (g : ∀ i, c.Easy w (S.pull Subtype.val) l (fun s : {s // P i s} => x s.val)) :
    c.Easy w S (Nat.card I * (k+l+2)) x :=
  fun j => Bit.cover h hall (fun i => g i j)
end Cover
namespace Codec
variable {c : Codec α} {d : Codec β} {x y : σ → α}
theorem Easy.eq (h : c.Easy w S k x) (g : c.Easy w S l y) :
    Test w S (c.len * (k+l+2)) (fun s => x s = y s) :=
  (Test.all (fun i => (h i).eq (g i))).congr
    (fun _ => ⟨fun ha => c.inj (funext ha), by simp +contextual⟩)
theorem Easy.eq_const (h : c.Easy w S k x) (a : α) :
    Test w S (c.len * (k+2)) (fun s => x s = a) :=
  h.eq (l:=0) (.const a)
theorem Easy.gate (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (f : α → Bool) :
    Bit w S (c.len*k+1) (fun s => f (x s)) := by
  let g := Function.extend c.val f (fun _ => false)
  exact (Bit.gate h hw g).congr (fun s => c.inj.extend_apply ..)
theorem Easy.gate_test (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (P : α → Prop) :
    Test w S (c.len*k+1) (fun s => P (x s)) :=
  h.gate hw (fun a => decide (P a))
theorem Easy.gate_digits (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (f : α → ℤ) :
    Digits w S (c.len*k+1) (fun s => f (x s)) :=
  fun j => h.gate hw (fun a => (f a).testBit j)
theorem Easy.gate_easy (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (f : α → β) :
    d.Easy w S (c.len*k+1) (fun s => f (x s)) :=
  fun j => h.gate hw (fun a => d.val (f a) j)
theorem fast_short (hw : c.len ≤ max 4 w) : c.Fast w (c.len+1) where
  len_le := by omega
  test := by
    have h := Bit.gate (I:=c.idx) (fun i => Bit.coord (k:=0) i) hw
      (fun u => decide (u ∈ Set.range c.val))
    exact (h.test.congr (by simp)).mono (by simp)
theorem Fast.test_exists (h : c.Fast w k) {R : α → Prop} (g : Test w c.src l R) :
    Test w (coords c.idx) (k+l+1) (fun u => ∃ a, c.val a = u ∧ R a) := by
  obtain ⟨Q,hQ,he⟩ := g.extend_src
  refine (h.test.and hQ).congr ?_
  rintro u
  constructor
  · rintro ⟨⟨a,rfl⟩,ha⟩
    exact ⟨a,rfl,(he a).mp ha⟩
  · rintro ⟨a,rfl,ha⟩
    exact ⟨⟨a,rfl⟩,(he a).mpr ha⟩
theorem Fast.check (h : c.Fast w k) (u : σ → c.idx → Bool)
    (hu : ∀ i, Bit w S l (u · i)) :
    Test w S (c.len*l + k) (fun s => u s ∈ Set.range c.val) :=
  h.test.comp_word hu
theorem Fast.check_input (h : c.Fast w k) (u : σ → c.idx → Bool)
    (hu : ∀ i, Bit w S 0 (u · i)) :
    Test w S k (fun s => u s ∈ Set.range c.val) := by
  simpa using h.check u hu
@[simp] theorem len_word [Finite I] : (word I).len = Nat.card I := rfl
theorem fast_word (I : Type) [Finite I] : (word I).Fast w (Nat.card I) where
  len_le := le_rfl
  test := (Test.const True).congr (fun u => (iff_true_intro ⟨u,rfl⟩).symm)
@[simp] theorem len_bool : bool.len = 1 := by
  change Nat.card Unit = 1
  simp
theorem easy_bool_iff {a : σ → Bool} : bool.Easy w S k a ↔ Bit w S k a :=
  ⟨fun h => h (), fun h _ => h⟩
theorem fast_bool : bool.Fast w 1 where
  len_le := len_bool.le
  test := (Test.const True).congr
    (fun u => (iff_true_intro ⟨u (),funext (by rintro ⟨⟩; rfl)⟩).symm)
@[simp] theorem len_trivial [Subsingleton α] : (Codec.trivial α).len = 0 := by
  change Nat.card Empty = 0
  simp
theorem easy_trivial [Subsingleton α] : (Codec.trivial α).Easy w S k x := fun i => Empty.elim i
theorem fast_trivial (α : Type) [Subsingleton α] : (Codec.trivial α).Fast w 0 where
  len_le := len_trivial.le
  test := (Test.const (Nonempty α)).congr
    (fun _ => ⟨fun ⟨a⟩ => ⟨a,funext fun i => Empty.elim i⟩, fun ⟨a,_⟩ => ⟨a⟩⟩)
@[simp] theorem len_restrict (f : β → α) (hf) : (c.restrict f hf).len = c.len := rfl
@[simp] theorem len_equiv (e : β ≃ α) : (c.equiv e).len = c.len := rfl
@[simp] theorem len_subtype (p : α → Prop) : (c.subtype p).len = c.len := rfl
theorem easy_restrict_iff {f : β → α} {hf} {z : σ → β} :
    (c.restrict f hf).Easy w S k z ↔ c.Easy w S k (fun s => f (z s)) := Iff.rfl
theorem easy_equiv_iff {e : β ≃ α} {z : σ → β} :
    (c.equiv e).Easy w S k z ↔ c.Easy w S k (fun s => e (z s)) := Iff.rfl
theorem easy_subtype_iff {p : α → Prop} {z : σ → {a // p a}} :
    (c.subtype p).Easy w S k z ↔ c.Easy w S k (fun s => (z s).val) := Iff.rfl
theorem Easy.val {p : α → Prop} {z : σ → {a // p a}} (h : (c.subtype p).Easy w S k z) :
    c.Easy w S k (fun s => (z s).val) := h
theorem Fast.restrict (h : c.Fast w k) {f : β → α} {hf : Function.Injective f}
    (g : Test w c.src l (fun x => x ∈ Set.range f)) :
    (c.restrict f hf).Fast w (k+l+1) where
  len_le := h.len_le.trans (by omega)
  test := (h.test_exists g).congr (fun _ =>
    ⟨by rintro ⟨_,ha,⟨b,rfl⟩⟩; exact ⟨b,ha⟩,
      fun ⟨b,hb⟩ => ⟨_,hb,⟨b,rfl⟩⟩⟩)
theorem Fast.equiv (h : c.Fast w k) (e : β ≃ α) : (c.equiv e).Fast w k where
  len_le := h.len_le
  test := h.test.congr (fun _ =>
    ⟨fun ⟨a,ha⟩ => by
      obtain ⟨b,rfl⟩ := e.surjective a
      exact ⟨b,ha⟩,
      fun ⟨b,hb⟩ => ⟨e b,hb⟩⟩)
theorem Fast.subtype (h : c.Fast w k) {p : α → Prop} (g : Test w c.src l p) :
    (c.subtype p).Fast w (k+l+1) :=
  h.restrict (g.congr (fun a => ⟨fun ha => ⟨⟨a,ha⟩,rfl⟩,
    by rintro ⟨b,rfl⟩; exact b.property⟩))
@[simp] theorem len_prod : (c.prod d).len = c.len + d.len := by
  change Nat.card (c.idx ⊕ d.idx) = _
  rw [Nat.card_sum]
  rfl
theorem easy_prod_iff {z : σ → α × β} :
    (c.prod d).Easy w S k z ↔
      c.Easy w S k (fun s => (z s).1) ∧ d.Easy w S k (fun s => (z s).2) :=
  ⟨fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩,
    by
      rintro ⟨h,g⟩ (i|j)
      · exact h i
      · exact g j⟩
theorem Easy.fst {z : σ → α × β} (h : (c.prod d).Easy w S k z) :
    c.Easy w S k (fun s => (z s).1) := (easy_prod_iff.mp h).1
theorem Easy.snd {z : σ → α × β} (h : (c.prod d).Easy w S k z) :
    d.Easy w S k (fun s => (z s).2) := (easy_prod_iff.mp h).2
theorem Easy.prod {z : σ → β} (h : c.Easy w S k x) (g : d.Easy w S k z) :
    (c.prod d).Easy w S k (fun s => (x s, z s)) :=
  easy_prod_iff.mpr ⟨h,g⟩
theorem Fast.prod (h : c.Fast w k) (g : d.Fast w l) :
    (c.prod d).Fast w (k+l+1) where
  len_le := by rw [len_prod]; exact (Nat.add_le_add h.len_le g.len_le).trans (by omega)
  test := by
    apply ((h.check_input (fun u i => u (.inl i)) (fun _ => .coord _)).and
      (g.check_input (fun u j => u (.inr j)) (fun _ => .coord _))).congr
    intro u
    constructor
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      refine ⟨(a,b), funext ?_⟩
      rintro (i|j)
      · exact congrFun ha i
      · exact congrFun hb j
    · rintro ⟨⟨a,b⟩,rfl⟩
      exact ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
section Pi
variable {A : I → Type} {e : ∀ i, Codec (A i)}
@[simp] theorem len_pi [Fintype I] : (pi e).len = ∑ i, (e i).len := by
  change Nat.card (Σ i, (e i).idx) = _
  rw [Nat.card_sigma]
  rfl
variable [Finite I]
theorem easy_pi_iff {z : σ → ∀ i, A i} :
    (pi e).Easy w S k z ↔ ∀ i, (e i).Easy w S k (fun s => z s i) :=
  ⟨fun h i j => h ⟨i,j⟩, fun h ⟨i,j⟩ => h i j⟩
theorem Easy.apply {z : σ → ∀ i, A i} (h : (Codec.pi e).Easy w S k z) (i : I) :
    (e i).Easy w S k (fun s => z s i) := easy_pi_iff.mp h i
theorem Easy.pi {z : ∀ i, σ → A i} (h : ∀ i, (e i).Easy w S k (z i)) :
    (Codec.pi e).Easy w S k (fun s i => z i s) := easy_pi_iff.mpr h
theorem Fast.pi (h : ∀ i, (e i).Fast w k) :
    (Codec.pi e).Fast w (Nat.card I * (k+1)) where
  len_le := by
    let := Fintype.ofFinite I
    rw [len_pi]
    calc
      _ ≤ ∑ _ : I, (k+1) := Finset.sum_le_sum fun i _ => (h i).len_le.trans (by omega)
      _ = _ := by simp [Nat.card_eq_fintype_card]
  test := by
    apply (Test.all (fun i => (h i).check_input (fun u j => u ⟨i,j⟩)
      (fun _ => .coord _))).congr
    intro u
    constructor
    · intro ha
      choose a he using ha
      exact ⟨a, funext (fun ⟨i,j⟩ => congrFun (he i) j)⟩
    · rintro ⟨a,rfl⟩ i
      exact ⟨a i,rfl⟩
end Pi
@[simp] theorem len_option : c.option.len = 1 + c.len := by
  change Nat.card (Unit ⊕ c.idx) = _
  simp [Nat.card_sum, len]
theorem Easy.some (h : c.Easy w S k x) : c.option.Easy w S k (fun s => some (x s)) := by
  rintro (_|i)
  · exact Bit.const true
  · exact h i
theorem Easy.isSome {z : σ → Option α} (h : c.option.Easy w S k z) :
    Bit w S k (fun s => (z s).isSome) := h (.inl ())
theorem Easy.of_some (h : c.option.Easy w S k (fun s => Option.some (x s))) :
    c.Easy w S k x := fun i => h (.inr i)
theorem Easy.get {z : σ → Option α} (h : c.option.Easy w S k z)
    (g : ∀ s, (z s).isSome) :
    c.Easy w S k (fun s => (z s).get (g s)) :=
  of_some (h.congr (by simp))
theorem Fast.option (h : c.Fast w k) : c.option.Fast w (3*k+1) where
  len_le := by
    rw [len_option]
    have := h.len_le
    omega
  test := by
    let v (u : c.option.idx → Bool) (i : c.idx) := u (.inr i)
    have hv : ∀ i, Bit w (coords c.option.idx) 0 (v · i) := fun _ => Bit.coord _
    have yes := h.check_input v hv
    have no := Test.all (fun i => (hv i).eq (.const (k:=0) false))
    have b := Bit.coord (I:=c.option.idx) (w:=w) (k:=0) (.inl ())
    refine ((b.test.ite yes no).congr ?_).mono ?_
    · intro u
      constructor
      · intro hu
        split at hu
        · obtain ⟨a,ha⟩ := hu
          refine ⟨some a, funext ?_⟩
          rintro (_|i)
          · exact (by symm; assumption : true = u (.inl ()))
          · exact congrFun ha i
        · rename_i h0
          refine ⟨none, funext ?_⟩
          rintro (_|i)
          · exact (Bool.eq_false_iff.mpr h0).symm
          · exact (hu i).symm
      · rintro ⟨(_|a),rfl⟩
        · rw [if_neg (by intro h0; cases h0)]
          exact fun _ => rfl
        · rw [if_pos (by rfl)]
          exact ⟨a,rfl⟩
    · have : Nat.card c.idx ≤ k := h.len_le
      omega
@[simp] theorem len_sum : (c.sum d).len = (1 + c.len) + (1 + d.len) := by
  change Nat.card ((Unit ⊕ c.idx) ⊕ (Unit ⊕ d.idx)) = (1 + c.len) + (1 + d.len)
  simp [len, Nat.card_sum]
theorem Easy.inl (h : c.Easy w S k x) :
    (c.sum d).Easy w S k (fun s => Sum.inl (x s)) :=
  h.some.prod (.const none : d.option.Easy ..)
theorem Easy.inr {z : σ → β} (h : d.Easy w S k z) :
    (c.sum d).Easy w S k (fun s => Sum.inr (z s)) :=
  (.const none : c.option.Easy w S k _).prod h.some
namespace Easy
variable {z : σ → α ⊕ β}
theorem getLeft? (h : (c.sum d).Easy w S k z) :
    c.option.Easy w S k (fun s => (z s).getLeft?) :=
  ((easy_restrict_iff.mp h).fst).congr (by intro s; cases z s <;> rfl)
theorem getRight? (h : (c.sum d).Easy w S k z) :
    d.option.Easy w S k (fun s => (z s).getRight?) :=
  ((easy_restrict_iff.mp h).snd).congr (by intro s; cases z s <;> rfl)
theorem isLeft (h : (c.sum d).Easy w S k z) :
    Bit w S k (fun s => (z s).isLeft) :=
  h.getLeft?.isSome.congr (by intro s; cases z s <;> rfl)
theorem isRight (h : (c.sum d).Easy w S k z) :
    Bit w S k (fun s => (z s).isRight) :=
  h.getRight?.isSome.congr (by intro s; cases z s <;> rfl)
theorem getLeft (h : (c.sum d).Easy w S k z) (g : ∀ s, (z s).isLeft) :
    c.Easy w S k (fun s => (z s).getLeft (g s)) :=
  of_some (h.getLeft?.congr (by simp))
theorem getRight (h : (c.sum d).Easy w S k z) (g : ∀ s, (z s).isRight) :
    d.Easy w S k (fun s => (z s).getRight (g s)) :=
  of_some (h.getRight?.congr (by simp))
end Easy
theorem Fast.sum (h : c.Fast w k) (g : d.Fast w l) :
    (c.sum d).Fast w (3*(k+l)+5) := by
  refine ((h.option.prod g.option).restrict (l:=1) ?_).mono (by omega)
  have hd := Easy.id (w:=w) (k:=0) (c.option.prod d.option)
  refine ((hd.fst.isSome.map₂ hd.snd.isSome (· != ·)).test).congr ?_
  rintro ⟨(_|a),(_|b)⟩
  · exact iff_of_false (by intro h'; cases h') (by rintro ⟨(_|_),he⟩ <;> cases he)
  · exact iff_of_true rfl ⟨.inr b,rfl⟩
  · exact iff_of_true rfl ⟨.inl a,rfl⟩
  · exact iff_of_false (by intro h'; cases h') (by rintro ⟨(_|_),he⟩ <;> cases he)
end Codec
section Lookup
variable [Finite I] {c : Codec I} {i : σ → I}
theorem Bit.lookup {a : I → σ → Bool}
    (hi : c.Easy w S k i) (h : ∀ j, Bit w S l (a j)) :
    Bit w S (Nat.card I * (c.len*(k+2)+l+2)) (fun s => a (i s) s) :=
  cover hi.eq_const (fun s => ⟨_, rfl⟩)
    (fun j => ((h j).pull Subtype.val).congr (fun s => by rw [s.property]))
theorem Test.lookup {p : I → σ → Prop}
    (hi : c.Easy w S k i) (h : ∀ j, Test w S l (p j)) :
    Test w S (Nat.card I * (c.len*(k+2)+l+2)) (fun s => p (i s) s) :=
  Bit.lookup hi h
theorem Digits.lookup {a : I → σ → ℤ}
    (hi : c.Easy w S k i) (h : ∀ j, Digits w S l (a j)) :
    Digits w S (Nat.card I * (c.len*(k+2)+l+2)) (fun s => a (i s) s) :=
  fun n => Bit.lookup hi (fun j => h j n)
theorem Codec.Easy.lookup {d : Codec α} {a : I → σ → α}
    (hi : c.Easy w S k i) (h : ∀ j, d.Easy w S l (a j)) :
    d.Easy w S (Nat.card I * (c.len*(k+2)+l+2)) (fun s => a (i s) s) :=
  fun n => Bit.lookup hi (fun j => h j n)
end Lookup
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLArithmetic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}
 {n : ℕ}
public def lowBits (n : ℕ) (x : σ → ℤ) : Signals σ :=
  Set.range (fun i : Fin n => fun s => (x s).testBit i)
public def Low (w : ℕ) (S : Signals σ) (k n : ℕ) (x : σ → ℤ) : Prop :=
  Makes w S k (lowBits n x)
namespace Low
variable {x y : σ → ℤ}
theorem mono (h : Low w S k n x) (hk : k ≤ l) : Low w S l n x :=
  Makes.mono h hk
theorem more (h : Low w S k n x) {D : Signals σ} (hs : S ⊆ D) : Low w D k n x :=
  Makes.more h hs
theorem after (h : Low w S k n x) {T : Signals σ} (g : Makes w T l S) :
    Low w T (l+k) n x :=
  Makes.trans g h
theorem congr (h : Low w S k n x) (he : ∀ s, x s = y s) : Low w S k n y :=
  (funext he : x = y) ▸ h
theorem empty : Low w S k 0 x :=
  Makes.stop (by rintro _ ⟨i,_⟩; exact i.elim0)
theorem input (hx : lowBits n x ⊆ S) : Low w S k n x :=
  Makes.stop (hx.trans Set.subset_union_left)
theorem const (a : ℤ) : Low w S k n (fun _ => a) :=
  Makes.stop (by rintro _ ⟨i,rfl⟩; exact .inr ⟨_,rfl⟩)
theorem cut (h : Low w S k n x) (hle : m ≤ n) : Low w S k m x :=
  Makes.sub h (by rintro _ ⟨i,rfl⟩; exact ⟨i.castLE hle,rfl⟩)
theorem bit (h : Low w S k n x) {i : ℕ} (hi : i < n) :
    Bit w S k (fun s => (x s).testBit i) :=
  Makes.bit h ⟨⟨i,hi⟩,rfl⟩
theorem of_bit (h : ∀ i < n, Bit w S k (fun s => (x s).testBit i)) :
    Low w S (n*k) n x := by
  simpa [Low, lowBits] using Makes.range (fun i : Fin n => h i i.isLt)
theorem cons {a : σ → Bool} (ha : Bit w S l a) (h : Low w S k n x) :
    Low w S (l+k) (n+1) (fun s => Int.bit (a s) (x s)) := by
  apply Makes.sub (Makes.union ha h)
  rintro _ ⟨⟨(_ | i),hi⟩,rfl⟩
  · left; exact Set.mem_singleton_iff.mpr (funext (fun s => Int.testBit_bit_zero ..))
  · right; exact ⟨⟨i,Nat.lt_of_succ_lt_succ hi⟩, funext (fun s => (Int.testBit_bit_succ ..).symm)⟩
theorem bodd (h : Low w S k (n+1) x) :
    Bit w S k (fun s => (x s).bodd) :=
  (h.bit (Nat.zero_lt_succ _)).congr (fun s => by
    simpa only [Int.bit_decomp] using Int.testBit_bit_zero (x s).bodd (x s).div2)
theorem div2 (h : Low w S k (n+1) x) :
    Low w S k n (fun s => (x s).div2) := by
  apply Makes.sub h
  rintro _ ⟨i,rfl⟩
  exact ⟨i.succ, funext (fun s => by
    simpa only [Fin.val_succ, Int.bit_decomp] using Int.testBit_bit_succ i (x s).bodd (x s).div2)⟩
theorem mask {a : σ → Bool} (h : Low w S k n x) (ha : Bit w S l a) :
    Low w S (k+l+n) n (fun s => if a s then x s else 0) := by
  let T := lowBits n x ∪ {a}
  have h' : Low w T 0 n x := input Set.subset_union_left
  have ha' : Bit w T 0 a := .input (.inr (Set.mem_singleton _))
  apply after _ (Makes.union h ha)
  simpa only [Nat.mul_one, Nat.zero_add] using
    of_bit (x:=fun s => if a s then x s else 0) (fun i hi =>
      (Bit.ite ha'.test (h'.bit hi) (.const (k:=0) (Int.testBit 0 i))).congr
        (by intro s; cases a s <;> rfl))
private def carry (a b c : Bool) : Bool := (a && b) || ((a || b) && c)
private def parity (a b c : Bool) : Bool := xor (xor a b) c
private theorem ripple (u v : ℤ) (c : Bool) :
    Int.bit (parity u.bodd v.bodd c)
      (u.div2 + v.div2 + (carry u.bodd v.bodd c).toNat)
    = u + v + c.toNat := by
  have h := Int.bodd_add_div2 u
  have g := Int.bodd_add_div2 v
  cases hu : u.bodd <;> cases hv : v.bodd <;> cases c <;>
    simp [hu, hv, Int.bit_val, parity, carry] at * <;> omega
theorem add_carry (h : Low w S k n x) (g : Low w S l n y)
    {a : σ → Bool} (ha : Bit w S m a) :
    Low w S (k+l+m+2*n) n (fun s => x s + y s + (a s).toNat) := by
  induction n generalizing S k l m x y a with
  | zero => exact empty
  | succ n ih =>
    let T := lowBits (n+1) x ∪ lowBits (n+1) y ∪ {a}
    have h' : Low w T 0 (n+1) x :=
      input (Set.subset_union_left.trans Set.subset_union_left)
    have g' : Low w T 0 (n+1) y :=
      input (Set.subset_union_right.trans Set.subset_union_left)
    have ha' : Bit w T 0 a := .input (.inr (Set.mem_singleton _))
    apply after _ ((Makes.union h g).union ha)
    exact ((cons (h'.bodd.map₃ g'.bodd ha' parity)
      (ih h'.div2 g'.div2 (h'.bodd.map₃ g'.bodd ha' carry))).congr
        (fun _ => ripple ..)).mono (by omega)
theorem add (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+2*n) n (fun s => x s + y s) := by
  simpa using h.add_carry g (.const (k:=0) false)
theorem lnot (h : Low w S k n x) :
    Low w S (k+n) n (fun s => (x s).lnot) := by
  have h' : Low w (lowBits n x) 0 n x := input Set.Subset.rfl
  apply after _ h
  exact (of_bit (fun _ hi => (h'.bit hi).not.congr
    (fun _ => (Int.testBit_lnot ..).symm))).mono (by omega)
theorem sub (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+3*n) n (fun s => x s - y s) :=
  ((h.add_carry g.lnot (.const (k:=0) true)).congr
    (by intro s; cases y s <;> simp [Int.lnot] <;> omega)).mono (by omega)
private theorem partial_mul (u v : ℤ) :
    Int.bit false (u * v.div2) + (if v.bodd then u else 0) = u * v := by
  conv => rhs; rw [← Int.bodd_add_div2 v, mul_add, mul_left_comm u 2]
  cases v.bodd <;> simp [Int.bit_val, add_comm]
theorem mul (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+3*n*n) n (fun s => x s * y s) := by
  induction n generalizing S k l y with
  | zero => exact empty
  | succ n ih =>
    let T := lowBits (n+1) x ∪ lowBits (n+1) y
    have h' : Low w T 0 (n+1) x := input Set.subset_union_left
    have g' : Low w T 0 (n+1) y := input Set.subset_union_right
    apply after _ (Makes.union h g)
    exact (((cons (.const (k:=0) false) (ih (h'.cut (by omega)) g'.div2)).add
      (h'.mask g'.bodd)).congr (fun _ => partial_mul ..)).mono (by
        rw [Nat.mul_succ _ n, Nat.mul_succ, Nat.mul_succ, Nat.add_mul]
        omega)
theorem sum (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Low w S k n (z i)) :
    Low w S (t.card * (k + 2*n)) n (fun s => ∑ i ∈ t, z i s) := by
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    rw [Nat.succ_mul]
    exact ((h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))).mono (by omega)
theorem prod (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Low w S k n (z i)) :
    Low w S (t.card * (k + 3*n*n)) n (fun s => ∏ i ∈ t, z i s) := by
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const 1
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    rw [Nat.succ_mul]
    exact ((h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))).mono (by omega)
end Low
namespace Digits
variable {x y : σ → ℤ}
theorem low (h : Digits w S k x) (n : ℕ) : Low w S (n*k) n x :=
  .of_bit (fun i _ => h i)
theorem of_small (h : ∀ i < n+2, Bit w S k (fun s => (x s).testBit i))
    (hx : ∀ s, (x s).natAbs ≤ 2^n) : Digits w S k x := by
  intro i
  by_cases hi : i < n+2
  · exact h i hi
  apply (h (n+1) (by omega)).congr
  intro s
  rw [testBit_hi (hx s) (by omega), testBit_hi (hx s) (by omega)]
theorem of_low (h : Low w S k (n+2) x) (hx : ∀ s, (x s).natAbs ≤ 2^n) :
    Digits w S k x :=
  of_small (fun _ => h.bit) hx
theorem add (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (bd : ∀ s, (x s + y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+2)) (fun s => x s + y s) := by
  rw [Nat.mul_add, Nat.mul_add _ k l, Nat.mul_comm (n+2) (2)]
  exact of_low ((h.low _).add (g.low _)) bd
theorem sub (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (bd : ∀ s, (x s - y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+3)) (fun s => x s - y s) := by
  rw [Nat.mul_add, Nat.mul_add _ k l, Nat.mul_comm (n+2) (3)]
  exact of_low ((h.low _).sub (g.low _)) bd
theorem mul (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (bd : ∀ s, (x s * y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+3*(n+2))) (fun s => x s * y s) := by
  rw [Nat.mul_add, Nat.mul_add _ k l, Nat.mul_comm (n+2) (3*(n+2))]
  exact of_low ((h.low _).mul (g.low _)) bd
theorem neg (h : Digits w S k x) (n : ℕ) (bd : ∀ s, (x s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+3)) (fun s => -x s) := by
  simpa using (const (k:=0) 0).sub h n (fun s => by simpa using bd s)
theorem sign_test (h : Digits w S k x) (n : ℕ) (hx : ∀ s, (x s).natAbs ≤ 2^n) :
    Test w S k (fun s => x s < 0) :=
  (h (n+1)).test.congr (fun s => by rw [testBit_hi (hx s) (by omega)]; simp)
theorem lt (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)) (fun s => x s < y s) := by
  have bd (s) : (x s - y s).natAbs ≤ 2^(n+1) :=
    (Int.natAbs_sub_le ..).trans ((Nat.add_le_add (hx s) (hy s)).trans (by rw [pow_succ]; omega))
  exact ((h.sub g _ bd).sign_test _ bd).congr (fun _ => sub_neg)
theorem le (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)+1) (fun s => x s ≤ y s) := by
  rw [Nat.add_comm k l]
  exact (g.lt h n hy hx).not.congr (fun _ => not_lt)
theorem sum (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Digits w S k (z i)) (n : ℕ)
    (bd : ∀ s, (∑ i ∈ t, z i s).natAbs ≤ 2^n) :
    Digits w S (t.card * ((n+2)*(k+2))) (fun s => ∑ i ∈ t, z i s) := by
  rw [Nat.mul_add (n+2) k, Nat.mul_comm (n+2) (2)]
  exact of_low (.sum t (fun i hi => (h i hi).low _)) bd
theorem prod (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Digits w S k (z i)) (n : ℕ)
    (bd : ∀ s, (∏ i ∈ t, z i s).natAbs ≤ 2^n) :
    Digits w S (t.card * ((n+2)*(k+3*(n+2)))) (fun s => ∏ i ∈ t, z i s) := by
  rw [Nat.mul_add (n+2) k, Nat.mul_comm (n+2) (3*(n+2))]
  exact of_low (.prod t (fun i hi => (h i hi).low _)) bd
theorem prod_sign (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Digits w S k (z i))
    (bd : ∀ i ∈ t, ∀ s, (z i s).natAbs ≤ 1) :
    Digits w S (t.card * (2*(k+6))) (fun s => ∏ i ∈ t, z i s) := by
  apply prod t h 0
  clear h
  intro s
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Int.natAbs_mul]
    exact Nat.mul_le_mul (bd i (by simp) s)
      (ih (fun j hj => bd j (by simp [hj])))
end Digits
namespace Codec
@[simp] theorem len_signed (n : ℕ) : (signed n).len = n+2 := by
  change Nat.card (Fin _) = _
  simp
theorem easy_signed_iff {x : σ → Signed n} :
    (signed n).Easy w S k x ↔ Digits w S k (fun s => (x s).val) :=
  ⟨fun h => Digits.of_small (fun i hi => h ⟨i,hi⟩) (fun s => (x s).property),
   fun h i => h i.val⟩
theorem Easy.signed_val {x : σ → Signed n} (h : (signed n).Easy w S k x) :
    Digits w S k (fun s => (x s).val) := easy_signed_iff.mp h
end Codec
theorem Digits.signed {x : σ → ℤ} (h : Digits w S k x) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) :
    (Codec.signed n).Easy w S k (fun s => ⟨x s,hx s⟩) := Codec.easy_signed_iff.mpr h
theorem Digits.eq {x y : σ → ℤ} (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+2)*(k+l+2)) (fun s => x s = y s) := by
  simpa using (h.signed n hx).eq (g.signed n hy)
public def NDigits (w : ℕ) (S : Signals σ) (k : ℕ) (x : σ → ℕ) : Prop :=
  Digits w S k (fun s => x s)
namespace NDigits
variable {x y : σ → ℕ}
theorem cast (h : NDigits w S k x) : Digits w S k (fun s => x s) := h
theorem testBit (h : NDigits w S k x) (i : ℕ) : Bit w S k (fun s => (x s).testBit i) := h i
theorem mono (h : NDigits w S k x) (hk : k ≤ l) : NDigits w S l x := h.cast.mono hk
theorem widen (h : NDigits w S k x) {w' : ℕ} (hw : w ≤ w') :
    NDigits w' S k x := h.cast.widen hw
theorem more (h : NDigits w S k x) {D : Signals σ} (hs : S ⊆ D) :
    NDigits w D k x := h.cast.more hs
theorem const (a : ℕ) : NDigits w S k (fun _ => a) := Digits.const _
theorem congr (h : NDigits w S k x) (he : ∀ s, x s = y s) : NDigits w S k y :=
  (funext he : x = y) ▸ h
theorem after (h : NDigits w S k x) {T : Signals σ} (g : Makes w T l S) :
    NDigits w T (l+k) x := h.cast.after g
theorem pull (h : NDigits w S k x) (f : τ → σ) :
    NDigits w (S.pull f) k (fun t => x (f t)) := h.cast.pull f
theorem comp {c : Codec α} {z : α → ℕ} {a : σ → α} (h : NDigits w c.src k z)
    (g : c.Easy w S l a) :
    NDigits w S (c.len*l+k) (fun s => z (a s)) := h.cast.comp g
theorem ite {P : σ → Prop} [DecidablePred P] (h : Test w S k P)
    (g : NDigits w S l x) (i : NDigits w S m y) :
    NDigits w S (k+l+m+1) (fun s => if P s then x s else y s) :=
  (Digits.ite h g.cast i.cast).congr (fun s => by by_cases hs : P s <;> simp [hs])
theorem by_cases {P : σ → Prop}
    (h : Test w S k P)
    (yes : NDigits w (S.pull Subtype.val) l (fun s : {s // P s} => x s.val))
    (no : NDigits w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => x s.val)) :
    NDigits w S (k+l+m+1) x :=
  Digits.by_cases h yes no
theorem cover [Finite I] {P : I → σ → Prop}
    (h : ∀ i, Test w S k (P i)) (hall : ∀ s, ∃ i, P i s)
    (g : ∀ i, NDigits w (S.pull Subtype.val) l (fun s : {s // P i s} => x s.val)) :
    NDigits w S (Nat.card I * (k+l+2)) x :=
  Digits.cover h hall g
theorem lookup [Finite I] {c : Codec I} {i : σ → I} {a : I → σ → ℕ}
    (hi : c.Easy w S k i) (h : ∀ j, NDigits w S l (a j)) :
    NDigits w S (Nat.card I * (c.len*(k+2)+l+2)) (fun s => a (i s) s) :=
  Digits.lookup hi (fun j => (h j).cast)
theorem add (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (bd : ∀ s, x s + y s ≤ 2^n) :
    NDigits w S ((n+2)*(k+l+2)) (fun s => x s + y s) := by
  simp only [NDigits, Nat.cast_add]
  apply h.cast.add g.cast n
  intro s
  rw [← Nat.cast_add, Int.natAbs_natCast]
  exact bd s
theorem mul (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (bd : ∀ s, x s * y s ≤ 2^n) :
    NDigits w S ((n+2)*(k+l+3*(n+2))) (fun s => x s * y s) := by
  simp only [NDigits, Nat.cast_mul]
  apply h.cast.mul g.cast n
  intro s
  rw [← Nat.cast_mul, Int.natAbs_natCast]
  exact bd s
theorem sum (t : Finset I) {z : I → σ → ℕ} (h : ∀ i ∈ t, NDigits w S k (z i)) (n : ℕ)
    (bd : ∀ s, (∑ i ∈ t, z i s) ≤ 2^n) :
    NDigits w S (t.card * ((n+2)*(k+2))) (fun s => ∑ i ∈ t, z i s) := by
  simp only [NDigits, Nat.cast_sum]
  apply Digits.sum t (fun i hi => (h i hi).cast) n
  intro s
  rw [← Nat.cast_sum, Int.natAbs_natCast]
  exact bd s
theorem prod (t : Finset I) {z : I → σ → ℕ} (h : ∀ i ∈ t, NDigits w S k (z i)) (n : ℕ)
    (bd : ∀ s, (∏ i ∈ t, z i s) ≤ 2^n) :
    NDigits w S (t.card * ((n+2)*(k+3*(n+2)))) (fun s => ∏ i ∈ t, z i s) := by
  simp only [NDigits, Nat.cast_prod]
  apply Digits.prod t (fun i hi => (h i hi).cast) n
  intro s
  rw [← Nat.cast_prod, Int.natAbs_natCast]
  exact bd s
theorem lt (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)) (fun s => x s < y s) := by
  simpa using h.cast.lt g.cast n (by simpa) (by simpa)
theorem le (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)+1) (fun s => x s ≤ y s) := by
  simpa using h.cast.le g.cast n (by simpa) (by simpa)
theorem eq (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+2)*(k+l+2)) (fun s => x s = y s) := by
  simpa using h.cast.eq g.cast n (by simpa) (by simpa)
end NDigits
theorem Codec.Easy.gate_ndigits {c : Codec α} {x : σ → α}
    (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (f : α → ℕ) :
    NDigits w S (c.len*k+1) (fun s => f (x s)) :=
  h.gate_digits hw (fun a => f a)
theorem Digits.toNat {x : σ → ℤ} (h : Digits w S k x) (n : ℕ)
    (bd : ∀ s, (x s).natAbs ≤ 2^n) :
    NDigits w S (k+k+1) (fun s => (x s).toNat) :=
  (Digits.ite (h.sign_test n bd) (.const (k:=0) 0) h).congr
    (by intro s; dsimp only; split <;> omega)
theorem Digits.natAbs {x : σ → ℤ} (h : Digits w S k x) (n : ℕ)
    (bd : ∀ s, (x s).natAbs ≤ 2^n) :
    NDigits w S (k+(n+2)*(k+3)+k+1) (fun s => (x s).natAbs) :=
  (Digits.ite (h.sign_test n bd) (h.neg n bd) h).congr
    (by intro s; dsimp only; split <;> omega)
theorem NDigits.sub {x y : σ → ℕ} (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    NDigits w S (2*((n+2)*(k+l+3))+1) (fun s => x s - y s) := by
  have bd (s) : ((x s : ℤ) - y s).natAbs ≤ 2^n := by
    have := hx s
    have := hy s
    omega
  rw [two_mul]
  exact ((h.cast.sub g.cast n bd).toNat n bd).congr (by intro; omega)
namespace Codec
@[simp] theorem len_fin (m : ℕ) : (fin m).len = Nat.clog 2 m := by
  change Nat.card (Fin _) = _
  simp
@[simp] theorem len_tiny (α : Type) [Finite α] : (tiny α).len = Nat.clog 2 (Nat.card α) :=
  len_fin _
theorem easy_fin_iff {x : σ → Fin m} :
    (fin m).Easy w S k x ↔ NDigits w S k (fun s => (x s).val) := by
  refine ⟨fun h i => ?_, fun h i => h i.val⟩
  cases lt_or_ge i (Nat.clog 2 m) with
  | inl hi => exact h ⟨i,hi⟩
  | inr hi => exact (Bit.const false).congr (fun s => (finBit_hi (x s) hi).symm)
theorem Easy.fin_val {x : σ → Fin m} (h : (fin m).Easy w S k x) :
    NDigits w S k (fun s => (x s).val) := easy_fin_iff.mp h
end Codec
theorem NDigits.fin {x : σ → ℕ} (h : NDigits w S k x) (m : ℕ) (hx : ∀ s, x s < m) :
    (Codec.fin m).Easy w S k (fun s => ⟨x s,hx s⟩) := Codec.easy_fin_iff.mpr h
theorem testBit_ofBits_fin (u : Fin n → Bool) (i : Fin n) :
    (Nat.ofBits u).testBit i = u i := by
  simp [i.isLt]
theorem NDigits.ofBits_iff {a : σ → Fin n → Bool} :
    NDigits w S k (fun s => Nat.ofBits (a s)) ↔
    ∀ i, Bit w S k (a · i) := by
  refine ⟨fun h i => (h.testBit i.val).congr (fun _ => testBit_ofBits_fin ..), fun h i => ?_⟩
  change Bit w S k (fun s => (Nat.ofBits (a s)).testBit i)
  simp only [Nat.testBit_ofBits]
  by_cases hi : i < n
  · simpa [hi] using h ⟨i,hi⟩
  · simpa [hi] using (Bit.const false : Bit w S k _)
namespace Codec
theorem ofBits_fin_val (x : Fin m) :
    Nat.ofBits (n:=Nat.clog 2 m) ((fin m).val x) = x.val :=
  (Nat.ofBits_testBit ..).trans
    (Nat.mod_eq_of_lt (x.isLt.trans_le (Nat.le_pow_clog (by decide) m)))
theorem range_fin (u : Fin (Nat.clog 2 m) → Bool) :
    u ∈ Set.range (fin m).val ↔ Nat.ofBits u < m :=
  ⟨by rintro ⟨x,rfl⟩; rw [ofBits_fin_val]; exact x.isLt,
    fun h => ⟨⟨_,h⟩,funext (testBit_ofBits_fin u)⟩⟩
theorem fast_fin (m : ℕ) : (fin m).Fast w ((Nat.clog 2 m + 3)*3) where
  len_le := by rw [len_fin]; omega
  test := by
    have hu : NDigits w (coords (Fin (Nat.clog 2 m))) 0 Nat.ofBits :=
      NDigits.ofBits_iff.mpr (fun i => .coord i)
    exact (hu.lt (.const (k:=0) m) (Nat.clog 2 m)
      (fun u => (Nat.ofBits_lt_two_pow u).le)
      (fun _ => Nat.le_pow_clog (by decide) m)).congr (fun u => (range_fin u).symm)
theorem fast_tiny (α : Type) [Finite α] :
    (tiny α).Fast w ((Nat.clog 2 (Nat.card α) + 3)*3) :=
  (fast_fin _).equiv _
theorem Easy.fin_lt {x y : σ → Fin m} (h : (fin m).Easy w S k x)
    (g : (fin m).Easy w S l y) :
    Test w S ((Nat.clog 2 m+3)*(k+l+3)) (fun s => x s < y s) :=
  h.fin_val.lt g.fin_val _
    (fun s => (x s).isLt.le.trans (Nat.le_pow_clog (by decide) m))
    (fun s => (y s).isLt.le.trans (Nat.le_pow_clog (by decide) m))
theorem Easy.fin_le {x y : σ → Fin m} (h : (fin m).Easy w S k x)
    (g : (fin m).Easy w S l y) :
    Test w S ((Nat.clog 2 m+3)*(k+l+3)+1) (fun s => x s ≤ y s) :=
  h.fin_val.le g.fin_val _
    (fun s => (x s).isLt.le.trans (Nat.le_pow_clog (by decide) m))
    (fun s => (y s).isLt.le.trans (Nat.le_pow_clog (by decide) m))
theorem range_signed (u : Fin (n+2) → Bool) :
    u ∈ Set.range (signed n).val ↔
      Nat.ofBits u ≤ 2^n ∨ Nat.ofBits (fun i => !(u i)) < 2^n := by
  have h : (2:ℕ)^n < 2^(n+2) := Nat.pow_lt_pow_right (by decide) (by omega)
  constructor
  · rintro ⟨⟨(a|a),ha⟩,rfl⟩
    · left
      change Nat.ofBits (fun i : Fin (n+2) => a.testBit i) ≤ _
      rw [Nat.ofBits_testBit, Nat.mod_eq_of_lt ((show a ≤ 2^n from ha).trans_lt h)]
      exact ha
    · right
      have ha' : a < 2^n := ha
      change Nat.ofBits (fun i : Fin (n+2) => !!(a.testBit i)) < _
      simp only [Bool.not_not, Nat.ofBits_testBit, Nat.mod_eq_of_lt (ha'.trans h)]
      exact ha'
  · rintro (hu|hu)
    · exact ⟨⟨Nat.ofBits u,hu⟩,funext (testBit_ofBits_fin u)⟩
    · refine ⟨⟨.negSucc (Nat.ofBits (fun i => !(u i))),hu⟩, funext ?_⟩
      intro (i : Fin (n+2))
      change (!(Nat.ofBits (fun j => !(u j))).testBit i) = u i
      rw [testBit_ofBits_fin, Bool.not_not]
theorem fast_signed (n : ℕ) : (signed n).Fast w (7*n+37) where
  len_le := by rw [len_signed]; omega
  test := by
    have hu : NDigits w (coords (Fin (n+2))) 0 Nat.ofBits :=
      NDigits.ofBits_iff.mpr (fun i => .coord i)
    have hv : NDigits w (coords (Fin (n+2))) 1 (fun u => Nat.ofBits (fun i => !(u i))) :=
      NDigits.ofBits_iff.mpr (fun i => (Bit.coord (k:=0) i).not)
    have h : (2:ℕ)^n ≤ 2^(n+2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hy := hu.le (.const (k:=0) (2^n)) (n+2)
      (fun _ => (Nat.ofBits_lt_two_pow _).le) (fun _ => h)
    have hn := hv.lt (.const (k:=0) (2^n)) (n+2)
      (fun _ => (Nat.ofBits_lt_two_pow _).le) (fun _ => h)
    exact ((hy.or hn).congr (fun u => (range_signed u).symm)).mono (by omega)
variable (c : Codec α)
public def pos : c.idx ≃ Fin c.len := Finite.equivFin _
public def encNat : α ↪ Fin (2^c.len) where
  toFun a := ⟨Nat.ofBits (fun i => c.val a (c.pos.symm i)), Nat.ofBits_lt_two_pow _⟩
  inj' a b e := by
    apply c.inj
    funext i
    have h :
        Nat.ofBits (fun i => c.val a (c.pos.symm i)) =
        Nat.ofBits (fun i => c.val b (c.pos.symm i)) := congrArg Fin.val e
    have h' := congrArg (Nat.testBit · (c.pos i)) h
    simpa only [testBit_ofBits_fin, Equiv.symm_apply_apply] using h'
public def embedFin (hm : 2^c.len ≤ m) : α ↪ Fin m :=
  c.encNat.trans (Fin.castLEEmb hm)
theorem testBit_encNat (a : α) (i : c.idx) :
    (c.encNat a).val.testBit (c.pos i) = c.val a i := by
  change (Nat.ofBits (fun j => c.val a (c.pos.symm j))).testBit _ = _
  rw [testBit_ofBits_fin, Equiv.symm_apply_apply]
theorem range_embedFin (hm : 2^c.len ≤ m) (j : Fin m) :
    j ∈ Set.range (c.embedFin hm) ↔
      j.val < 2^c.len ∧ (fun i => j.val.testBit (c.pos i)) ∈ Set.range c.val := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨(c.encNat a).isLt,a,funext (fun i => (c.testBit_encNat a i).symm)⟩
  · rintro ⟨hj,a,ha⟩
    refine ⟨a, Fin.ext ?_⟩
    change Nat.ofBits (fun i => c.val a (c.pos.symm i)) = j.val
    simp only [ha, Equiv.apply_symm_apply, Nat.ofBits_testBit, Nat.mod_eq_of_lt hj]
public abbrev order : LinearOrder α := LinearOrder.lift' c.encNat c.encNat.injective
variable {c} {x y : σ → α}
theorem easy_encNat_iff :
    (fin (2^c.len)).Easy w S k (fun s => c.encNat (x s)) ↔ c.Easy w S k x := by
  rw [easy_fin_iff]
  constructor
  · intro h i
    exact (h.testBit (c.pos i)).congr (fun _ => c.testBit_encNat ..)
  · intro h
    exact NDigits.ofBits_iff.mpr (fun i => h (c.pos.symm i))
theorem Easy.encNat (h : c.Easy w S k x) :
    (fin (2^c.len)).Easy w S k (fun s => c.encNat (x s)) := easy_encNat_iff.mpr h
theorem easy_embedFin_iff (hm : 2^c.len ≤ m) :
    (fin m).Easy w S k (fun s => c.embedFin hm (x s)) ↔ c.Easy w S k x := by
  rw [easy_fin_iff]
  exact (easy_fin_iff (x:=fun s => c.encNat (x s))).symm.trans easy_encNat_iff
theorem Easy.embedFin (h : c.Easy w S k x) (hm : 2^c.len ≤ m) :
    (fin m).Easy w S k (fun s => c.embedFin hm (x s)) := (easy_embedFin_iff hm).mpr h
theorem Easy.order_lt (h : c.Easy w S k x) (g : c.Easy w S l y) :
    Test w S ((c.len+3)*(k+l+3)) (fun s => c.order.lt (x s) (y s)) :=
  h.encNat.fin_val.lt g.encNat.fin_val _
    (fun _ => (c.encNat _).isLt.le) (fun _ => (c.encNat _).isLt.le)
theorem Easy.order_le (h : c.Easy w S k x) (g : c.Easy w S l y) :
    Test w S ((c.len+3)*(k+l+3)+1) (fun s => c.order.le (x s) (y s)) :=
  h.encNat.fin_val.le g.encNat.fin_val _
    (fun _ => (c.encNat _).isLt.le) (fun _ => (c.encNat _).isLt.le)
theorem Fast.range_embedFin (h : c.Fast w k) (hm : 2^c.len ≤ m) :
    Test w (fin m).src ((Nat.clog 2 m + 3) * 3 + k + 1)
      (fun j => j ∈ Set.range (c.embedFin hm)) := by
  have he := (Easy.id (w:=w) (k:=0) (fin m)).fin_val
  have hm' := Nat.le_pow_clog (b:=2) (by decide) m
  have hlt := he.lt (.const (k:=0) (2^c.len)) (Nat.clog 2 m)
    (fun j => j.isLt.le.trans hm') (fun _ => hm.trans hm')
  have hr := h.check_input (fun (j : Fin m) i => j.val.testBit (c.pos i))
    (fun i => he.testBit (c.pos i))
  exact (hlt.and hr).congr (fun j => (c.range_embedFin hm j).symm)
end Codec
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLRealize ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}
variable {J : Type}
namespace WirePlan
public abbrev Ref (I : Type) (k : ℕ) := Bool ⊕ I ⊕ Fin k
public def read (u : I → Bool) (t : Fin k → Bool) : Ref I k → Bool :=
  Sum.elim id (Sum.elim u t)
end WirePlan
open WirePlan (Ref read)
public structure WirePlan (I J : Type) (w k : ℕ) where
  arg : Fin k → Fin (max 4 w) → Ref I k
  op : Fin k → (Fin (max 4 w) → Bool) → Bool
  out : J → Ref I k
  trace : (I → Bool) → Fin k → Bool
  trace_iff (u : I → Bool) (t : Fin k → Bool) :
    t = trace u ↔ ∀ i, t i = op i (fun j => read u t (arg i j))
namespace WirePlan
public def eval (P : WirePlan I J w k) (u : I → Bool) (j : J) : Bool :=
  read u (P.trace u) (P.out j)
private def fromIn (k : ℕ) : Bool ⊕ I → Ref I k := Sum.map id Sum.inl
private theorem read_fromIn (u : I → Bool) (t : Fin k → Bool) (a : Bool ⊕ I) :
    read u t (fromIn k a) = Sum.elim id u a := by cases a <;> rfl
private theorem blank (w k : ℕ) (outs : J → Bool ⊕ I) :
    ∃ P : WirePlan I J w k, ∀ u j, P.eval u j = Sum.elim id u (outs j) :=
  ⟨{ arg := fun _ _ => .inl false
     op := fun _ _ => false
     out := fun j => fromIn k (outs j)
     trace := fun _ _ => false
     trace_iff := fun _ _ => funext_iff }, fun _ _ => read_fromIn ..⟩
private def extend (b : Bool) (u : I → Bool) : Option I → Bool :=
  (·.elim b u)
private def shift : Ref (Option I) k → Ref I (k+1)
  | .inl b => .inl b
  | .inr (.inl none) => .inr (.inr 0)
  | .inr (.inl (some i)) => .inr (.inl i)
  | .inr (.inr g) => .inr (.inr g.succ)
private theorem read_shift (u : I → Bool) (t : Fin (k+1) → Bool) (a : Ref (Option I) k) :
    read u t (shift a) = read (extend (t 0) u) (Fin.tail t) a := by
  rcases a with (_|((_|_)|_)) <;> rfl
private theorem cons (A : Fin (max 4 w) → Bool ⊕ I)
    (f : (Fin (max 4 w) → Bool) → Bool)
    (P : WirePlan (Option I) J w k) :
    ∃ Q : WirePlan I J w (k+1), ∀ u,
      Q.eval u = P.eval (extend (f (fun i => Sum.elim id u (A i))) u) := by
  let b (u : I → Bool) := f (fun i => Sum.elim id u (A i))
  let v (u : I → Bool) := extend (b u) u
  let tr (u : I → Bool) : Fin (k+1) → Bool := Fin.cons (b u) (P.trace (v u))
  refine ⟨{ arg := Fin.cons (fun i => fromIn _ (A i)) (fun g i => shift (P.arg g i))
            op := Fin.cons f P.op
            out := fun j => shift (P.out j)
            trace := tr
            trace_iff := ?_ }, ?_⟩
  swap
  · intro u
    funext j
    change read u (tr u) (shift (P.out j)) = read (v u) (P.trace (v u)) (P.out j)
    simp [tr, read_shift, v]
  · intro u t
    rw [Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, read_fromIn, read_shift]
    change t = tr u ↔ t 0 = b u ∧ ∀ i, Fin.tail t i = _
    rw [← P.trace_iff]
    constructor
    · rintro rfl
      simp [tr, v]
    · rintro ⟨h0,h⟩
      calc
        _ = Fin.cons (t 0) (Fin.tail t) := (Fin.cons_self_tail t).symm
        _ = _ := by rw [h,h0]
private theorem from_available {x : σ → I → Bool} {a : σ → Bool}
    (hs : S ⊆ Set.range (fun i s => x s i)) (ha : a ∈ available S) :
    ∃ r, ∀ s, Sum.elim id (x s) r = a s := by
  rcases ha with (ha|⟨b,rfl⟩)
  · obtain ⟨i,rfl⟩ := hs ha
    exact ⟨.inr i, fun _ => rfl⟩
  · exact ⟨.inl b, fun _ => rfl⟩
end WirePlan
open WirePlan in
theorem Makes.realize_from {D : Signals σ} (h : Makes w S k D)
    (x : σ → I → Bool) (hx : S ⊆ Set.range (fun i s => x s i))
    (y : σ → J → Bool) (hy : ∀ j, (y · j) ∈ D) :
    ∃ P : WirePlan I J w k, ∀ s, P.eval (x s) = y s := by
  induction h generalizing I with
  | @stop _ k _ hd =>
    choose r hr using fun j => from_available hx (hd (hy j))
    obtain ⟨P,hP⟩ := blank w k r
    exact ⟨P, fun s => funext (fun j => (hP _ j).trans (hr j s))⟩
  | @step S _ _ n hn A hA f _ ih =>
    let b (s : σ) := f (A · s)
    let v (s : σ) := WirePlan.extend (b s) (x s)
    have hv : insert b S ⊆ Set.range (fun i s => v s i) := by
      rintro a (rfl|ha)
      · exact ⟨none,rfl⟩
      · obtain ⟨i,rfl⟩ := hx ha
        exact ⟨some i,rfl⟩
    obtain ⟨P,hP⟩ := ih v hv hy
    choose r hr using fun i => from_available hx (hA i)
    let R : Fin (max 4 w) → Bool ⊕ I :=
      Function.extend (Fin.castLEEmb hn) r (fun _ => .inl false)
    let F (u : Fin (max 4 w) → Bool) := f (fun i => u (Fin.castLEEmb hn i))
    obtain ⟨Q,hQ⟩ := WirePlan.cons R F P
    refine ⟨Q, fun s => ?_⟩
    have hb : F (fun i => Sum.elim id (x s) (R i)) = b s :=
      congrArg f (funext (fun i => by
        dsimp only
        rw [show R (Fin.castLEEmb hn i) = r i from (Fin.castLEEmb hn).injective.extend_apply ..]
        exact hr i s))
    rw [hQ, hb]
    exact hP s
theorem Makes.realize {y : (I → Bool) → J → Bool}
    (h : Makes w (coords I) k (Set.range (fun j u => y u j))) :
    ∃ P : WirePlan I J w k, P.eval = y := by
  obtain ⟨P,hP⟩ := h.realize_from id Set.Subset.rfl y (fun j => ⟨j,rfl⟩)
  exact ⟨P, funext hP⟩
namespace Codec.Fast
theorem realize {c : Codec α} (h : c.Fast w k)
    (y : α → J → Bool) (hy : Makes w c.src l (Set.range (fun j a => y a j)))
    (hm : k+l ≤ m) :
    ∃ P : WirePlan c.idx (Option J) w m,
      (∀ u, P.eval u none = true ↔ u ∈ Set.range c.val) ∧
      ∀ a j, P.eval (c.val a) (some j) = y a j := by
  obtain ⟨D,hD,hsub⟩ := hy.extend (coords_pull_val c).symm.subset
  choose v hv he using fun j => hsub (Set.mem_range_self j)
  let z (u : c.idx → Bool) : Option J → Bool :=
    (·.elim (decide (u ∈ Set.range c.val)) (fun j => v j u))
  have hz : Makes w (coords c.idx) m (Set.range (fun j u => z u j)) := by
    apply ((Makes.union h.test.bit hD).mono hm).sub
    rintro _ ⟨(_|j),rfl⟩
    · left; exact Set.mem_singleton _
    · exact .inr (hv _)
  obtain ⟨P,hP⟩ := hz.realize
  refine ⟨P, ?_⟩
  rw [hP]
  exact ⟨by simp [z], fun a j => congrFun (he j) a⟩
theorem realize_easy {c : Codec α} (h : c.Fast w k)
    {d : Codec β} {y : α → β} (hy : d.Easy w c.src l y)
    (hm : k+d.len*l ≤ m) :
    ∃ P : WirePlan c.idx (Option d.idx) w m,
      (∀ u, P.eval u none = true ↔ u ∈ Set.range c.val) ∧
      ∀ a j, P.eval (c.val a) (some j) = d.val (y a) j :=
  h.realize (fun a => d.val (y a)) hy.make hm
end Codec.Fast
variable {b n : ℕ}
public structure RealizationLoom {α : Type} {b : ℕ} (lab : α → Fin b → Bool)
    (wt : α → ℤ) (n m : ℕ) where
  le : b ≤ m+1
  Word : Type
  [finite : Finite Word]
  ok : Fin (n+1) → Fin (m+1) → Bool → Word → Prop
  bit : Word → Bool
  score : Word → ℤ
  small : ∀ v, (score v).natAbs ≤ 1
  row : α → Fin (n+1) → Bool
  col : α → Fin (m+1) → Word
  inj : Function.Injective row
  valid : ∀ a i j, ok i j (row a i) (col a j)
  onto : ∀ u v, (∀ i j, ok i j (u i) (v j)) → ∃ a, row a = u ∧ col a = v
  score_col : ∀ a j, score (col a j) = wt a
  bit_col : ∀ a j, bit (col a (Fin.castLE le j)) = lab a j
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_RealizationLoom_finite_0 : ∀ {α : Type} {b : ℕ} {lab : α → Fin b → Bool} {wt : α → ℤ} {n m : ℕ} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom lab wt n m), Finite self.Word := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom.finite
namespace WirePlan
private abbrev Slot (w : ℕ) :=
  Option (Fin 2 ⊕ Unit ⊕ Unit ⊕ Fin (max 4 w))
private abbrev Word (w : ℕ) := Slot w → Bool
variable (P : WirePlan I (Option (Fin 2 ⊕ Fin b)) w (m+1))
private abbrev smallQ (i : Fin 2) : Slot w := some (.inl i)
private abbrev bitQ : Slot w := some (.inr (.inl ()))
private abbrev rowQ : Slot w := some (.inr (.inr (.inl ())))
private abbrev argQ (i : Fin (max 4 w)) : Slot w := some (.inr (.inr (.inr i)))
private def query (j : Fin (m+1)) : Slot w → Ref I (m+1)
  | none => P.out none
  | some (.inl i) => P.out (some (.inl i))
  | some (.inr (.inl _)) =>
      if h : j.val < b then P.out (some (.inr ⟨j,h⟩)) else .inl false
  | some (.inr (.inr (.inl _))) => .inr (.inr j)
  | some (.inr (.inr (.inr k))) => P.arg j k
private def rows (u : I → Bool) : Ref I (m+1) → Bool := read u (P.trace u)
private def cols (u : I → Bool) (j : Fin (m+1)) : Word w :=
  fun s => rows P u (query P j s)
private def ok (i : Ref I (m+1)) (j : Fin (m+1)) (h : Bool) (v : Word w) : Prop :=
  (∀ d, i = .inl d → h = d) ∧
  (∀ s, i = query P j s → h = v s) ∧
  v none = true ∧ v rowQ = P.op j (v <| argQ ·)
private theorem valid (u : I → Bool) (hu : P.eval u none = true) (i j) :
    ok P i j (rows P u i) (cols P u j) :=
  ⟨by rintro _ rfl; rfl, by rintro _ rfl; rfl, hu, ((P.trace_iff u _).mp rfl) j⟩
private theorem onto (r v) (h : ∀ i j, ok P i j (r i) (v j)) :
    ∃ u, P.eval u none = true ∧ rows P u = r ∧ cols P u = v := by
  let u (i : I) := r (.inr (.inl i))
  let t (j : Fin (m+1)) := r (.inr (.inr j))
  have hr : read u t = r := by
    funext i
    rcases i with (d|(_|_))
    · exact ((h (.inl d) 0).1 d rfl).symm
    · rfl
    · rfl
  have hv (j s) : read u t (query P j s) = v j s := by
    rw [hr]
    exact (h _ j).2.1 s rfl
  have ht : t = P.trace u := by
    apply (P.trace_iff _ _).mpr
    intro j
    exact (hv j rowQ).trans ((h (.inl false) j).2.2.2.trans
      (congrArg _ (funext (fun i => (hv j (argQ i)).symm))))
  rw [ht] at hr hv
  exact ⟨u,(hv 0 none).trans (h (.inl false) 0).2.2.1,hr,funext (fun j => funext (hv j))⟩
private theorem rows_inj : Function.Injective (rows P) :=
  fun _ _ h => funext (fun i => congrFun h (.inr (.inl i)))
private def score (v : Word w) : ℤ :=
  if v (smallQ 1) then -1 else if v (smallQ 0) then 1 else 0
private theorem small (v : Word w) : (score v).natAbs ≤ 1 := by
  unfold score
  split
  · decide
  split <;> decide
private theorem score_of (v : Word w) (z : ℤ) (hz : z.natAbs ≤ 1)
    (hv : ∀ i : Fin 2, v (smallQ i) = z.testBit i.val) :
    score v = z := by
  rw [score, hv, hv]
  have : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases this with (rfl|rfl|rfl) <;> decide
private theorem score_cols (u : I → Bool) (z : ℤ) (hz : z.natAbs ≤ 1)
    (h : ∀ i : Fin 2, P.eval u (some (.inl i)) = z.testBit i.val) (j) :
    score (cols P u j) = z :=
  score_of _ _ hz h
private theorem bit_cols (u : I → Bool) (hb : b ≤ m+1) (j : Fin b) :
    cols P u (Fin.castLE hb j) bitQ = P.eval u (some (.inr j)) := by
  rw [cols]
  simp [query, j.isLt]
  rfl
private theorem card_word (w : ℕ) :
    Nat.card (Word w) ≤ 2^(max 4 w + 5) := by
  simp [Word, Slot, Nat.card_eq_fintype_card]
  exact Nat.pow_le_pow_right (by decide) (by omega)
end WirePlan
open WirePlan in
theorem Codec.Fast.loom {c : Codec α} (h : c.Fast w k)
    {lab : α → Fin b → Bool} (hl : (Codec.word (Fin b)).Easy w c.src k lab)
    {wt : α → ℤ} (hw : Digits w c.src k wt) (hs : ∀ a, (wt a).natAbs ≤ 1)
    (hb : b ≤ m+1) (hm : k + (2+b)*k ≤ m+1) :
    ∃ L : RealizationLoom lab wt (2+c.len+m) m,
      Nat.card L.Word ≤ 2^(max 4 w + 5) := by
  let y (a : α) : Fin 2 ⊕ Fin b → Bool :=
    Sum.elim (fun i => (wt a).testBit i) (lab a)
  have hy (j) : Bit w c.src k (y · j) := by
    cases j with
    | inl i => exact hw i
    | inr i => exact hl i
  obtain ⟨P,hP,hout⟩ := h.realize y (Makes.range hy)
    (m:=m+1) (by simpa [Nat.card_sum] using hm)
  let e : Fin (2+c.len+m+1) ≃ Ref c.idx (m+1) :=
    (Finite.equivFinOfCardEq (by simp [Ref, Nat.card_sum, len, add_assoc])).symm
  refine ⟨{
    le := hb
    Word := Word w
    ok := fun i => ok P (e i)
    bit := (· bitQ)
    score := score
    small := small
    row := fun a i => rows P (c.val a) (e i)
    col := fun a => cols P (c.val a)
    inj := ?_
    valid := fun a i j => valid P _ ((hP _).mpr ⟨a,rfl⟩) _ j
    onto := ?_
    score_col := fun a => score_cols P _ _ (hs a) (fun i => hout a (.inl i))
    bit_col := fun a j => (bit_cols P _ hb j).trans (hout a (.inr j))
  }, card_word _⟩
  · intro a b he
    apply c.inj
    apply rows_inj P
    funext i
    obtain ⟨i,rfl⟩ := e.surjective i
    exact congrFun he i
  · intro r v hv
    obtain ⟨u,hu,hr,hc⟩ := onto P (r ∘ e.symm) v (by
      intro i j
      obtain ⟨i,rfl⟩ := e.surjective i
      simpa using hv i j)
    obtain ⟨a,rfl⟩ := (hP _).mp hu
    exact ⟨a, by simp [hr], hc⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskBasic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
section Area
variable (x y z : Plane)
@[simp] theorem wedge_zero : wedge x 0 = 0 := by simp [wedge]
@[simp] theorem zero_wedge : wedge 0 x = 0 := by simp [wedge]
@[simp] theorem wedge_self : wedge x x = 0 := by simp [wedge, mul_comm]
@[simp] theorem wedge_neg : wedge x (-y) = -wedge x y := by simp [wedge]; ring
@[simp] theorem neg_wedge : wedge (-x) y = -wedge x y := by simp [wedge]; ring
theorem wedge_flip : wedge y x = -wedge x y := by unfold wedge; ring
theorem wedge_add : wedge x (y + z) = wedge x y + wedge x z := by simp [wedge]; ring
theorem add_wedge : wedge (x + y) z = wedge x z + wedge y z := by simp [wedge]; ring
variable (a b : List Plane)
@[simp] theorem area_nil : area [] = 0 := rfl
theorem area_cons : area (x::a) = area a + wedge x a.sum := rfl
@[simp] theorem area_singleton : area [x] = 0 := by simp [area_cons]
@[simp] theorem area_cons_zero : area (0::a) = area a := by simp [area_cons]
theorem area_append :
    area (a ++ b) = area a + area b + wedge a.sum b.sum := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.cons_append, area_cons, ih, List.sum_append, wedge_add,
      List.sum_cons, add_wedge]
    ring
theorem area_append_closed (h : a.sum + b.sum = 0) :
    area (a ++ b) = area a + area b := by
  rw [area_append]
  simp [eq_neg_of_add_eq_zero_left h]
theorem area_cycle (h : a.sum + b.sum = 0) : area (a ++ b) = area (b ++ a) := by
  rw [area_append_closed _ _ h, area_append_closed, add_comm]
  rwa [add_comm]
theorem area_cons_closed (h : x + a.sum = 0) : area (x::a) = area a := by
  simp [area_cons, eq_neg_of_add_eq_zero_left h]
@[simp] theorem area_reverse : area a.reverse = -area a := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    rw [List.reverse_cons, area_append, ih, area_singleton, area_cons,
      List.sum_reverse, List.sum_singleton, wedge_flip]
    ring
theorem sum_map_neg : (a.map (-·)).sum = -a.sum := by
  induction a with
  | nil => simp
  | cons _ _ ih => simp [ih, add_comm]
@[simp] theorem area_map_neg : area (a.map (-·)) = area a := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    rw [List.map_cons, area_cons, ih, area_cons, sum_map_neg]
    simp
@[simp] theorem area_append_zero : area (a ++ 0::b) = area (a ++ b) := by
  simp [area_append]
@[simp] theorem area_concat_zero : area (a ++ [0]) = area a := by simp [area_append]
@[simp] theorem area_replicate_zero (n : ℕ) : area (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih
end Area
section Flow
variable {V A : Type} [AddCommGroup A] {G : Map V} {b : List (Dart V)} {u : Dart V → A}
theorem Flow.mono (h : G.Flow b u) {b' : List (Dart V)} (hsub : b ⊆ b') :
    G.Flow b' u := ⟨h.sum, fun d hd => h.neg d (mt (@hsub d) hd)⟩
variable [IsAddTorsionFree A]
theorem Flow.zero (h : G.Flow b u) (d : Dart V) (hd : d ∉ b) (hs : G.flip d = d) :
    u d = 0 :=
  neg_eq_self.mp (by simpa [hs] using (h.neg d hd).symm)
theorem sum_internal_zero [DecidableEq V] [Fintype V]
    (hs : ∀ d ∈ b, G.flip d = d)
    (hn : ∀ d ∉ b, u (G.flip d) = - u d) :
    ∑ d ∈ b.toFinsetᶜ, u d = 0 := by
  refine Finset.sum_involution (fun d _ => G.flip d) ?_ ?_ ?_ (fun _ _ => G.flip_flip _)
  · intro d hd
    rw [hn d (by simpa using hd), add_neg_cancel]
  · intro d hd ne eq
    exact ne (neg_eq_self.mp (by simpa [eq] using (hn d (by simpa using hd)).symm))
  · simp only [Finset.mem_compl, List.mem_toFinset]
    intro d hd hm
    exact hd (by rwa [← G.flip_flip d, hs _ hm])
theorem sum_boundary_eq [Fintype V] (hb : b.Nodup)
    (hs : ∀ d ∈ b, G.flip d = d)
    (hn : ∀ d ∉ b, u (G.flip d) = - u d) :
    (b.map u).sum = ∑ v : V, ∑ p, u (v,p) := by
  classical
  rw [← Fintype.sum_prod_type, ← Finset.sum_add_sum_compl b.toFinset,
    sum_internal_zero hs hn, add_zero, List.sum_toFinset _ hb]
theorem Flow.boundary_sum [Finite V] (h : G.Flow b u) (hb : b.Nodup)
    (hs : ∀ d ∈ b, G.flip d = d) :
    (b.map u).sum = 0 := by
  let := Fintype.ofFinite V
  simp [sum_boundary_eq hb hs h.neg, h.sum]
theorem Disk.closed (h : G.Disk b) (hs : ∀ d ∈ b, G.flip d = d) : G.Disk [] := by
  intro u hu
  have hb : b.map u = List.replicate b.length 0 := by
    rw [List.eq_replicate_iff]
    refine ⟨List.length_map .., ?_⟩
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact hu.zero _ (by simp) (hs d hd)
  rw [h u (hu.mono (by simp)), hb, area_replicate_zero]
  rfl
theorem Disk.limited (h : G.Disk b) (hs : ∀ d ∈ b, G.flip d = d) (k : ℕ) :
    G.Limited k :=
  ⟨0, fun u hu _ => h.closed hs u hu⟩
theorem Panel.limited {n : ℕ} {terminal : V → Option (Fin n)}
    (h : G.Panel terminal) : G.Limited 0 := by
  apply h.disk.limited
  simp
end Flow
section Rename
variable {V W : Type} {G : Map V} {b : List (Dart V)} (e : V ≃ W)
theorem totalArea_eq [Fintype V] (u : Dart V → Plane) :
    totalArea u = ∑ v, vertexArea u v :=
  finsum_eq_sum_of_fintype _
theorem totalArea_comp (u : Dart W → Plane) :
    totalArea (u ∘ onDart e) = totalArea u :=
  finsum_comp_equiv e (f := vertexArea u)
theorem flow_rename_iff {A : Type} [AddCommGroup A] (u : Dart W → A) :
    (G.rename e).Flow (b.map (onDart e)) u ↔ G.Flow b (u ∘ onDart e) := by
  have hinj : Function.Injective (onDart e) :=
    fun _ _ h => by simpa [onDart] using congrArg (onDart e.symm) h
  constructor
  · intro h
    refine ⟨fun v => h.sum (e v), ?_⟩
    rintro ⟨v,p⟩ hd
    simp only [Function.comp_apply]
    rw [← rename_flip_apply]
    exact h.neg _ (mt (List.mem_map_of_injective hinj).mp hd)
  · intro h
    constructor
    · intro w
      obtain ⟨v,rfl⟩ := e.surjective w
      exact h.sum v
    · rintro ⟨w,p⟩ hd
      obtain ⟨v,rfl⟩ := e.surjective w
      rw [G.rename_flip_apply e (v,p)]
      exact h.neg (v,p) (fun hm => hd (List.mem_map_of_mem hm))
theorem Disk.rename (h : G.Disk b) : (G.rename e).Disk (b.map (onDart e)) := by
  intro u hu
  rw [← totalArea_comp e, List.map_map]
  exact h _ ((flow_rename_iff e u).mp hu)
theorem OpenLift.rename (h : G.OpenLift b) : (G.rename e).OpenLift (b.map (onDart e)) := by
  intro l hl hs
  obtain ⟨u, hu, he, ha⟩ := h l (by simpa using hl) hs
  have hc : (u ∘ onDart e.symm) ∘ onDart e = u := by funext d; simp [onDart]
  refine ⟨u ∘ onDart e.symm, ?_, ?_, ?_⟩
  · rwa [flow_rename_iff, hc]
  · rwa [List.map_map, hc]
  · rwa [totalArea_comp]
theorem Panel.rename {n : ℕ} {terminal : V → Option (Fin n)}
    (h : G.Panel terminal) : (G.rename e).Panel (terminal ∘ e.symm) := by
  refine ⟨h.preconn.rename e, fun i => ⟨e (h.root i), ?_, ?_⟩, ?_, ?_⟩
  · simpa using h.terminal_root i
  · intro w hw
    rw [← h.eq_root hw, e.apply_symm_apply]
  · intro w hw
    rw [rename_flip]
    simp [onDart, h.stub (e.symm w) hw]
  · intro r hr
    have := (h.disk_of (e.symm ∘ r) hr).rename e
    simpa [List.map_ofFn, Function.comp_def, onDart] using this
end Rename
section Join
variable {I : Type} {V B : I → Type}
    (G : (i : I) → Map (V i))
    (stub : (i : I) → B i → Dart (V i))
    (hinj : ∀ i, Function.Injective (stub i))
    (hfix : ∀ i s, (G i).flip (stub i s) = stub i s)
    (φ : Sigma B → Sigma B)
    (hinv : Function.Involutive φ)
public abbrev embedDart (i : I) : Dart (V i) → Dart (Sigma V) :=
  onDart (Sigma.mk i)
public def embedStub (s : Sigma B) : Dart (Sigma V) :=
  embedDart s.1 (stub s.1 s.2)
public def joinFlip (d : Dart (Sigma V)) : Dart (Sigma V) := by
  classical
  exact if h : (d.1.2,d.2) ∈ Set.range (stub d.1.1) then
    embedStub stub (φ ⟨d.1.1,h.choose⟩)
  else
    embedDart d.1.1 ((G d.1.1).flip (d.1.2,d.2))
include hinj in
private theorem joinFlip_stub (s : Sigma B) :
    joinFlip G stub φ (embedStub stub s) = embedStub stub (φ s) := by
  classical
  have h := Set.mem_range_self (f := stub s.1) s.2
  unfold joinFlip
  split
  · change embedStub stub (φ ⟨s.1,h.choose⟩) = _
    rw [hinj _ h.choose_spec]
  · exact False.elim (by rename_i he; exact he h)
private theorem joinFlip_other (i : I) (d : Dart (V i)) (hd : d ∉ Set.range (stub i)) :
    joinFlip G stub φ (embedDart i d) = embedDart i ((G i).flip d) :=
  dif_neg hd
theorem dart_cases {P : Dart (Sigma V) → Prop}
    (h : ∀ i d, P (embedDart i d)) : ∀ d, P d :=
  fun d => h d.1.1 (d.1.2,d.2)
theorem stub_cases {P : Dart (Sigma V) → Prop}
    (hs : ∀ s, P (embedStub stub s))
    (ho : ∀ i d, d ∉ Set.range (stub i) → P (embedDart i d)) : ∀ d, P d :=
  dart_cases fun i d => by
    by_cases hd : d ∈ Set.range (stub i)
    · obtain ⟨s,rfl⟩ := hd
      exact hs ⟨i,s⟩
    · exact ho i d hd
public def join : Map (Sigma V) where
  flip := joinFlip G stub φ
  involutive := by
    refine stub_cases stub ?_ ?_
    · intro s
      rw [joinFlip_stub G stub hinj, joinFlip_stub G stub hinj, hinv]
    · intro i d hd
      have he : (G i).flip d ∉ Set.range (stub i) := by
        rintro ⟨s,e⟩
        exact hd ⟨s, (G i).involutive.injective ((hfix i s).trans e)⟩
      rw [joinFlip_other _ _ _ _ _ hd, joinFlip_other _ _ _ _ _ he, flip_flip]
theorem join_flip_stub (s : Sigma B) :
    ((join G stub hinj hfix φ hinv)).flip (embedStub stub s) = embedStub stub (φ s) :=
  joinFlip_stub G stub hinj φ s
theorem join_flip_other (i : I) (d : Dart (V i)) (hd : d ∉ Set.range (stub i)) :
    ((join G stub hinj hfix φ hinv)).flip (embedDart i d) = embedDart i ((G i).flip d) :=
  joinFlip_other G stub φ i d hd
theorem join_inner (i : I) {x y : V i} (h : (G i).Reach x y) : ((join G stub hinj hfix φ hinv)).Reach ⟨i,x⟩ ⟨i,y⟩ := by
  refine h.map _ ?_
  intro d
  by_cases hd : d ∈ Set.range (stub i)
  · obtain ⟨s,rfl⟩ := hd
    rw [hfix i s]; exact .refl _
  · have := ((join G stub hinj hfix φ hinv)).reach_flip (embedDart i d)
    rw [join_flip_other _ _ _ _ _ _ _ _ hd] at this
    exact this
public def WiringReach : I → I → Prop :=
  Relation.ReflTransGen fun i j => ∃ s, (φ ⟨i,s⟩).1 = j
theorem join_reach_iff (conn : ∀ i, (G i).Preconn) (x y : Sigma V) :
    ((join G stub hinj hfix φ hinv)).Reach x y ↔ WiringReach φ x.1 y.1 := by
  constructor
  · have step : ∀ d, WiringReach φ d.1.1 (((join G stub hinj hfix φ hinv)).flip d).1.1 := by
      refine stub_cases stub ?_ ?_
      · intro s
        rw [join_flip_stub]
        exact .tail .refl ⟨s.2,rfl⟩
      · intro i d hd
        rw [join_flip_other _ _ _ _ _ _ _ _ hd]
        exact .refl
    intro h
    exact h.induct (P := fun y => WiringReach φ x.1 y.1) .refl
      fun v p ih => Relation.ReflTransGen.trans ih (step (v,p))
  · obtain ⟨j,y⟩ := y
    change WiringReach φ x.1 j → _
    intro h
    induction h with
    | refl =>
      exact join_inner _ _ _ _ _ _ x.1 (conn x.1 x.2 y)
    | @tail i j _ e ih =>
      obtain ⟨s,rfl⟩ := e
      have k := ((join G stub hinj hfix φ hinv)).reach_flip (embedStub stub ⟨i,s⟩)
      rw [join_flip_stub] at k
      exact ((ih _).trans k).trans (join_inner _ _ _ _ _ _ _ (conn _ _ _))
theorem join_preconn_iff [∀ i, Nonempty (V i)] (conn : ∀ i, (G i).Preconn) :
    ((join G stub hinj hfix φ hinv)).Preconn ↔ ∀ i j, WiringReach φ i j :=
  ⟨fun h i j =>
    (join_reach_iff _ _ _ _ _ _ conn _ _).mp
      (h ⟨i,Classical.ofNonempty⟩ ⟨j,Classical.ofNonempty⟩),
   fun h x y => (join_reach_iff _ _ _ _ _ _ conn x y).mpr (h _ _)⟩
theorem totalArea_sigma [Fintype I] [∀ i, Finite (V i)]
    (u : Dart (Sigma V) → Plane) :
    totalArea u = ∑ i, totalArea (u ∘ embedDart i) := by
  let : ∀ i, Fintype (V i) := fun _ => Fintype.ofFinite _
  simp only [totalArea_eq]
  exact Fintype.sum_sigma _
end Join
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLGrid ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
namespace LoomGrid
variable {n m b : ℕ}
public abbrev V (n m : ℕ) := Fin (n+1) × Fin (m+1)
public def turn : Dart (V n m) → Dart (V n m)
  | ((i,j),0) => Fin.cases ((0,j),0) (fun i => ((i.castSucc,j),2)) i
  | ((i,j),1) => Fin.lastCases ((i,Fin.last m),1) (fun j => ((i,j.succ),3)) j
  | ((i,j),2) => Fin.lastCases ((Fin.last n,j),2) (fun i => ((i.succ,j),0)) i
  | ((i,j),3) => Fin.cases ((i,0),3) (fun j => ((i,j.castSucc),1)) j
@[simp] theorem turn_up_end (j : Fin (m+1)) :
    turn (n:=n) (m:=m) ((0,j),0) = ((0,j),0) := by simp [turn]
@[simp] theorem turn_up (i : Fin n) (j : Fin (m+1)) :
    turn ((i.succ,j),0) = ((i.castSucc,j),2) := by simp [turn]
@[simp] theorem turn_right_end (i : Fin (n+1)) :
    turn (n:=n) (m:=m) ((i,Fin.last m),1) = ((i,Fin.last m),1) := by simp [turn]
@[simp] theorem turn_right (j : Fin m) (i : Fin (n+1)) :
    turn ((i,j.castSucc),1) = ((i,j.succ),3) := by simp [turn]
@[simp] theorem turn_down_end (j : Fin (m+1)) :
    turn (n:=n) (m:=m) ((Fin.last n,j),2) = ((Fin.last n,j),2) := by simp [turn]
@[simp] theorem turn_down (i : Fin n) (j : Fin (m+1)) :
    turn ((i.castSucc,j),2) = ((i.succ,j),0) := by simp [turn]
@[simp] theorem turn_left_end (i : Fin (n+1)) :
    turn (n:=n) (m:=m) ((i,0),3) = ((i,0),3) := by simp [turn]
@[simp] theorem turn_left (j : Fin m) (i : Fin (n+1)) :
    turn ((i,j.succ),3) = ((i,j.castSucc),1) := by simp [turn]
public def grid (n m : ℕ) : Map (V n m) where
  flip := turn
  involutive := by
    rintro ⟨⟨i,j⟩,p⟩
    fin_cases p
    · cases i using Fin.cases <;> simp
    · cases j using Fin.lastCases <;> simp
    · cases i using Fin.lastCases <;> simp
    · cases j using Fin.cases <;> simp
@[simp] theorem flip : (grid n m).flip = turn := rfl
theorem connected : (grid n m).Preconn := by
  have h (i j) : (grid n m).Reach (0,0) (i,j) := by
    induction i using Fin.induction with
    | zero =>
      induction j using Fin.induction with
      | zero => exact .refl _
      | succ j ih =>
        apply ih.trans
        simpa using (grid n m).reach_flip ((0,j.castSucc),1)
    | succ i ih =>
      apply ih.trans
      simpa using (grid n m).reach_flip ((i.castSucc,j),2)
  exact fun (i,j) (i',j') => (h i j).symm.trans (h i' j')
section
open Map
theorem cell_glue (u r d l : Map.Plane) (closed : u + r + d + l = 0)
    (X : List Map.Plane) (h : X.sum = r) :
    (u :: (X ++ [d])).sum + l = 0 ∧
    area [u,r,d,l] + area X = area (u :: (X ++ [d])) := by
  refine ⟨by simpa [h, ← add_assoc], ?_⟩
  change area ([u,r,d] ++ [l]) + _ = _
  rw [area_append_closed _ _ (by simpa [← add_assoc])]
  simp [area_cons, area_append, h, add_comm, add_left_comm]
theorem row_sweep (u r d l : Fin (m+1) → Map.Plane)
    (closed : ∀ j, u j + r j + d j + l j = 0)
    (adjacent : ∀ j : Fin m, l j.succ = - r j.castSucc)
    (right : r (Fin.last m) = 0) :
    (List.ofFn u ++ (List.ofFn d).reverse).sum + l 0 = 0 ∧
    ∑ j, area [u j,r j,d j,l j] = area (List.ofFn u ++ (List.ofFn d).reverse) := by
  induction m with
  | zero =>
    simpa [List.ofFn_succ] using cell_glue _ _ _ _ (closed 0) [] right.symm
  | succ m ih =>
    obtain ⟨hs,ha⟩ := ih (u <| Fin.succ ·) (r <| Fin.succ ·) (d <| Fin.succ ·) (l <| Fin.succ ·)
      (fun j => closed _) (fun j => adjacent j.succ) right
    rw [adjacent, Fin.castSucc_zero, ← sub_eq_add_neg, sub_eq_zero] at hs
    rw [List.ofFn_succ, List.ofFn_succ (f:=d), List.reverse_cons, List.cons_append,
      ← List.append_assoc, Fin.sum_univ_succ, ha]
    exact cell_glue _ _ _ _ (closed 0) _ hs
theorem area_prefix {t : ℕ} (f : Fin t → Map.Plane) (hb : b ≤ t)
    (h : ∀ j, b ≤ j.val → f j = 0) :
    area (List.ofFn f) = area (List.ofFn (fun j => f (Fin.castLE hb j))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
  have he : List.ofFn (fun j => f (Fin.natAdd b j)) = List.replicate k 0 := by
    refine List.eq_replicate_iff.mpr ⟨by simp, ?_⟩
    rintro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact h _ (Nat.le_add_right ..)
  rw [List.ofFn_add, he, area_append]
  simp
public def start (hb : b ≤ m+1) (k : Fin b) : V n m :=
  (0, Fin.castLE hb k)
theorem disk (hb : b ≤ m+1) :
    (grid n m).Disk (List.ofFn fun k : Fin b => (start hb k,0)) := by
  intro u hu
  let A (i) (p) := area (List.ofFn fun j => u ((i,j),p))
  have off (i j) {p : Port} (hp : p ≠ 0) :
      ((i,j),p) ∉ List.ofFn (fun k => (start (n:=n) hb k,0)) := by
    simp [Ne.symm hp]
  have hrow (i) : ∑ j, vertexArea u (i,j) = A i 0 - A i 2 := by
    have left := hu.zero ((i,0),3) (off _ _ (by decide)) (by simp)
    have right := hu.zero ((i,Fin.last m),1) (off _ _ (by decide)) (by simp)
    obtain ⟨hs,ha⟩ := row_sweep
      (fun j => u ((i,j),0)) (fun j => u ((i,j),1))
      (fun j => u ((i,j),2)) (fun j => u ((i,j),3))
      (fun j => by simpa [Fin.sum_univ_four] using hu.sum (i,j))
      (fun j => by simpa using hu.neg ((i,j.castSucc),1) (off _ _ (by decide))) right
    rw [left, add_zero, List.sum_append] at hs
    rw [area_append_closed _ _ hs, area_reverse] at ha
    rw [sub_eq_add_neg]
    exact ha
  have hstep (i : Fin n) : A i.succ 0 = A i.castSucc 2 := by
    unfold A
    rw [← area_map_neg (List.ofFn fun j => u ((i.castSucc,j),2)), List.map_ofFn]
    exact congrArg (area ∘ List.ofFn) (funext (fun j => by
      simpa using hu.neg ((i.castSucc,j),2) (off _ _ (by decide))))
  have hlast : A (Fin.last n) 2 = 0 := by
    unfold A
    rw [area_prefix _ (Nat.zero_le _) (fun j _ =>
      hu.zero _ (off _ _ (by decide)) (by simp))]
    simp
  rw [totalArea_eq, Fintype.sum_prod_type, List.map_ofFn]
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc (fun i => A i 2), hlast, add_zero]
  simp_rw [hstep]
  rw [add_sub_cancel_right]
  apply area_prefix _ hb
  intro j hj
  apply hu.zero _ _ (by simp)
  intro he
  obtain ⟨k,he⟩ := List.mem_ofFn.mp he
  have hj' : Fin.castLE hb k = j := congrArg (fun x => x.1.2) he
  subst j
  exact Nat.not_lt_of_ge hj k.isLt
end
public def terminal (b : ℕ) (v : V n m) : Option (Fin b) :=
  if h : v.1 = 0 ∧ v.2.val < b then some ⟨v.2,h.2⟩ else none
theorem terminal_iff (hb : b ≤ m+1) (v : V n m) (k : Fin b) :
    terminal b v = some k ↔ v = start hb k := by
  constructor
  · unfold terminal
    split
    · rintro h
      obtain rfl := Option.some.inj h
      exact Prod.ext (by rename_i h'; exact h'.1) rfl
    · simp
  · rintro rfl
    simp [terminal, start]
theorem panel (hb : b ≤ m+1) : (grid n m).Panel (terminal b) where
  preconn := connected
  each k := by simp [terminal_iff hb]
  stub := by
    rintro ⟨i,j⟩ h
    simp [terminal] at h
    simp [h.1]
  disk_of r hr := by
    rw [show r = start hb from funext (fun k => (terminal_iff hb _ _).mp (hr k))]
    exact disk hb
variable {α : Type} {lab : α → Fin b → Bool} {wt : α → ℤ}
  (L : RealizationLoom lab wt n m)
public abbrev State (v : V n m) :=
  {q : Bool × L.Word // L.ok v.1 v.2 q.1 q.2}
public def name {X : Type} [Finite X] (x : X) : ℕ := Finite.equivFin X x
theorem name_lt {X : Type} [Finite X] (x : X) : name x < Nat.card X :=
  (Finite.equivFin X x).isLt
theorem name_inj {X : Type} [Finite X] : Function.Injective (name (X:=X)) :=
  Fin.val_injective.comp (Finite.equivFin X).injective
public def label {v : V n m} (s : State L v) (p : Port) : ℕ :=
  if p = 0 ∨ p = 2 then name s.val.2 else name s.val.1
public def rule (v : V n m) : LocalRule where
  state := State L v
  msg := fun s p => (label L s p, label L s p)
  wt := fun s => if v = (0,0) then L.score s.val.2 else 1
public def slab : Slab b where
  V := V n m
  G := grid n m
  terminal := terminal b
  panel := panel L.le
  rule := rule L
  bit := fun _ s => L.bit s.val.2
public def run (a : α) : ∀ v, State L v :=
  fun v => ⟨(L.row a v.1, L.col a v.2), L.valid a _ _⟩
theorem run_inj : Function.Injective (run L) := by
  intro a b h
  apply L.inj
  funext i
  exact congrArg (fun s => s.val.1) (congrFun h (i,0))
public def valid (u : ∀ v, State L v) : Prop :=
  (grid n m).Match (LocalRule.messages (rule L) u)
theorem valid_run (a : α) : valid L (run L a) := by
  rintro ⟨⟨i,j⟩,p⟩
  rw [flip]
  fin_cases p
  · cases i using Fin.cases <;> simp only [Fin.reduceFinMk, turn_up, turn_up_end] <;> rfl
  · cases j using Fin.lastCases <;> simp only [Fin.reduceFinMk, turn_right, turn_right_end] <;> rfl
  · cases i using Fin.lastCases <;> simp only [Fin.reduceFinMk, turn_down, turn_down_end] <;> rfl
  · cases j using Fin.cases <;> simp only [Fin.reduceFinMk, turn_left, turn_left_end] <;> rfl
theorem range_of_valid {u : ∀ v, State L v} (h : valid L u) :
    u ∈ Set.range (run L) := by
  let x i := (u (i,0)).val.1
  let y j := (u (0,j)).val.2
  have hx (i j) : (u (i,j)).val.1 = x i := by
    induction j using Fin.induction with
    | zero => exact .refl _
    | succ j ih =>
      rw [← ih]
      apply name_inj
      have he := h ((i,j.castSucc),1)
      rw [flip, turn_right] at he
      exact congrArg Prod.fst he
  have hy (i j) : (u (i,j)).val.2 = y j := by
    induction i using Fin.induction with
    | zero => exact .refl _
    | succ i ih =>
      rw [← ih]
      apply name_inj
      have he := h ((i.castSucc,j),2)
      rw [flip, turn_down] at he
      exact congrArg Prod.fst he
  obtain ⟨a,hx',hy'⟩ := L.onto x y (by
    intro i j
    rw [← hx i j, ← hy i j]
    exact (u (i,j)).property)
  exact ⟨a, funext (fun (i,j) => Subtype.ext (Prod.ext
    ((congrFun hx' i).trans (hx i j).symm)
    ((congrFun hy' j).trans (hy i j).symm)))⟩
theorem term_run (x : Fin b → Bool) (a : α) :
    (∀ v k, (slab L).terminal v = some k → (slab L).bit v (run L a v) = x k)
    ↔ lab a = x := by
  change (∀ v : V n m, ∀ k, terminal b v = some k → L.bit (L.col a v.2) = x k) ↔ _
  simp_rw [terminal_iff L.le]
  exact ⟨fun h => funext (fun k => (L.bit_col a k).symm.trans (h _ k rfl)),
    by rintro rfl v k rfl; exact L.bit_col a k⟩
theorem weight_run (a : α) :
    ∏ᶠ v, ((slab L).rule v).wt (run L a v) = wt a := by
  change ∏ᶠ v : V n m, (if v = (0,0) then L.score (L.col a v.2) else 1) = _
  rw [finprod_eq_single _ (0,0) (fun _ hv => if_neg hv), if_pos rfl]
  exact L.score_col a _
theorem push_sum {X Y : Type} {f : X → ℤ} {g : Y → ℤ}
    {e : Y → X} (he : Function.Injective e)
    (hz : ∀ x, x ∉ Set.range e → f x = 0)
    (hv : ∀ y, f (e y) = g y) :
    ∑ᶠ x, f x = ∑ᶠ y, g y := by
  rw [← funext hv, ← finsum_mem_range he, finsum_mem_def]
  refine finsum_congr (fun x => ?_)
  by_cases h : x ∈ Set.range e <;> simp [h, hz]
theorem value (x : Fin b → Bool) :
    (slab L).value x = ∑ᶠ a, if lab a = x then wt a else 0 := by
  rw [Slab.value]
  apply push_sum (run_inj L)
  · exact fun u hu => if_neg (fun h => hu (range_of_valid L h.1))
  · intro a
    rw [term_run L x a, weight_run L a]
    simp only [show (slab L).G.Match (LocalRule.messages (slab L).rule (run L a)) from valid_run L a,
      true_and]
theorem small {w : ℕ} (h : Nat.card L.Word ≤ 2^w) :
    (slab L).Small ((n+1)*(m+1)) (w+1) where
  size := by
    change Nat.card (V n m) ≤ _
    simp [V]
  small (v : V n m) := by
    have hl (s : State L v) (p : Port) : label L s p < 2^(w+1) := by
      unfold label
      split
      · exact (name_lt _).trans_le (h.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      · exact (name_lt _).trans_le (by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ w+1 by omega)
          simpa [Nat.card_eq_fintype_card] using this)
    refine ⟨?_, hl, hl, ?_⟩
    · calc
        Nat.card (State L v) ≤ Nat.card (Bool × L.Word) :=
          Nat.card_le_card_of_injective _ Subtype.val_injective
        _ = 2 * Nat.card L.Word := by rw [Nat.card_prod]; simp [Nat.card_eq_fintype_card]
        _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ h
    · intro (s : State L v)
      change |if v = (0,0) then L.score s.val.2 else 1| ≤ 1
      split
      · have := L.small s.val.2
        rw [abs_le]
        omega
      · simp
end LoomGrid
open LoomGrid in
theorem Codec.Fast.slab {α : Type} {c : Codec α} {w k b : ℕ} (h : c.Fast w k)
    {lab : α → Fin b → Bool} (hl : (Codec.word (Fin b)).Easy w c.src k lab)
    {wt : α → ℤ} (hw : Digits w c.src k wt) (hs : ∀ a, |wt a| ≤ 1) :
    ∃ s : Slab b, s.Small ((b+k+6)^4) (w+10) ∧
      ∀ x, s.value x = ∑ᶠ a, if lab a = x then wt a else 0 := by
  have hs' (a) : (wt a).natAbs ≤ 1 := by
    have := abs_le.mp (hs a)
    omega
  let m := (2+b+1)*(k+1)
  have hb : b ≤ m+1 := by unfold m; rw [Nat.mul_succ]; omega
  have hm : k + (2+b)*k ≤ m+1 := by unfold m; rw [Nat.mul_succ, Nat.succ_mul (2+b)]; omega
  obtain ⟨L,hL⟩ := h.loom hl hw hs' hb hm
  refine ⟨_, (small L hL).mono ?_ (by omega), value L⟩
  have hn : 2+c.len+m+1 ≤ (b+k+6)^2 :=
    calc
      _ ≤ (2+b+2)*(k+2) := by
        have := h.len_le
        unfold m
        rw [Nat.mul_succ _ (k+1), Nat.succ_mul (2+b+1)]
        omega
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  rw [show 4 = 2+2 from rfl, pow_add]
  exact Nat.mul_le_mul hn (by omega)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLLift ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {σ α β : Type} {w k : ℕ}
namespace Codec
variable {c : Codec α} {d : Codec β} {f : α → β} {p q : ℕ}
theorem Easy.from_input (c : Codec α) (g : σ → α) : c.Easy w (c.ofFn g) k g :=
  fun i => Bit.input ⟨i, rfl⟩
lemma Easy.decoder (h : c.Easy w (d.ofFn f) q _root_.id) :
    ∃ g : β → c.idx → Bool, (word _).Easy w d.src q g ∧ ∀ x, g (f x) = c.val x := by
  rw [← d.pull_src] at h
  choose t ht he using fun i => (h i).extend
  exact ⟨fun y i => t i y, ht, fun x => funext (fun i => he i x)⟩
lemma Easy.injective (h : c.Easy w (d.ofFn f) q _root_.id) : Function.Injective f := by
  obtain ⟨g, -, hg⟩ := h.decoder
  exact fun _ _ e => c.inj (by rw [← hg, ← hg, e])
theorem Fast.test_image_exists (hc : c.Fast w k) (hf : d.Easy w c.src p f)
    (hb : c.Easy w (d.ofFn f) q id) {R : α → Prop} {r : ℕ} (hr : Test w c.src r R) :
    Test w d.src (c.len*q + (k+r + d.len*(p+2)+2)) (fun y => ∃ x, f x = y ∧ R x) := by
  obtain ⟨g, hg, hgf⟩ := hb.decoder
  let T := d.src ∪ (word _).ofFn g
  have hread : (word _).Easy w T 0 g := (Easy.from_input _ _).more Set.subset_union_right
  have htest := (hc.test_exists hr).rewire (u := g) hread
  choose out ho he using fun i => (hf i).extend_src
  have checks : Test w T (d.len*(p+2)) (fun y => ∀ i, out i (g y) = d.val y i) := by
    apply Test.all
    intro i
    have t : Bit w T p (fun y => out i (g y)) := by simpa using (ho i).comp_word (u := g) hread
    exact t.eq (l := 0) ((Bit.src d i).more Set.subset_union_left)
  apply Test.after _ hg.make.keep
  refine ((htest.and checks).congr ?_).mono (by omega)
  intro y
  constructor
  · rintro ⟨⟨x, hx, h⟩, h'⟩
    exact ⟨x, d.inj (funext fun i => by rw [← he, hx, h']), h⟩
  · rintro ⟨x, rfl, h⟩
    exact ⟨⟨x, (hgf x).symm, h⟩, fun i => by rw [hgf, he]⟩
theorem Fast.test_image (hc : c.Fast w k) (hf : d.Easy w c.src p f)
    (hb : c.Easy w (d.ofFn f) q id) :
    Test w d.src (c.len*q + (k + d.len*(p+2)+2)) (fun y => y ∈ Set.range f) :=
  (hc.test_image_exists hf hb (r := 0) (.const True)).congr (by simp [Set.mem_range])
theorem Fast.digits_extend (hc : c.Fast w k) (hf : d.Easy w c.src p f)
    (hb : c.Easy w (d.ofFn f) q id) {z : α → ℤ} {r : ℕ} (hz : Digits w c.src r z) :
    Digits w d.src (c.len*q + (k+r + d.len*(p+2)+2)) (Function.extend f z (fun _ => 0)) := by
  intro i
  apply test_bit_iff.mp
  apply (hc.test_image_exists hf hb (hz i).test).congr
  intro y
  by_cases hy : ∃ x, f x = y
  · obtain ⟨x, rfl⟩ := hy
    simp [hb.injective.eq_iff, hb.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ hy]
    simp [show ∀ x, f x ≠ y from not_exists.mp hy]
    exact Nat.zero_testBit _
variable {I : Type}
public def patch (c : Codec α) (e : c.idx ↪ I) (x : α) : I → Bool :=
  Function.extend e (c.val x) (fun _ => false)
theorem patch_apply (e : c.idx ↪ I) (x : α) (i : c.idx) :
    c.patch e x (e i) = c.val x i :=
  e.injective.extend_apply ..
theorem patch_outside (e : c.idx ↪ I) (x : α) {j : I} (hj : j ∉ Set.range e) :
    c.patch e x j = false :=
  Function.extend_apply' _ _ _ hj
theorem patch_injective (e : c.idx ↪ I) : Function.Injective (c.patch e) :=
  fun _ _ h => c.inj (funext fun i => by rw [← patch_apply e, h, patch_apply])
public def intoFin (c : Codec α) {n : ℕ} (h : c.len ≤ n) : c.idx ↪ Fin n :=
  (Finite.equivFin c.idx).toEmbedding.trans (Fin.castLEEmb h)
variable [Finite I]
variable {S : Signals σ} {x : σ → α}
theorem Easy.patch (h : c.Easy w S k x) (e : c.idx ↪ I) :
    (word _).Easy w S k (fun s => c.patch e (x s)) := by
  intro j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    exact (h i).congr (fun s => (patch_apply ..).symm)
  · exact (Bit.const false).congr (fun s => (patch_outside e _ hj).symm)
theorem Easy.of_patch {e : c.idx ↪ I}
    (h : (word _).Easy w S k (fun s => c.patch e (x s))) : c.Easy w S k x :=
  fun i => (h (e i)).congr (fun _ => patch_apply ..)
end Codec
public def JointPairs {I A : Type} (R : σ → Prop) (table : σ → I → A) (x : I → A) : Prop :=
  ∀ i j, ∃ t, R t ∧ table t i = x i ∧ table t j = x j
lemma JointPairs.of_mem {I A : Type} {R : σ → Prop} {table : σ → I → A} {t : σ} (h : R t) :
    JointPairs R table (table t) :=
  fun _ _ => ⟨t, h, rfl, rfl⟩
namespace JointPairs
variable {S D : Signals σ} {q : ℕ}
public abbrev Script (k q : ℕ) := Fin k → Fin q → Bool
private theorem helpers (hq : max 4 w ≤ q) (h : Makes w S k D)
    (I : Type) :
    ∃ H : σ → Script k q,
      ∀ (E : I → Set σ), (∀ i j, (E i ∩ E j).Nonempty) →
      ∀ x, (∀ b ∈ available S, ∃ i, ∀ t ∈ E i, b t = b x) →
      ∀ y : Script k q, (∀ l, ∃ i, ∀ t ∈ E i, H t l = y l) →
        H x = y ∧ ∀ b ∈ D, ∃ i, ∀ t ∈ E i, b t = b x := by
  induction h with
  | stop h =>
    refine ⟨fun _ _ _ => false, fun E hE x hx y hy => ⟨funext fun l => ?_, fun _ hb => hx _ (h hb)⟩⟩
    obtain ⟨i, hi⟩ := hy l
    obtain ⟨t, ht, _⟩ := hE i i
    exact hi t ht
  | @step S k D n hn A hA f _ ih =>
    obtain ⟨H, hH⟩ := ih
    let enc := (Codec.word _).patch (Fin.castLEEmb (hn.trans hq))
    have hi : Function.Injective enc := Codec.patch_injective _
    let recd (x) := enc (A · x)
    refine ⟨fun x => Fin.cons (recd x) (H x), fun E hE x hx y hy => ?_⟩
    obtain ⟨j, hj⟩ := hy 0
    simp only [Fin.cons_zero] at hj
    have ha (t) (ht : t ∈ E j) : (A · t) = (A · x) := by
      funext a
      obtain ⟨i, hb⟩ := hx _ (hA a)
      obtain ⟨u, hu, hui⟩ := hE j i
      exact (congrFun (hi ((hj t ht).trans (hj u hu).symm)) a).trans (hb u hui)
    have h0 : recd x = y 0 := by
      obtain ⟨t, ht, _⟩ := hE j j
      exact (congrArg enc (ha t ht)).symm.trans (hj t ht)
    rw [available_insert] at hH
    obtain ⟨he, h⟩ := hH E hE x
      (by
        rintro _ (rfl|hb)
        · exact ⟨j, fun t ht => congrArg f (ha t ht)⟩
        · exact hx _ hb)
      (fun l => y l.succ) (fun l => by simpa using hy l.succ)
    refine ⟨?_, h⟩
    simp only [h0, he]
    exact Fin.cons_self_tail y
public def view (c : Codec σ) (x : σ) (y : Script k q) : c.idx ⊕ Fin k → Fin q → Bool :=
  Sum.elim (fun i _ => c.val x i) y
theorem lift {c : Codec σ} {R : σ → Prop} (h : Test w c.src k R)
    (hq : max 4 w ≤ q) (hne : Nonempty (c.idx ⊕ Fin k)) :
    ∃ H : σ → Script k q, ∀ x y,
      (JointPairs R (fun t => view c t (H t)) (view c x y) ↔ R x ∧ H x = y) := by
  classical
  have hd := h.bit
  obtain ⟨H, hH⟩ := helpers hq hd (c.idx ⊕ Fin k)
  refine ⟨H, fun x y => ⟨fun hp => ?_, ?_⟩⟩
  · let E (i) := {t | R t ∧ view c t (H t) i = view c x y i}
    have hE (i j) : (E i ∩ E j).Nonempty :=
      let ⟨t, ht, hi, hj⟩ := hp i j
      ⟨t, ⟨ht, hi⟩, ht, hj⟩
    obtain ⟨he, hs⟩ := hH E hE x (by
      rintro _ (⟨i, rfl⟩|⟨b, rfl⟩)
      · exact ⟨.inl i, fun _ ht => congrFun ht.2 ⟨0, by omega⟩⟩
      · exact hne.elim fun i => ⟨i, fun _ _ => rfl⟩)
      y (fun l => ⟨.inr l, fun _ ht => ht.2⟩)
    obtain ⟨i, hi⟩ := hs _ rfl
    obtain ⟨t, ht, _⟩ := hE i i
    exact ⟨(decide_eq_decide.mp (hi t ht)).mp ht.1, he⟩
  · rintro ⟨hx, rfl⟩
    exact JointPairs.of_mem hx
section
open Codec
public abbrev scriptCodec (k q : ℕ) : Codec (Script k q) := pi fun _ => word _
public def count (c : Codec σ) (k : ℕ) := Nat.card ((c.idx ⊕ Fin k) × (c.idx ⊕ Fin k))
theorem count_eq (c : Codec σ) (k : ℕ) : count c k = (c.len + k) ^ 2 := by
  simp [count, Nat.card_prod, Nat.card_sum, len, pow_two]
public def width (c : Codec σ) (k q : ℕ) := Nat.clog 2 (count c k) + (q + q)
private def pair (c : Codec σ) (k : ℕ) :
    Fin (count c k) ≃ (c.idx ⊕ Fin k) × (c.idx ⊕ Fin k) :=
  (Finite.equivFin _).symm
private abbrev queryCodec (c : Codec σ) (k q : ℕ) :=
  (fin (count c k)).prod ((word (Fin q)).prod (word (Fin q)))
private theorem len_query (c : Codec σ) (k q : ℕ) : (queryCodec c k q).len = width c k q := by
  have e (m) : (fin m).len = Nat.clog 2 m := Nat.card_fin _
  simp [queryCodec, e, width]
variable {c : Codec σ} {n : ℕ}
public def request (hn : width c k q ≤ n) (x : σ) (y : Script k q)
    (i : Fin (count c k)) : Fin n → Bool :=
  (queryCodec c k q).patch ((queryCodec c k q).intoFin ((len_query ..).le.trans hn))
    (i, view c x y (pair c k i).1, view c x y (pair c k i).2)
theorem easy_request (hn : width c k q ≤ n) {S : Signals α} {r : ℕ}
    {x : α → σ} {y : α → Script k q}
    (hx : c.Easy w S r x) (hy : (scriptCodec k q).Easy w S r y)
    (i : Fin (count c k)) :
    (word _).Easy w S r (fun a => request hn (x a) (y a) i) := by
  have h (j : _) : (word _).Easy w S r (fun a => view c (x a) (y a) j) := by
    cases j with
    | inl j => exact fun _ => hx j
    | inr j => exact hy.apply j
  unfold request
  exact Easy.patch (Easy.prod (.const _) ((h _).prod (h _))) _
theorem realize (hn : width c k q ≤ n) (hq : max 4 w ≤ q) (hk : 0 < k)
    {R : σ → Prop} (h : Test w c.src k R) :
    ∃ (allow : (Fin n → Bool) → Bool) (H : σ → Script k q),
      ∀ x y, ((∀ i, allow (request hn x y i) = true) ↔ R x ∧ H x = y) := by
  classical
  obtain ⟨H, hH⟩ := lift h hq ⟨.inr ⟨0, hk⟩⟩
  let allow (r) := decide (∃ (x : σ) (i : Fin (count c k)), R x ∧ request hn x (H x) i = r)
  refine ⟨allow, H, fun x y => ⟨fun ha => (hH x y).mp ?_, ?_⟩⟩
  · intro j l
    obtain ⟨i, hi⟩ := (pair c k).surjective (j, l)
    obtain ⟨t, i', ht, he⟩ := of_decide_eq_true (ha i)
    unfold request at he
    have hp := patch_injective _ he
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, hp⟩ := hp
    exact ⟨t, ht, by rwa [hi] at hp⟩
  · rintro ⟨hx, rfl⟩ i
    exact decide_eq_true ⟨x, i, hx, rfl⟩
end
end JointPairs
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical
open scoped BigOperators
namespace Jobs
variable {Key Row Job : Type*}
section grouping
public def fiber (tag : Row → Key) : Multiset Row →+ Key → Multiset Row where
  toFun s k := s.filter (tag · = k)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp
public def total {A : Type*} [AddCommMonoid A] (f : Row → A) : Multiset Row →+ A where
  toFun s := (s.map f).sum
  map_zero' := by simp
  map_add' := by simp
variable (tag : Row → Key)
theorem mem_fiber {r : Row} {s : Multiset Row} {k : Key} :
    r ∈ fiber tag s k ↔ r ∈ s ∧ tag r = k := Multiset.mem_filter
theorem fiber_injective : Function.Injective (fiber tag) := by
  intro x y h
  ext r
  have := congrArg (Multiset.count r) (congrFun h (tag r))
  simpa [fiber, Multiset.count_filter] using this
theorem fiber_pure {s : Multiset Row} {k : Key} (hs : ∀ r ∈ s, tag r = k) (k' : Key) :
    fiber tag s k' = if k = k' then s else 0 := by
  split
  · subst k'; exact Multiset.filter_eq_self.mpr hs
  · apply Multiset.eq_zero_of_forall_notMem
    intro r hr
    obtain ⟨hr, hr'⟩ := (mem_fiber tag).mp hr
    exact absurd ((hs r hr).symm.trans hr') ‹_›
theorem fiber_sum {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (k : Key) :
    fiber tag (∑ i, f i) k = ∑ i, if key i = k then f i else 0 := by
  simp only [map_sum, Finset.sum_apply, fiber_pure tag (hk _)]
theorem fiber_sum_hit {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (hinj : Function.Injective key) (i : I) :
    fiber tag (∑ i, f i) (key i) = f i := by
  simp [fiber_sum tag f key hk, hinj.eq_iff]
theorem fiber_sum_miss {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (k : Key) (h : ∀ i, key i ≠ k) :
    fiber tag (∑ i, f i) k = 0 := by
  simp [fiber_sum tag f key hk, h]
end grouping
public def Distinct (key : Job → Key) (p : Finset Job) : Prop :=
  Function.Injective (fun i : p => key i.val)
public abbrev Choices (State : Job → Type*) (p : Finset Job) :=
  (j : p) → State j.val
public def aggregate {State : Job → Type*} (emit : (j : Job) → State j → Multiset Row)
    (p : Finset Job) (c : Choices State p) : Multiset Row :=
  ∑ j : p, emit j.val (c j)
variable {State : Job → Type*}
public structure Faithful (key : Job → Key) (tag : Row → Key)
    (emit : (j : Job) → State j → Multiset Row) : Prop where
  tagged : ∀ j s r, r ∈ emit j s → tag r = key j
  ne : ∀ j s, emit j s ≠ 0
  separates : ∀ j j' s s', emit j s = emit j' s' → j = j'
  inj : ∀ j, Function.Injective (emit j)
namespace Faithful
variable {key : Job → Key} {tag : Row → Key}
  {emit : (j : Job) → State j → Multiset Row}
variable (h : Faithful key tag emit)
include h
theorem read {p : Finset Job} (hp : Distinct key p) (c : Choices State p) (j : p) :
    fiber tag (aggregate emit p c) (key j.val) = emit j.val (c j) :=
  fiber_sum_hit tag (fun i : p => emit _ (c i)) _ (fun _ => h.tagged _ _) hp j
theorem read_miss (p : Finset Job) (c : Choices State p) (k : Key)
    (hk : ∀ j : p, key j.val ≠ k) :
    fiber tag (aggregate emit p c) k = 0 :=
  fiber_sum_miss tag (fun i : p => emit _ (c i)) _ (fun _ => h.tagged _ _) k hk
theorem detects {p : Finset Job} (hp : Distinct key p) (c : Choices State p) (j : Job) :
    j ∈ p ↔ ∃ s, fiber tag (aggregate emit p c) (key j) = emit j s := by
  refine ⟨fun hj => ⟨_, h.read hp c ⟨j,hj⟩⟩, ?_⟩
  rintro ⟨s,hs⟩
  by_cases hk : ∃ i : p, key i.val = key j
  · obtain ⟨i,hi⟩ := hk
    rw [← hi, h.read hp] at hs
    exact h.separates _ _ _ _ hs ▸ i.property
  · rw [h.read_miss p c (key j) (not_exists.mp hk)] at hs
    exact absurd hs.symm (h.ne j s)
theorem profile_eq {p q : Finset Job} {c : Choices State p} {d : Choices State q}
    (hp : Distinct key p) (hq : Distinct key q)
    (he : aggregate emit p c = aggregate emit q d) : p = q := by
  ext j
  rw [h.detects hp c, h.detects hq d, he]
theorem choices_inj {p : Finset Job} (hp : Distinct key p) :
    Function.Injective (aggregate emit p) := by
  intro c d he
  funext j
  apply h.inj
  rw [← h.read hp, ← h.read hp, he]
theorem realizes [Finite Job] (m : Multiset Row)
    (hm : ∀ k, fiber tag m k ≠ 0 → ∃ j, key j = k ∧ ∃ s, emit j s = fiber tag m k) :
    ∃ p : Finset Job, Distinct key p ∧ ∃ c : Choices State p, aggregate emit p c = m := by
  let := Fintype.ofFinite Job
  let p := Finset.univ.filter fun j => ∃ s, emit j s = fiber tag m (key j)
  have hj (j : p) := (Finset.mem_filter.mp j.property).2
  choose c hc using hj
  have hp : Distinct key p := by
    intro i j he
    apply Subtype.ext
    apply h.separates _ _ (c i) (c j)
    rw [hc, hc, show key i.val = _ from he]
  refine ⟨p,hp,c,fiber_injective tag ?_⟩
  funext k
  by_cases hk : ∃ i : p, key i.val = k
  · obtain ⟨i,rfl⟩ := hk
    exact (h.read hp c i).trans (hc i)
  · rw [h.read_miss p c k (not_exists.mp hk)]
    symm; by_contra hm'
    obtain ⟨j,rfl,hj'⟩ := hm k hm'
    exact hk ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj'⟩⟩, rfl⟩
theorem tally [Finite Job] [∀ j, Finite (State j)] {R : Type*} [AddCommMonoid R]
    (f : Multiset Row → R)
    (valid : Multiset Row → Prop)
    (outer : Finset Job → Prop)
    (inner : (p : Finset Job) → Choices State p → Prop)
    (localize : ∀ m, valid m → ∀ k, fiber tag m k ≠ 0 →
      ∃ j, key j = k ∧ ∃ s, emit j s = fiber tag m k)
    (distinct : ∀ p, outer p → Distinct key p)
    (test : ∀ p, Distinct key p → ∀ c,
      valid (aggregate emit p c) ↔ outer p ∧ inner p c) :
    ∑ᶠ m : {m // valid m}, f m.val =
      ∑ᶠ p : {p // outer p}, ∑ᶠ c : {c // inner p.val c}, f (aggregate emit p.val c.val) := by
  let P := {p // outer p}
  let C (p : P) := {c // inner p.val c}
  let pack (x : Σ p, C p) : {m // valid m} :=
    ⟨aggregate emit x.1.val x.2.val,
      (test _ (distinct _ x.1.property) _).mpr ⟨x.1.property, x.2.property⟩⟩
  have bij : Function.Bijective pack := by
    constructor
    · rintro ⟨p,c⟩ ⟨q,d⟩ e
      have e' : aggregate emit p.val c.val = aggregate emit q.val d.val :=
        congrArg Subtype.val e
      have hp := distinct _ p.property
      have : p = q := Subtype.ext (h.profile_eq hp (distinct _ q.property) e')
      subst q
      have : c = d := Subtype.ext (h.choices_inj hp e')
      subst d; rfl
    · rintro ⟨m,hm⟩
      obtain ⟨p,hp,c,rfl⟩ := h.realizes m (localize m hm)
      obtain ⟨o,i⟩ := (test p hp c).mp hm
      exact ⟨⟨⟨p,o⟩,⟨c,i⟩⟩,rfl⟩
  refine (finsum_comp_equiv (f := fun m => f m.val) (Equiv.ofBijective pack bij)).symm.trans ?_
  let := Fintype.ofFinite Job
  let (j : Job) := Fintype.ofFinite (State j)
  simp only [finsum_eq_sum_of_fintype]
  rw [Fintype.sum_sigma]
  rfl
theorem tally_prod [Finite Job] [∀ j, Finite (State j)] {R : Type*} [CommSemiring R]
    (wt : Multiset Row → R)
    (valid : Multiset Row → Prop)
    (outer : Finset Job → Prop)
    (factor : Finset Job → R)
    (weight : (j : Job) → State j → R)
    (localize : ∀ m, valid m → ∀ k, fiber tag m k ≠ 0 →
      ∃ j, key j = k ∧ ∃ s, emit j s = fiber tag m k)
    (distinct : ∀ p, outer p → Distinct key p)
    (test : ∀ p, Distinct key p → ∀ c, valid (aggregate emit p c) ↔ outer p)
    (wt_agg : ∀ p c, wt (aggregate emit p c) = factor p * ∏ j : p, weight j.val (c j)) :
    ∑ᶠ m : {m // valid m}, wt m.val =
      ∑ᶠ p : {p // outer p}, factor p.val * ∏ j : p.val, ∑ᶠ s, weight j.val s := by
  rw [h.tally wt valid outer (fun _ _ => True) localize distinct (by simpa)]
  apply finsum_congr
  intro p
  simp only [wt_agg]
  let (j : Job) := Fintype.ofFinite (State j)
  simp only [finsum_eq_sum_of_fintype]
  rw [Fintype.prod_sum, Finset.mul_sum]
  exact (Equiv.subtypeUnivEquiv (fun _ => trivial)).sum_comp
    (fun c : Choices State p.val => factor p.val * ∏ j : p.val, weight j.val (c j))
end Faithful
end Jobs
namespace Recut
 public structure Capsule (Key Packet : Type*) (bound : ℕ) where
  key : Key
  index : Fin bound
  packets : Fin (index.val+1) → Packet
namespace Capsule
variable {Key Packet : Type*} {b : ℕ}
public abbrev Slots (C : Capsule Key Packet b) := Fin (C.index.val+1)
public abbrev length (C : Capsule Key Packet b) := C.index.val+1
public abbrev volume (p : Finset (Capsule Key Packet b)) := ∑ j : p, j.val.length
public instance [Finite Key] [Finite Packet] : Finite (Capsule Key Packet b) :=
  Finite.of_injective
    (β := Key × Σ i : Fin b, Fin (i.val+1) → Packet)
    (fun C => (C.key,⟨C.index,C.packets⟩))
    (by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl)
public def serialize (C : Capsule Key Packet b) : Multiset (Key × Fin b × Packet) :=
  ∑ i : C.Slots, {(C.key,i.castLE C.index.isLt,C.packets i)}
theorem mem_serialize (C : Capsule Key Packet b) (r : Key × Fin b × Packet) :
    r ∈ C.serialize ↔ ∃ i : C.Slots, r = (C.key,i.castLE C.index.isLt,C.packets i) := by
  simp [serialize, Multiset.mem_sum]
theorem serialize_card (C : Capsule Key Packet b) : C.serialize.card = C.length := by
  simp [serialize, Multiset.card_sum, Slots, length]
theorem serialize_inj : Function.Injective (serialize : Capsule Key Packet b → _) := by
  rintro ⟨k,i,v⟩ ⟨l,j,w⟩ he
  have : i = j := by
    have h := congrArg Multiset.card he
    rw [serialize_card, serialize_card] at h
    exact Fin.ext (Nat.succ.inj h)
  subst j
  have step (r : Fin (i.val+1)) : k = l ∧ v r = w r := by
    have h : (k,r.castLE i.isLt,v r) ∈ serialize ⟨k,i,v⟩ :=
      (mem_serialize _ _).mpr ⟨r,rfl⟩
    rw [he, mem_serialize] at h
    obtain ⟨s, hs⟩ := h
    have hr : r = s := Fin.ext (congrArg (fun a => a.2.1.val) hs)
    subst s
    exact ⟨congrArg Prod.fst hs, congrArg (fun a => a.2.2) hs⟩
  have := (step 0).1
  have : v = w := funext fun r => (step r).2
  subst l w; rfl
theorem profile_bound [Finite Key] [Finite Packet]
    (P : Finset (Capsule Key Packet b) → Prop) (t : ℕ)
    (hd : ∀ p, P p → Jobs.Distinct key p)
    (hv : ∀ p, P p → volume p ≤ t) :
    Nat.card {p // P p} ≤ (Nat.card Key * (b * Nat.card Packet) + 1)^t := by
  let emit := fun (C : Capsule Key Packet b) (_ : Unit) => C.serialize
  have hf : Jobs.Faithful key Prod.fst emit := by
    constructor
    · intro C _ r hr; obtain ⟨_,rfl⟩ := (mem_serialize C r).mp hr; rfl
    · intro C _ hc
      have := serialize_card C
      rw [show C.serialize = 0 from hc, Multiset.card_zero] at this
      exact Nat.succ_ne_zero _ this.symm
    · exact fun _ _ _ _ he => serialize_inj he
    · intro; exact fun _ _ _ => Subsingleton.elim ..
  let target := {m : Multiset (Key × Fin b × Packet) // m.card ≤ t}
  let : Finite target := Multiset.finite_of_cardBound t (fun _ h => h)
  let enc (p : {p // P p}) : target :=
    ⟨Jobs.aggregate emit p.val (fun _ => ()), by
      simpa only [Jobs.aggregate, emit, Multiset.card_sum, serialize_card] using hv p.val p.property⟩
  have hi : Function.Injective enc := by
    intro p q he
    exact Subtype.ext (hf.profile_eq (hd _ p.property) (hd _ q.property)
      (c := fun _ => ()) (d := fun _ => ())
      (congrArg (fun x : target => x.val) he))
  refine (Nat.card_le_card_of_injective enc hi).trans ?_
  have h : Nat.card target ≤ (Nat.card (Key × Fin b × Packet) + 1)^t :=
    Multiset.card_of_cardBound t (fun _ h => h)
  simpa only [Nat.card_prod, Nat.card_fin] using h
end Capsule
variable {I α : Type*} [Fintype I]
public def contents (v : I → Option α) : Multiset α := ∑ i, (v i).elim 0 (fun a => {a})
theorem mem_contents (v : I → Option α) (a : α) :
    a ∈ contents v ↔ ∃ i, v i = some a := by
  simp only [contents, Multiset.mem_sum, Finset.mem_univ, true_and]
  refine exists_congr fun i => ?_
  cases v i <;> simp [eq_comm]
theorem contents_equiv {I' : Type*} [Fintype I'] (e : I' ≃ I) (v : I → Option α) :
    contents (v ∘ e) = contents v := by
  unfold contents
  exact e.sum_comp (fun i => (v i).elim (0 : Multiset α) (fun a => {a}))
theorem card_contents_le (v : I → Option α) :
    (contents v).card ≤ Fintype.card I := by
  rw [contents, Multiset.card_sum]
  apply (Finset.sum_le_sum (g := fun _ => 1) ?_).trans
  · simp
  intro i _
  cases v i <;> simp
theorem total_contents {A : Type*} [AddCommMonoid A] (f : α → A) (v : I → Option α) :
    Jobs.total f (contents v) = ∑ i, (v i).elim 0 f := by
  rw [contents, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases v i with
  | none => simp [Jobs.total]
  | some a => change (Multiset.map f {a}).sum = f a; simp
theorem prod_contents {A : Type*} [CommMonoid A] (f : α → A) (v : I → Option α) :
    ((contents v).map f).prod = ∏ i, (v i).elim 1 f := by
  exact total_contents (A := Additive A) f v
theorem sum_eq_of_contents_eq {v w : I → Option α} (he : contents v = contents w)
    {A : Type*} [AddCommGroup A] (f : Option α → A) :
    ∑ i, f (v i) = ∑ i, f (w i) := by
  let g (x : α) := f (some x) - f none
  have h (u : I → Option α) :
      (∑ i, f (u i)) - ∑ _ : I, f none = Jobs.total g (contents u) := by
    rw [total_contents, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases u i <;> simp [g]
  exact sub_left_inj.mp ((h v).trans (by rw [he, h]))
variable [LinearOrder I] [LinearOrder (Option α)]
theorem contents_inj_aux {v w : I → Option α} (hv : Monotone v) (hw : Monotone w)
    (he : contents v = contents w) (i : I) : w i ≤ v i := by
  by_contra! hi
  let f (x : Option α) : ℤ := if v i < x then 1 else 0
  suffices ∑ j, f (v j) < ∑ j, f (w j) by
    rw [sum_eq_of_contents_eq he] at this
    exact lt_irrefl _ this
  apply Finset.sum_lt_sum
  · intro j _
    cases le_total j i with
    | inl h =>
      simp only [f, if_neg (not_lt_of_ge (hv h))]
      split <;> decide
    | inr h =>
      simp only [f, if_pos (hi.trans_le (hw h))]
      split <;> decide
  · exact ⟨i, Finset.mem_univ _, by simp [f, hi]⟩
theorem contents_inj {v w : I → Option α} (hv : Monotone v) (hw : Monotone w)
    (he : contents v = contents w) : v = w :=
  funext fun i => le_antisymm (contents_inj_aux hw hv he.symm i) (contents_inj_aux hv hw he i)
omit [LinearOrder (Option α)] in
private theorem exists_contents_eq_aux (m : Multiset α) (n : ℕ) (h : m.card ≤ n) :
    ∃ v : Fin n → Option α, contents v = m := by
  induction m using Multiset.induction_on generalizing n with
  | empty => exact ⟨fun _ => none, by simp [contents]⟩
  | cons a m ih =>
    rw [Multiset.card_cons] at h
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨v,hv⟩ := ih n (by omega)
      refine ⟨Fin.cons (some a) v, ?_⟩
      rw [← hv]
      simp [contents, Fin.sum_univ_succ]
theorem exists_contents_eq (m : Multiset α) (h : m.card ≤ Fintype.card I) :
    ∃ v : I → Option α, Monotone v ∧ contents v = m := by
  obtain ⟨v,hv⟩ := exists_contents_eq_aux m _ h
  let e := (Fintype.orderIsoFinOfCardEq I rfl).symm
  let t := Tuple.sort v
  refine ⟨(v ∘ t) ∘ e.toEquiv, (Tuple.monotone_sort v).comp e.monotone, ?_⟩
  rw [contents_equiv, contents_equiv, hv]
end Recut
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBProfile ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
variable {flavor : Flavor} [Working flavor]
open Classical
namespace Sparse
variable {C : Type} {n b : ℕ}
public def summary (f : Fin n → C × Signed b) : C → ℤ :=
  ∑ i, postAt (f i).1 (f i).2.val
variable [LinearOrder C]
public def Sorted (f : Fin n → C × Signed b) : Prop :=
  (∀ i, (f i).2.val ≠ 0) ∧ StrictMono (fun i => (f i).1)
namespace Sorted
variable {f : Fin n → C × Signed b}
theorem read (hf : Sorted f) (i : Fin n) :
    summary f (f i).1 = (f i).2.val := by
  have h := hf.2.injective
  simp only [summary, Finset.sum_apply, postAt_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [if_pos rfl]
  · exact fun j _ hji => if_neg fun e => hji (h e.symm)
private def index (hf : Sorted f) (q : C → ℤ) (hq : summary f = q) :
    Fin n ≃o {a // q a ≠ 0} := by
  let g (i : Fin n) : {a // q a ≠ 0} :=
    ⟨(f i).1, by rw [← hq, hf.read]; exact hf.1 i⟩
  have hg : StrictMono g := fun _ _ h => hf.2 h
  exact hg.orderIsoOfSurjective _ (by
    intro a; by_contra hn
    apply a.property
    rw [← congrFun hq a.val]
    simp only [summary, Finset.sum_apply, postAt_apply]
    exact Finset.sum_eq_zero fun i _ => if_neg fun e => hn ⟨i, Subtype.ext e.symm⟩)
theorem load_eq (hf : Sorted f) : load (summary f) = n :=
  (Nat.card_congr (hf.index _ rfl).symm.toEquiv).trans (Nat.card_fin _)
theorem unique {g : Fin n → C × Signed b} (hf : Sorted f) (hg : Sorted g)
    (he : summary f = summary g) : f = g := by
  have : hf.index _ he = hg.index _ rfl := Subsingleton.elim _ _
  funext i
  have e : (f i).1 = (g i).1 := congrArg (fun e => (e i).val) this
  refine Prod.ext e (Subtype.ext ?_)
  rw [← hf.read, ← hg.read, he, e]
end Sorted
theorem exists_sorted [Finite C] (q : C → ℤ) (hn : load q = n)
    (hq : ∀ a, (q a).natAbs ≤ 2^b) :
    ∃ f : Fin n → C × Signed b, Sorted f ∧ summary f = q := by
  let := Fintype.ofFinite C
  let e : Fin n ≃o {a // q a ≠ 0} :=
    Fintype.orderIsoFinOfCardEq _ (Nat.card_eq_fintype_card.symm.trans hn)
  let f (i : Fin n) := ((e i).val, (⟨q (e i), hq _⟩ : Signed b))
  have hf : Sorted f := ⟨fun i => (e i).property, fun _ _ h => e.strictMono h⟩
  refine ⟨f, hf, ?_⟩
  funext a
  by_cases ha : q a ≠ 0
  · obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
    have : (e i).val = a := congrArg Subtype.val hi
    rw [← this]
    exact hf.read i
  · rw [not_ne_iff.mp ha]
    simp only [summary, Finset.sum_apply, postAt_apply]
    exact Finset.sum_eq_zero fun i _ => if_neg fun (he : a = (e i).val) =>
      ha (he.symm ▸ (e i).property)
end Sparse
variable (s : Scale)
public abbrev width := s.B 1000
public abbrev fuel := s.B (10^200)
public structure Starter extends Soup s where
  small : toSoup.SmallA
  data : toSoup.FastData (width s) (fuel s)
public abbrev block := s.B (10^950)
public abbrev packetLimit := s.B (10^960)
public abbrev amountFuel := s.B (10^220)
public def quota := 3 * (s.N * s.B (peak-gap))
public abbrev Index := Fin (packetLimit s)
public abbrev Slots {s : Scale} (n : Index s) := Fin (n.val+1)
public abbrev Extra := Option Bool
public def extra (c e ne : ℤ) : Extra → ℤ
  | none => c
  | some true => e
  | some false => ne
public def once {C : Type} (v : C → ℤ) (p : s.pid) : C → ℤ :=
  if p = (fun _ => false) then v else 0
theorem sum_once {C : Type} (v : C → ℤ) (c : C) :
    ∑ p, once s v p c = v c := by
  rw [Finset.sum_eq_single_of_mem (fun _ => false) (Finset.mem_univ _)]
  · simp [once]
  · intro p _ hp
    simp [once, hp]
namespace Starter
variable {s} (A : Starter s)
public abbrev Public := A.Coord ⊕ Extra
public def publicRow (r : A.Row) : A.Public → ℤ :=
  Sum.elim (A.charge r) (extra 1 (A.exp r) (- A.exp r))
public def offsets : Extra → ℤ :=
  extra (- A.cap) 0 (- s.D)
public def publicExt (p : s.pid) (b : Bool) : A.Public → ℤ :=
  Sum.elim (A.extCharge p b) (once s A.offsets p)
public def publicThreshold : A.Public → Bool :=
  Sum.elim A.threshold (fun _ => false)
public def hot : A.Public := .inr (some true)
public def Admits (x : s.Input) (q : A.Public → ℤ) : Prop :=
  ∀ a, q a + ∑ p, A.publicExt p (x p) a ≤ (A.publicThreshold a).toNat
public abbrev publicSum := Jobs.total A.publicRow
theorem publicSum_eq (m : Multiset A.Row) :
    A.publicSum m =
    Sum.elim (A.charges m) (extra m.card (A.exponent m) (- A.exponent m)) := by
  induction m using Multiset.induction_on with
  | empty =>
    rw [map_zero]
    funext a
    rcases a with (_ | (_ | (_ | _))) <;> simp [Soup.charges, extra, Soup.exponent]
  | cons r m ih =>
    have : A.publicSum (r ::ₘ m) = A.publicRow r + A.publicSum m := by
      change (Multiset.map A.publicRow (r ::ₘ m)).sum = A.publicRow r + (Multiset.map A.publicRow m).sum
      simp
    rw [this, ih]
    funext a
    rcases a with (_ | (_ | (_ | _))) <;>
      simp [publicRow, Soup.charges, extra, Soup.exponent, add_comm]
theorem admits_iff (x : s.Input) (q : A.Public → ℤ) :
    A.Admits x q ↔
      (∀ c, q (.inl c) + ∑ p, A.extCharge p (x p) c ≤ (A.threshold c).toNat) ∧
      q (.inr none) ≤ A.cap ∧
      q (.inr (some false)) ≤ s.D ∧
      q A.hot ≤ 0 := by
  simp [Admits, Sum.forall, Option.forall, Bool.forall_bool, publicExt,
    sum_once, offsets, extra, publicThreshold, hot]
theorem valid_iff (x : s.Input) (m : Multiset A.Row) :
    A.Valid x m ↔ A.Admits x (A.publicSum m) := by
  rw [admits_iff, publicSum_eq]
  simp only [Sum.elim_inl, Sum.elim_inr, extra, hot, Int.ofNat_le,
    show -(A.exponent m) ≤ s.D ↔ -(s.D : ℤ) ≤ A.exponent m from by omega]
  exact ⟨fun h => ⟨h.charges, h.size, h.lo, h.hi⟩, fun ⟨c, s, l, h⟩ => ⟨s, l, h, c⟩⟩
theorem load_publicSum (m : Multiset A.Row) :
    load (A.publicSum m) ≤ load (A.charges m) + 3 := by
  rw [publicSum_eq, load_sum_elim]
  exact Nat.add_le_add_left ((load_le_card _).trans (by simp [Extra])) _
theorem public_bounds (m : Multiset A.Row) (hne : m ≠ 0) (hm : m.card ≤ block s) :
    0 < load (A.publicSum m) ∧
    load (A.publicSum m) ≤ packetLimit s ∧
    ∀ a, (A.publicSum m a).natAbs ≤ 2 ^ amountFuel s := by
  refine ⟨(load_pos_iff _).mpr ⟨.inr none, ?_⟩, (A.load_publicSum m).trans ?_, ?_⟩
  · simp [publicSum_eq, extra, hne]
  · have h1 := A.data.load_charges m
    have h2 : m.card * fuel s ≤ s.B (10^950) * s.B (10^200) := Nat.mul_le_mul hm le_rfl
    have h3 : s.B (10^950) * s.B (10^200) ≤ s.B (10^951) := s.B_mul_B_le_ten (by decide) (by decide)
    have h4 := s.B_pos (10^951)
    calc
      load (A.charges m) + 3 ≤ s.B (10^951) + 3 := by omega
      _ ≤ 4 * s.B (10^951) := by omega
      _ ≤ s.B (10^960) := s.mul_B_le_ten ((by decide : 4 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)
  · rw [publicSum_eq]
    have h950 : s.B (10^950) ≤ 2 ^ s.B 1 := by
      rw [s.B_eq]
      exact Nat.pow_le_pow_right (by decide) (by
        have h1 : 10^950 ≤ s.T := s.lit_le_T (ten_pow_le_horizon (by decide))
        calc
          10^950 * s.T ≤ s.T ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ h1
          _ ≤ s.B 1 := (s.T_pow_lt_B1 ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))).le)
    have hmul : m.card * (fuel s * 2 ^ fuel s) ≤ 2 ^ amountFuel s := by
      have hf : fuel s ≤ 2 ^ fuel s := Nat.lt_two_pow_self.le
      calc
        m.card * (fuel s * 2 ^ fuel s) ≤ s.B (10^950) * (2 ^ fuel s * 2 ^ fuel s) :=
          Nat.mul_le_mul hm (Nat.mul_le_mul_right _ hf)
        _ ≤ 2 ^ s.B 1 * (2 ^ s.B (10^200) * 2 ^ s.B (10^200)) :=
          Nat.mul_le_mul_right _ h950
        _ = 2 ^ (s.B 1 + s.B (10^200) + s.B (10^200)) := by rw [← pow_add, ← pow_add, add_assoc]
        _ ≤ 2 ^ amountFuel s := Nat.pow_le_pow_right (by decide) (by
          have h1 : s.B 1 ≤ s.B (10^200) := s.B_mono (ten_pow_pos 200)
          have h2 : 1 ≤ s.B (10^200) := s.B_pos (10^200)
          calc
            s.B 1 + s.B (10^200) + s.B (10^200) ≤ 3 * s.B (10^200) := by omega
            _ ≤ s.B (10^220) := s.mul_B_le_ten ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
    have hmul1 : m.card * 2 ^ fuel s ≤ 2 ^ amountFuel s :=
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (s.B_pos _))).trans hmul
    have h : (A.exponent m).natAbs ≤ 2 ^ amountFuel s := (A.data.exponent_bound m).trans hmul1
    rintro (a | (_ | (_ | _))) <;> simp only [Sum.elim_inl, Sum.elim_inr, extra]
    · exact (A.data.charges_bound m a).trans hmul
    · rw [Int.natAbs_natCast]
      exact (hm.trans h950).trans (Nat.pow_le_pow_right (by decide) (s.B_mono (ten_pow_pos 220)))
    · simpa
    · exact h
theorem grouped_bound (x : s.Input) (m : Multiset A.Row) (h : A.Valid x m) :
    ∑ᶠ k, load (A.publicSum (A.group m k)) ≤ quota s := by
  suffices (∑ᶠ k, load (A.publicSum (A.group m k))) ≤ 3 * A.sparsity m from
    this.trans (Nat.mul_le_mul_left _ (A.small.sparse x m h))
  let := Fintype.ofFinite A.Key
  rw [Soup.sparsity, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  split
  · rename_i e; rw [e, map_zero, load_zero]; exact Nat.zero_le _
  · refine (A.load_publicSum _).trans ?_
    unfold load
    omega
public abbrev Packet := A.Public × Signed (amountFuel s)
public abbrev Job := Capsule A.Key A.Packet (packetLimit s)
public abbrev Profile := Finset A.Job
public def summary (j : A.Job) : A.Public → ℤ := Sparse.summary j.packets
public def net (p : A.Profile) : A.Public → ℤ := ∑ j : p, A.summary j.val
public def temperature (p : A.Profile) := A.net p A.hot
public structure Allowed (x : s.Input) (p : A.Profile) : Prop where
  distinct : Jobs.Distinct Capsule.key p
  volume : Capsule.volume p ≤ quota s
  admits : A.Admits x (A.net p)
theorem temperature_le {x : s.Input} {p : A.Profile} (h : A.Allowed x p) :
    A.temperature p ≤ 0 :=
  ((A.admits_iff ..).mp h.admits).2.2.2
public abbrev publicCodec : Codec A.Public :=
  A.data.coord.sum Codec.bool.option
public abbrev packetCodec : Codec A.Packet :=
  A.publicCodec.prod (Codec.signed _)
public abbrev Vec := Fin (block s) → Option A.Row
public def Sorted (j : A.Job) : Prop :=
  letI := A.publicCodec.order
  Sparse.Sorted j.packets
public def Ordered (v : A.Vec) : Prop :=
  letI := A.data.row.option.order
  Monotone v
public def Pure (k : A.Key) (v : A.Vec) : Prop :=
  ∀ r ∈ contents v, A.key r = k
public def Pass (j : A.Job) (v : A.Vec) : Prop :=
  A.Sorted j ∧ A.Ordered v ∧ A.Pure j.key v ∧
    A.publicSum (contents v) = A.summary j
public abbrev State (j : A.Job) := {v // A.Pass j v}
public def emit (j : A.Job) (v : A.State j) := contents v.val
theorem sorted_load {j : A.Job} (h : A.Sorted j) :
    load (A.summary j) = j.length :=
  letI := A.publicCodec.order
  Sparse.Sorted.load_eq h
theorem load_emit (j : A.Job) (v : A.State j) :
    load (A.publicSum (A.emit j v)) = j.length := by
  rw [emit, v.property.2.2.2]
  exact A.sorted_load v.property.1
theorem sorted_unique {i j : A.Job} (hi : A.Sorted i) (hj : A.Sorted j)
    (hk : i.key = j.key) (he : A.summary i = A.summary j) : i = j := by
  have hl : i.length = j.length := by rw [← A.sorted_load hi, he, A.sorted_load hj]
  have hn : i.index = j.index := Fin.ext (Nat.succ.inj hl)
  rcases i with ⟨_, _, _⟩
  rcases j with ⟨_, _, _⟩
  cases hk; cases hn
  let := A.publicCodec.order
  exact congrArg _ (Sparse.Sorted.unique hi hj he)
theorem emit_ne (j : A.Job) (v : A.State j) :
    A.emit j v ≠ 0 := by
  intro e
  have := A.load_emit j v
  rw [e, map_zero, load_zero] at this
  exact Nat.succ_ne_zero _ this.symm
theorem faithful : Jobs.Faithful Capsule.key A.key A.emit where
  tagged _ v := v.property.2.2.1
  ne := A.emit_ne
  separates i j v w e := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (A.emit_ne i v)
    refine A.sorted_unique v.property.1 w.property.1
      ((v.property.2.2.1 _ hr).symm.trans (w.property.2.2.1 _ ?_)) ?_
    · rw [e] at hr; exact hr
    · rw [← v.property.2.2.2, ← w.property.2.2.2]
      exact congrArg _ e
  inj j v w e :=
    letI := A.data.row.option.order
    Subtype.ext (contents_inj v.property.2.1 w.property.2.1 e)
theorem localize (x : s.Input) (m : Multiset A.Row) (h : A.Valid x m)
    (k : A.Key) (hk : Jobs.fiber A.key m k ≠ 0) :
    ∃ j : A.Job, j.key = k ∧ ∃ v, A.emit j v = Jobs.fiber A.key m k := by
  let g := Jobs.fiber A.key m k
  have hg : g.card ≤ block s := A.small.group x m h k
  obtain ⟨h1, h2, h3⟩ := A.public_bounds g hk hg
  let n : Index s := ⟨load (A.publicSum g) - 1, by omega⟩
  let := A.publicCodec.order
  obtain ⟨f, hf, e⟩ := Sparse.exists_sorted _ (n := n.val+1)
    (Nat.sub_add_cancel h1).symm h3
  let := A.data.row.option.order
  obtain ⟨v, hv, ev⟩ := exists_contents_eq (I := Fin (block s)) g (by simpa)
  have hp : A.Pure k v := fun r hr => ((Jobs.mem_fiber A.key).mp (ev ▸ hr)).2
  let j : A.Job := ⟨k, n, f⟩
  exact ⟨j, rfl, ⟨v, hf, hv, hp, by rw [ev]; exact e.symm⟩, ev⟩
theorem public_aggregate (p : A.Profile) (v : Jobs.Choices A.State p) :
    A.publicSum (Jobs.aggregate A.emit p v) = A.net p := by
  rw [Jobs.aggregate, map_sum]
  exact Finset.sum_congr rfl fun j _ => (v j).property.2.2.2
theorem aggregate_valid (x : s.Input) (p : A.Profile)
    (hd : Jobs.Distinct Capsule.key p) (v : Jobs.Choices A.State p) :
    A.Valid x (Jobs.aggregate A.emit p v) ↔ A.Allowed x p := by
  let m := Jobs.aggregate A.emit p v
  have hm : A.Valid x m ↔ A.Admits x (A.net p) := by rw [valid_iff, A.public_aggregate]
  refine ⟨fun h => ⟨hd, ?_, hm.mp h⟩, fun h => hm.mpr h.admits⟩
  refine le_trans ?_ (A.grouped_bound x m h)
  let := Fintype.ofFinite A.Key
  rw [finsum_eq_sum_of_fintype]
  let e : p ↪ A.Key := ⟨fun j => j.val.key, hd⟩
  refine le_of_eq_of_le ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.map e)))
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : A.group m (e j) = A.emit _ (v j) := A.faithful.read hd v j
  rw [this, A.load_emit]
public def factor (j : A.Job) : ℤ :=
  ∑ᶠ v : A.State j, A.weights (A.emit j v)
theorem exponent_aggregate (p : A.Profile) (v : Jobs.Choices A.State p) :
    A.exponent (Jobs.aggregate A.emit p v) = A.temperature p := by
  rw [temperature, ← A.public_aggregate p v, publicSum_eq]
  rfl
theorem weights_sum (S : Soup s) {I : Type} [Fintype I] (f : I → Multiset S.Row) :
    S.weights (∑ i, f i) = ∏ i, S.weights (f i) := by
  let g : Multiset S.Row →+ Multiset ℤ :=
    { toFun := Multiset.map S.weight
      map_add' := by simp
      map_zero' := by simp }
  change (g _).prod = _
  rw [map_sum, Multiset.prod_sum]
  rfl
theorem val_eq (x : s.Input) :
    A.val x =
      ∑ᶠ p : {p // A.Allowed x p},
        cash (A.temperature p.val) * ((∏ j : p.val, A.factor j.val : ℤ) : ℝ) := by
  refine (A.faithful.tally_prod A.term (A.Valid x) (A.Allowed x)
    (fun p => cash (A.temperature p))
    (fun j v => (A.weights (A.emit j v) : ℝ))
    (A.localize x) (fun _ h => h.distinct) (A.aggregate_valid x) ?_).trans ?_
  · intro p v
    rw [Soup.term, exponent_aggregate, Jobs.aggregate, weights_sum, Int.cast_prod]
  · refine finsum_congr fun p => ?_
    rw [Int.cast_prod]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => ?_)
    let := Fintype.ofFinite (A.State j.val)
    simp [factor, finsum_eq_sum_of_fintype]
end Starter
public abbrev tape := s.B (10^230)
public def recutIndex := peak - gap / 2
public def volume := s.N * s.B recutIndex
variable {s}
public def terminals (n : Index s) := (n.val+1) * tape s
theorem terminals_pos (n : Index s) : 0 < terminals n :=
  Nat.mul_pos (Nat.succ_pos _) (s.B_pos _)
public abbrev Terminals (n : Index s) := Fin (terminals n)
public def terminal (n : Index s) : (Slots n × Fin (tape s)) ≃ Terminals n :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; rfl)
namespace Starter
variable (A : Starter s)
theorem sum_terminals {x : s.Input} {p : A.Profile} (h : A.Allowed x p) :
    ∑ j : p, terminals j.val.index ≤ volume s := by
  simp only [terminals, ← Finset.sum_mul]
  change Capsule.volume p * tape s ≤ _
  have h1 : Capsule.volume p ≤ 3 * (s.N * s.B (peak - gap)) := h.volume
  calc
    Capsule.volume p * tape s ≤ 3 * (s.N * s.B (peak - gap)) * s.B (10^230) := Nat.mul_le_mul_right _ h1
    _ = s.N * (3 * (s.B (peak - gap) * s.B (10^230))) := by ring
    _ ≤ s.N * (s.B 1 * s.B (peak - gap + 10^230)) := by
      rw [← s.B_add]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (s.lit_le_B ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) le_rfl))
    _ = s.N * s.B (1 + (peak - gap + 10^230)) := by rw [← s.B_add]
    _ ≤ s.N * s.B recutIndex := Nat.mul_le_mul_left _ (s.B_mono (by
      have hk : 1 + 10^230 ≤ 10^800 :=
        (Nat.add_le_add (ten_pow_pos 230) (le_refl (10^230))).trans
          (add_ten_pow_le (a := 230) (b := 230) (c := 800) (by decide) (by decide))
      have hsub := Scale.peak_sub_gap_add_le (a := 2) (b := 1) (k := 1 + 10^230)
        (by decide) (by decide) (by decide) (by decide) hk
      rw [Nat.div_one] at hsub
      exact (by rw [← Nat.add_assoc, Nat.add_comm 1 (peak - gap), Nat.add_assoc] :
        1 + (peak - gap + 10^230) = peak - gap + (1 + 10^230)).le.trans hsub))
theorem public_fast : A.publicCodec.Fast (width s) (s.B (10^210)) :=
  (A.data.coord_fast.sum Codec.fast_bool.option).mono (by
    have h1 : 1 ≤ s.B (10^200) := s.B_pos (10^200)
    change 3 * (s.B (10^200) + (3 * 1 + 1)) + 5 ≤ s.B (10^210)
    calc
      3 * (s.B (10^200) + (3 * 1 + 1)) + 5 ≤ 20 * s.B (10^200) := by omega
      _ ≤ s.B (10^210) := s.mul_B_le_ten ((by decide : 20 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem packet_fast : A.packetCodec.Fast (width s) (s.B (10^225)) :=
  (A.public_fast.prod (Codec.fast_signed _)).mono (by
    have h1 : s.B (10^210) ≤ s.B (10^220) := s.B_mono (ten_pow_le (by decide))
    have hp : 1 ≤ s.B (10^220) := s.B_pos (10^220)
    change s.B (10^210) + (7 * s.B (10^220) + 37) + 1 ≤ s.B (10^225)
    calc
      s.B (10^210) + (7 * s.B (10^220) + 37) + 1 ≤ 50 * s.B (10^220) := by omega
      _ ≤ s.B (10^225) := s.mul_B_le_ten ((by decide : 50 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem pair_fast : (A.data.key.prod A.packetCodec).Fast (width s) (tape s) :=
  (A.data.key_fast.prod A.packet_fast).mono (by
    have h1 : s.B (10^200) ≤ s.B (10^225) := s.B_mono (ten_pow_le (by decide))
    have hp : 1 ≤ s.B (10^225) := s.B_pos (10^225)
    calc
      s.B (10^200) + s.B (10^225) + 1 ≤ 3 * s.B (10^225) := by omega
      _ ≤ s.B (10^230) := s.mul_B_le_ten ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
public def word (k : A.Key) (p : A.Packet) : Fin (tape s) → Bool :=
  let c := A.data.key.prod A.packetCodec
  c.patch (c.intoFin A.pair_fast.len_le) (k, p)
theorem word_easy {σ : Type} {w r : ℕ} {S : Signals σ} {k : σ → A.Key} {p : σ → A.Packet}
    (hk : A.data.key.Easy w S r k) (hp : A.packetCodec.Easy w S r p) (i : Fin (tape s)) :
    Bit w S r (fun x => A.word (k x) (p x) i) :=
  (hk.prod hp).patch _ i
public def bits (j : A.Job) (t : Terminals j.index) : Bool :=
  let sb := (terminal _).symm t
  A.word j.key (j.packets sb.1) sb.2
theorem bits_terminal (j : A.Job) (i : Slots j.index) (b : Fin (tape s)) :
    A.bits j (terminal j.index (i, b)) = A.word j.key (j.packets i) b := by
  simp [bits]
theorem bits_inj (n : Index s) {k k' : A.Key} {f f' : Slots n → A.Packet}
    (e : A.bits ⟨k, n, f⟩ = A.bits ⟨k', n, f'⟩) : k = k' ∧ f = f' := by
  have read (i : Slots n) : (k, f i) = (k', f' i) :=
    Codec.patch_injective ((A.data.key.prod A.packetCodec).intoFin A.pair_fast.len_le)
      (funext fun b => by simpa [bits, word] using congrFun e (terminal n (i, b)))
  exact ⟨congrArg Prod.fst (read 0), funext fun i => congrArg Prod.snd (read i)⟩
private theorem card_le {C : Type} {c : Codec C} {w k : ℕ} (h : c.Fast w k) :
    Nat.card C ≤ 2 ^ k := by
  have := Nat.card_le_card_of_injective _ c.encNat.injective
  rw [Nat.card_fin] at this
  exact this.trans (Nat.pow_le_pow_right (by decide) h.len_le)
theorem profile_card (x : s.Input) :
    Nat.card {p // A.Allowed x p} ≤ 2 ^ volume s := by
  refine (Capsule.profile_bound _ (quota s)
    (fun _ h => h.distinct) (fun _ h => h.volume)).trans ?_
  have hk := card_le A.data.key_fast
  have hp := card_le A.packet_fast
  have hpl : packetLimit s ≤ 2 ^ s.B 1 := by
    change s.B (10^960) ≤ _
    rw [s.B_eq]
    exact Nat.pow_le_pow_right (by decide) (by
      have h1 : 10^960 ≤ s.T := s.lit_le_T (ten_pow_le_horizon (by decide))
      calc
        10^960 * s.T ≤ s.T ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ h1
        _ ≤ s.B 1 := (s.T_pow_lt_B1 ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))).le)
  have hinner : Nat.card A.Key * (packetLimit s * Nat.card A.Packet) + 1 ≤ 2 ^ s.B (10^226) := by
    calc
      Nat.card A.Key * (packetLimit s * Nat.card A.Packet) + 1
          ≤ 2 ^ s.B (10^200) * (2 ^ s.B 1 * 2 ^ s.B (10^225)) + 1 :=
            Nat.add_le_add (Nat.mul_le_mul hk (Nat.mul_le_mul hpl hp)) le_rfl
      _ = 2 ^ (s.B (10^200) + s.B 1 + s.B (10^225)) + 1 := by rw [← pow_add, ← pow_add, ← Nat.add_assoc]
      _ ≤ 2 * 2 ^ (s.B (10^200) + s.B 1 + s.B (10^225)) := by
            have := Nat.pow_pos (a := 2) (n := s.B (10^200) + s.B 1 + s.B (10^225)) (by decide); omega
      _ = 2 ^ (s.B (10^200) + s.B 1 + s.B (10^225) + 1) := (pow_succ' ..).symm
      _ ≤ 2 ^ s.B (10^226) := Nat.pow_le_pow_right (by decide) (by
            have h1 : s.B (10^200) ≤ s.B (10^225) := s.B_mono (ten_pow_le (a := 200) (b := 225) (by decide))
            have h2 : s.B 1 ≤ s.B (10^225) := s.B_mono (ten_pow_pos 225)
            have h3 : 1 ≤ s.B (10^225) := s.B_pos (10^225)
            calc
              s.B (10^200) + s.B 1 + s.B (10^225) + 1 ≤ 4 * s.B (10^225) := by omega
              _ ≤ s.B (10^226) := s.mul_B_le_ten ((by decide : 4 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
  refine (Nat.pow_le_pow_left hinner (quota s)).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by
    calc
      s.B (10^226) * (3 * (s.N * s.B (peak - gap)))
          = s.N * (3 * (s.B (peak - gap) * s.B (10^226))) := by ring
      _ ≤ s.N * (s.B 1 * s.B (peak - gap + 10^226)) := by
        rw [← s.B_add]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (s.lit_le_B ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) le_rfl))
      _ = s.N * s.B (1 + (peak - gap + 10^226)) := by rw [← s.B_add]
      _ ≤ s.N * s.B recutIndex := Nat.mul_le_mul_left _ (s.B_mono (by
        have hk : 1 + 10^226 ≤ 10^800 :=
          (Nat.add_le_add (ten_pow_pos 226) (le_refl (10^226))).trans
            (add_ten_pow_le (a := 226) (b := 226) (c := 800) (by decide) (by decide))
        have hsub := Scale.peak_sub_gap_add_le (a := 2) (b := 1) (k := 1 + 10^226)
          (by decide) (by decide) (by decide) (by decide) hk
        rw [Nat.div_one] at hsub
        exact (by rw [← Nat.add_assoc, Nat.add_comm 1 (peak - gap), Nat.add_assoc] :
          1 + (peak - gap + 10^226) = peak - gap + (1 + 10^226)).le.trans hsub)))
end Starter
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupCalculus ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical
variable {σ τ C : Type} {S : Signals σ}
variable {w k l m : ℕ}
namespace Codec.Emits
variable {c : Codec C} {q : σ → C → ℤ}
theorem pull (h : c.Emits w S k q) (f : τ → σ) :
    c.Emits w (S.pull f) k (fun t => q (f t)) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  exact ⟨I,_,hI,⟨{
    dst i := r.dst i ∘ f
    amount i := r.amount i ∘ f
    dst_easy i := (r.dst_easy i).pull _
    amount_easy i := (r.amount_easy i).pull _
    small i t := r.small i _
    spec t := r.spec _
  }⟩⟩
theorem comp {d : Codec τ} {q : τ → C → ℤ} {f : σ → τ}
    (h : c.Emits w d.src k q) (hf : d.Easy w S l f) :
    c.Emits w S (d.len*l + k) (fun s => q (f s)) := by
  apply (h.pull f).after
  rw [pull_src]
  exact hf.make
private theorem padLE [Nonempty C] (h : c.Emits w S k q) {n : ℕ} (hn : k ≤ n) :
    Nonempty (c.Emissions w S k q (Fin n)) := by
  obtain ⟨r⟩ := h.pad
  let e : Fin n ≃ Fin k ⊕ Fin (n-k) := Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le hn])
  simpa using Nonempty.intro ((r.add (Emissions.idle Classical.ofNonempty)).reindex e)
theorem by_cases {P : σ → Prop} (h : Test w S k P)
    (yes : c.Emits w (S.pull Subtype.val) l (fun s : {s // P s} => q s.val))
    (no : c.Emits w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => q s.val)) :
    c.Emits w S (k+l+m+1) q := by
  cases isEmpty_or_nonempty C
  · exact zero.congr (fun _ c => isEmptyElim c)
  obtain ⟨y⟩ := yes.padLE (n := l+m) (by omega)
  obtain ⟨n⟩ := no.padLE (n := l+m) (by omega)
  refine ⟨Fin (l+m),_,by rw [Fintype.card_fin]; omega,⟨{
    dst i s := if a : P s then y.dst i ⟨s,a⟩ else n.dst i ⟨s,a⟩
    amount i s := if a : P s then y.amount i ⟨s,a⟩ else n.amount i ⟨s,a⟩
    dst_easy i := .by_cases h
      ((y.dst_easy i).congr fun s => by rw [dif_pos s.property])
      ((n.dst_easy i).congr fun s => by rw [dif_neg s.property])
    amount_easy i := .by_cases h
      ((y.amount_easy i).congr fun s => by rw [dif_pos s.property])
      ((n.amount_easy i).congr fun s => by rw [dif_neg s.property])
    small i s := ?_
    spec s := ?_
  }⟩⟩
  · split
    · exact (y.mono (k' := k+l+m+1) (by omega)).small i _
    · exact (n.mono (k' := k+l+m+1) (by omega)).small i _
  · by_cases a : P s
    · simp only [a, ↓reduceDIte]
      exact y.spec ⟨s,a⟩
    · simp only [a, ↓reduceDIte]
      exact n.spec ⟨s,a⟩
theorem ite {P : σ → Prop} [DecidablePred P] (h : Test w S k P)
    {q' : σ → C → ℤ} (g : c.Emits w S l q) (i : c.Emits w S m q') :
    c.Emits w S (k+l+m+1) (fun s => if P s then q s else q' s) :=
  by_cases h
    ((g.pull Subtype.val).congr fun s _ => by rw [if_pos s.property])
    ((i.pull Subtype.val).congr fun s _ => by rw [if_neg s.property])
theorem neg (h : c.Emits w S k q) :
    c.Emits w S ((k+2)*(k+3)) (fun s => -q s) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  have hk : k ≤ (k+2)*(k+3) := (Nat.le_add_right k 2).trans (Nat.le_mul_of_pos_right _ (by omega))
  exact ⟨I,_,hI.trans hk,⟨{
    dst := r.dst
    amount i s := -r.amount i s
    dst_easy i := (r.mono hk).dst_easy i
    amount_easy i := (r.amount_easy i).neg k (r.small i)
    small i s := by rw [Int.natAbs_neg]; exact (r.mono hk).small i s
    spec s := by
      rw [r.spec s, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext a; by_cases e : a = r.dst i s <;> simp [postAt_apply, e]
  }⟩⟩
theorem bound_two (h : c.Emits w S k q) (s : σ) (a : C) :
    (q s a).natAbs ≤ 2^(k+k) := by
  rw [pow_add]
  exact (h.bound s a).trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le))
public def evalCost (n k l : ℕ) := k * ((k+k+2) * (n*(l+k+2) + k + 3))
theorem eval (h : c.Emits w S k q) {d : σ → C} (hd : c.Easy w S l d) :
    Digits w S (evalCost c.len k l) (fun s => q s (d s)) := by
  have hb := h.bound_two
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  simp_rw [r.apply]
  refine (Digits.sum _ (fun i _ =>
    Digits.ite (hd.eq (r.dst_easy i)) (r.amount_easy i) (Digits.const (k:=0) 0))
    (k+k) ?_).mono ?_
  · intro s; exact (r.apply s (d s)) ▸ hb s (d s)
  · exact Nat.mul_le_mul_right _ (by simpa)
public def zeroCost (n k : ℕ) := k * ((k+k+2) * (evalCost n k k + 2) + 1)
theorem test_zero (h : c.Emits w S k q) :
    Test w S (zeroCost c.len k) (fun s => q s = 0) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  have h := r.emits hI
  refine ((Test.all fun i => (h.eval (r.dst_easy i)).eq
    (.const (k:=0) 0) (k+k) (fun _ => h.bound_two ..) (fun _ => Nat.zero_le _)).mono
    (Nat.mul_le_mul_right _ (by simpa))).congr ?_
  simp [funext_iff]
  intro s
  refine ⟨fun g c => ?_, fun g _ => g _⟩
  by_contra hn
  obtain ⟨i,rfl⟩ := r.hit hn
  exact hn (g i)
end Codec.Emits
variable {α β : Type} {c : Codec C} {a : Codec α} {b : Codec β}
private theorem get_present :
    a.Easy w (a.option.src.pull Subtype.val) 0
      (fun s : {x : Option α // x.isSome} => s.val.get s.property) :=
  ((Codec.Easy.id _).pull Subtype.val).get _
private theorem isSome_test (a : Codec α) :
    Test w a.option.src 0 (fun x => x.isSome) := (Codec.Easy.id _).isSome.test
theorem Digits.optionElim {f : α → ℤ} (h : Digits w a.src k f) (d : ℤ) :
    Digits w a.option.src (k+1) (fun x => x.elim d f) := by
  refine (Digits.by_cases (l:=k) (m:=0) (isSome_test a) ?_ ?_).mono (by simp)
  · refine ((h.comp get_present).mono (by simp)).congr ?_
    rintro ⟨(_|x),h⟩
    · cases h
    · rfl
  · refine (Digits.const d).congr ?_
    rintro ⟨(_|x),h⟩
    · rfl
    · exact (h rfl).elim
theorem Codec.Emits.optionElim {f : α → C → ℤ} (h : c.Emits w a.src k f) :
    c.Emits w a.option.src (k+1) (fun x => x.elim 0 f) := by
  refine (by_cases (l:=k) (m:=0) (isSome_test a) ?_ ?_).mono (by simp)
  · refine ((h.comp get_present).mono (by simp)).congr ?_
    rintro ⟨(_|x),h⟩ _
    · cases h
    · rfl
  · refine zero.congr ?_
    rintro ⟨(_|x),h⟩ _
    · rfl
    · exact (h rfl).elim
theorem Codec.Easy.optionMap {f : α → β} (h : b.Easy w a.src k f) :
    b.option.Easy w a.option.src (k+1) (Option.map f) := by
  refine (by_cases (l:=k) (m:=0) (isSome_test a) ?_ ?_).mono (by simp)
  · refine ((h.some.comp get_present).mono (by simp)).congr ?_
    rintro ⟨(_|x),h⟩
    · cases h
    · rfl
  · refine (const none).congr ?_
    rintro ⟨(_|x),h⟩
    · rfl
    · exact (h rfl).elim
theorem Bit.sumElim {f : α → Bool} {g : β → Bool}
    (h : Bit w a.src k f) (i : Bit w b.src l g) :
    Bit w (a.sum b).src (k+l+1) (Sum.elim f g) := by
  have t := Codec.Easy.id (w:=w) (k:=0) (a.sum b)
  refine (by_cases (l:=k) (m:=l) t.isLeft.test ?_ ?_).mono (by simp)
  · refine ((h.comp ((t.pull Subtype.val).getLeft fun s => s.property)).mono (by simp)).congr ?_
    rintro ⟨(x|y),h⟩
    · rfl
    · cases h
  · have hr (s : {s : α ⊕ β // ¬ s.isLeft}) : s.val.isRight := by
      rcases s with ⟨(x|y),h⟩
      · exact (h rfl).elim
      · rfl
    refine ((i.comp ((t.pull Subtype.val).getRight hr)).mono (by simp)).congr ?_
    rintro ⟨(x|y),h⟩
    · exact (h rfl).elim
    · rfl
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBSlabs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
variable {flavor : Flavor} [Working flavor]
open Classical
variable {s : Scale}
namespace Starter
variable (A : Starter s)
public abbrev Field (n : Index s) := A.Key × (Slots n → A.Packet)
public abbrev Guess (n : Index s) := A.Field n × A.Vec
variable (n : Index s)
public abbrev codec : Codec (A.Guess n) :=
  (A.data.key.prod (.pi fun _ => A.packetCodec)).prod (.pi fun _ => A.data.row.option)
public def job (g : A.Guess n) : A.Job := ⟨g.1.1, n, g.1.2⟩
public def lab (g : A.Guess n) : Terminals n → Bool :=
  A.bits (A.job n g)
public def wt (g : A.Guess n) : ℤ :=
  if A.Pass (A.job n g) g.2 then A.weights (contents g.2) else 0
private theorem slots_card : Nat.card (Slots n) ≤ packetLimit s := by
  rw [Nat.card_fin]; exact n.isLt
private theorem codec_fast : (A.codec n).Fast (width s) (s.B (10^1100)) := by
  refine ((A.data.key_fast.prod (.pi fun _ => A.packet_fast)).prod
    (.pi fun _ => A.data.row_fast.option)).mono ?_
  rw [Nat.card_fin (block s)]
  have hsn := slots_card n
  have hp : s.B (10^225) ≤ s.B (10^960) := s.B_mono (ten_pow_le (by decide))
  have hf : s.B (10^200) ≤ s.B (10^960) := s.B_mono (ten_pow_le (by decide))
  have hb : s.B (10^950) ≤ s.B (10^960) := s.B_mono (ten_pow_le (by decide))
  have h1 := s.B_pos (10^960)
  have hmul : s.B (10^960) * s.B (10^960) ≤ s.B (10^961) := s.B_mul_B_le_ten (by decide) (by decide)
  have hpos := s.B_pos (10^961)
  nlinarith [s.mul_B_le_ten (m := 100) (a := 961) (c := 1100)
    ((by omega : 100 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide)]
private theorem guess_key :
    A.data.key.Easy (width s) (A.codec n).src 0 (fun g => g.1.1) :=
  (Codec.Easy.id (A.codec n)).fst.fst
private theorem guess_packet (i : Slots n) :
    A.packetCodec.Easy (width s) (A.codec n).src 0 (fun g => g.1.2 i) :=
  (Codec.Easy.id (A.codec n)).fst.snd.apply i
private theorem guess_row (i : Fin (block s)) :
    A.data.row.option.Easy (width s) (A.codec n).src 0 (fun g => g.2 i) :=
  (Codec.Easy.id (A.codec n)).snd.apply i
private theorem lab_easy :
    (Codec.word (Terminals n)).Easy (width s) (A.codec n).src 0 (A.lab n) :=
  fun t => A.word_easy (A.guess_key n) (A.guess_packet n ((terminal n).symm t).1)
    ((terminal n).symm t).2
private theorem test_sorted :
    Test (width s) (A.codec n).src (s.B (10^980))
      (fun g => A.Sorted (A.job n g)) := by
  let z : Signed (amountFuel s) := ⟨0, Nat.zero_le _⟩
  have nonzero := Test.all fun i => ((A.guess_packet n i).snd.eq_const z).not
  have inc := Test.all fun i => Test.all fun j =>
    (Test.const (k := 0) (i < j)).imp
      ((A.guess_packet n i).fst.order_lt (A.guess_packet n j).fst)
  refine ((nonzero.and inc).mono ?_).congr fun g => ?_
  · rw [Codec.len_signed]
    have hsn : Nat.card (Slots n) ≤ s.B (10^960) := slots_card n
    have hp : A.publicCodec.len ≤ s.B (10^210) := A.public_fast.len_le
    have h1 : s.B (10^210) ≤ s.B (10^960) := s.B_mono (ten_pow_le (by decide))
    have h2 : s.B (10^220) ≤ s.B (10^960) := s.B_mono (ten_pow_le (by decide))
    have hpos : 1 ≤ s.B (10^960) := s.B_pos (10^960)
    have hmul : s.B (10^960) * s.B (10^960) ≤ s.B (10^961) := s.B_mul_B_le_ten (by decide) (by decide)
    have hmul2 : s.B (10^961) * s.B (10^960) ≤ s.B (10^962) := s.B_mul_B_le_ten (by decide) (by decide)
    have h60_61 : s.B (10^960) ≤ s.B (10^961) := s.B_mono (ten_pow_le (by decide))
    have h61_62 : s.B (10^961) ≤ s.B (10^962) := s.B_mono (ten_pow_le (by decide))
    have h62 : 1 ≤ s.B (10^962) := s.B_pos (10^962)
    have hnz : Nat.card (Slots n) * ((s.B (10^220) + 2) * (0 + 2) + 1 + 1) ≤ 10 * s.B (10^962) := by
      have ha : (s.B (10^220) + 2) * (0 + 2) + 1 + 1 ≤ 8 * s.B (10^960) := by omega
      calc
        _ ≤ s.B (10^960) * (8 * s.B (10^960)) := Nat.mul_le_mul hsn ha
        _ = 8 * (s.B (10^960) * s.B (10^960)) := by ring
        _ ≤ 8 * s.B (10^961) := Nat.mul_le_mul_left 8 hmul
        _ ≤ 10 * s.B (10^962) := by omega
    have hinc : Nat.card (Slots n) * (Nat.card (Slots n) * (0 + (A.publicCodec.len + 3) * (0 + 0 + 3) + 1 + 1) + 1) ≤ 20 * s.B (10^962) := by
      have ha : 0 + (A.publicCodec.len + 3) * (0 + 0 + 3) + 1 + 1 ≤ 14 * s.B (10^960) := by omega
      have hb : Nat.card (Slots n) * (0 + (A.publicCodec.len + 3) * (0 + 0 + 3) + 1 + 1) + 1 ≤ 15 * s.B (10^961) := by
        calc
          _ ≤ s.B (10^960) * (14 * s.B (10^960)) + 1 := Nat.add_le_add (Nat.mul_le_mul hsn ha) le_rfl
          _ = 14 * (s.B (10^960) * s.B (10^960)) + 1 := by ring
          _ ≤ 14 * s.B (10^961) + 1 := Nat.add_le_add (Nat.mul_le_mul_left 14 hmul) le_rfl
          _ ≤ 15 * s.B (10^961) := by have := s.B_pos (10^961); omega
      calc
        _ ≤ s.B (10^960) * (15 * s.B (10^961)) := Nat.mul_le_mul hsn hb
        _ = 15 * (s.B (10^961) * s.B (10^960)) := by ring
        _ ≤ 15 * s.B (10^962) := Nat.mul_le_mul_left 15 hmul2
        _ ≤ 20 * s.B (10^962) := Nat.mul_le_mul_right _ (by decide)
    calc
      _ ≤ 10 * s.B (10^962) + 20 * s.B (10^962) + 1 := Nat.add_le_add (Nat.add_le_add hnz hinc) le_rfl
      _ ≤ 40 * s.B (10^962) := by omega
      _ ≤ s.B (10^980) := s.mul_B_le_ten ((by decide : 40 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide)
  · simp only [z, Subtype.ext_iff]; rfl
private theorem test_ordered :
    Test (width s) (A.codec n).src (s.B (10^980)) (fun g => A.Ordered g.2) := by
  have hblk : block s = s.B (10^950) := rfl
  refine (Test.all fun i => Test.all fun j =>
    (Test.const (k := 0) (i ≤ j)).imp
      ((A.guess_row n i).order_le (A.guess_row n j))).mono ?_
  simp only [Nat.card_fin, Codec.len_option, hblk]
  have hr : A.data.row.len ≤ s.B (10^200) := A.data.row_fast.len_le
  have h1 : s.B (10^200) ≤ s.B (10^950) := s.B_mono (ten_pow_le (by decide))
  have hpos : 1 ≤ s.B (10^950) := s.B_pos (10^950)
  have hmul : s.B (10^950) * s.B (10^950) ≤ s.B (10^951) := s.B_mul_B_le_ten (a := 950) (b := 950) (c := 951) (by decide) (by decide)
  have hmul2 : s.B (10^951) * s.B (10^950) ≤ s.B (10^952) := s.B_mul_B_le_ten (a := 951) (b := 950) (c := 952) (by decide) (by decide)
  have h51 : 1 ≤ s.B (10^951) := s.B_pos (10^951)
  have ha : 0 + ((1 + A.data.row.len + 3) * (0 + 0 + 3) + 1) + 1 + 1 ≤ 20 * s.B (10^950) := by omega
  have hstep1 : s.B (10^950) * (0 + ((1 + A.data.row.len + 3) * (0 + 0 + 3) + 1) + 1 + 1) + 1 ≤
      s.B (10^950) * (20 * s.B (10^950)) + 1 :=
    Nat.add_le_add (Nat.mul_le_mul (le_refl (s.B (10^950))) ha) (le_refl 1)
  have hmul_c : s.B (10^950) * (20 * s.B (10^950)) = 20 * (s.B (10^950) * s.B (10^950)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (s.B (10^950)) 20, Nat.mul_assoc]
  have hb : s.B (10^950) * (0 + ((1 + A.data.row.len + 3) * (0 + 0 + 3) + 1) + 1 + 1) + 1 ≤ 21 * s.B (10^951) :=
    hstep1.trans ((Nat.add_le_add (hmul_c.le.trans (Nat.mul_le_mul_left 20 hmul)) (le_refl 1)).trans (by omega))
  have htop : s.B (10^950) * (21 * s.B (10^951)) = 21 * (s.B (10^951) * s.B (10^950)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (s.B (10^950)) 21, Nat.mul_assoc, Nat.mul_comm (s.B (10^950)) (s.B (10^951))]
  exact (Nat.mul_le_mul (le_refl (s.B (10^950))) hb).trans
    (htop.le.trans ((Nat.mul_le_mul_left 21 hmul2).trans
      (s.mul_B_le_ten (m := 21) (a := 952) (c := 980) ((by decide : 21 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))))
private theorem test_pure :
    Test (width s) (A.codec n).src (s.B (10^980)) (fun g => A.Pure g.1.1 g.2) := by
  refine ((Test.all fun i =>
    (A.guess_row n i).isSome.test.imp
      ((A.data.key_easy.optionMap.comp (A.guess_row n i)).eq
        (A.guess_key n).some)).mono ?_).congr fun g => ?_
  · simp only [Nat.card_fin, Codec.len_option]
    have hr : A.data.row.len ≤ s.B (10^200) := A.data.row_fast.len_le
    have hk : A.data.key.len ≤ s.B (10^200) := A.data.key_fast.len_le
    have h1 : s.B (10^200) ≤ s.B (10^950) := s.B_mono (ten_pow_le (by decide))
    have hf : fuel s = s.B (10^200) := rfl
    have hpos : 1 ≤ s.B (10^950) := s.B_pos (10^950)
    have hmul : s.B (10^950) * s.B (10^950) ≤ s.B (10^951) := s.B_mul_B_le_ten (a := 950) (b := 950) (c := 951) (by decide) (by decide)
    have hmul2 : s.B (10^951) * s.B (10^950) ≤ s.B (10^952) := s.B_mul_B_le_ten (a := 951) (b := 950) (c := 952) (by decide) (by decide)
    have h60 : s.B (10^950) ≤ s.B (10^951) := s.B_mono (ten_pow_le (by decide))
    have h51 : 1 ≤ s.B (10^951) := s.B_pos (10^951)
    have h52 : s.B (10^951) ≤ s.B (10^952) := s.B_mono (ten_pow_le (by decide))
    have hinner : 0 + (1 + A.data.key.len) * ((1 + A.data.row.len) * 0 + (fuel s + 1) + 0 + 2) + 1 + 1 ≤
        10 * s.B (10^951) := by
      simp only [Nat.mul_zero, Nat.zero_add]
      have ha : 1 + A.data.key.len ≤ 2 * s.B (10^950) := by omega
      have hb : fuel s + 1 + 2 ≤ 4 * s.B (10^950) := by omega
      have hp : (1 + A.data.key.len) * (fuel s + 1 + 2) ≤ 8 * s.B (10^951) := by
        calc
          _ ≤ (2 * s.B (10^950)) * (4 * s.B (10^950)) := Nat.mul_le_mul ha hb
          _ = 8 * (s.B (10^950) * s.B (10^950)) := by ring
          _ ≤ 8 * s.B (10^951) := Nat.mul_le_mul_left 8 hmul
      calc
        (1 + A.data.key.len) * (fuel s + 1 + 2) + 1 + 1 ≤ 8 * s.B (10^951) + 2 := by omega
        _ ≤ 10 * s.B (10^951) := by omega
    have htop : s.B (10^950) * (10 * s.B (10^951)) = 10 * (s.B (10^951) * s.B (10^950)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (s.B (10^950)) 10, Nat.mul_assoc, Nat.mul_comm (s.B (10^950)) (s.B (10^951))]
    exact (Nat.mul_le_mul (le_refl (s.B (10^950))) hinner).trans
      (htop.le.trans ((Nat.mul_le_mul_left 10 hmul2).trans
        (s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))))
  · constructor
    · intro h r hr
      obtain ⟨i, hi⟩ := (mem_contents ..).mp hr
      simpa [hi] using h i
    · intro h i
      cases hi : g.2 i with
      | none => simp
      | some r => simpa using h r ((mem_contents ..).mpr ⟨i, hi⟩)
private theorem emissions_row :
    A.publicCodec.Emits (width s) A.data.row.src (s.B (10^260)) A.publicRow := by
  have hextra : Codec.bool.option.Emits (width s) A.data.row.src (s.B (10^250))
      (fun r => extra 1 (A.exp r) (-A.exp r)) := by
    refine .dense ?_ ?_ ?_
    · rintro (_ | (_ | _))
      · exact .const _
      · exact (A.data.exp_easy.neg _ A.data.exp_small).mono (by
          have h1 : 1 ≤ s.B (10^200) := s.B_pos (10^200)
          have ha : fuel s + 2 ≤ 3 * s.B (10^200) := by change s.B (10^200) + 2 ≤ _; omega
          have hb : fuel s + 3 ≤ 4 * s.B (10^200) := by change s.B (10^200) + 3 ≤ _; omega
          calc
            (fuel s + 2) * (fuel s + 3) ≤ (3 * s.B (10^200)) * (4 * s.B (10^200)) := Nat.mul_le_mul ha hb
            _ = 12 * (s.B (10^200) * s.B (10^200)) := by ring
            _ ≤ 12 * s.B (10^201) := Nat.mul_le_mul_left 12
              (s.B_mul_B_le_ten (a := 200) (b := 200) (c := 201) (by decide) (by decide))
            _ ≤ s.B (10^250) := s.mul_B_le_ten ((by decide : 12 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
      · exact A.data.exp_easy.mono (s.B_mono (ten_pow_le (by decide)))
    · rintro r (_ | (_ | _))
      · exact Nat.one_le_pow _ _ (by decide)
      · rw [extra, Int.natAbs_neg]
        exact (A.data.exp_small r).trans (Nat.pow_le_pow_right (by decide) (s.B_mono (ten_pow_le (by decide))))
      · rw [extra]
        exact (A.data.exp_small r).trans (Nat.pow_le_pow_right (by decide) (s.B_mono (ten_pow_le (by decide))))
    · rw [Fintype.card_option, Fintype.card_bool]
      exact (by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide)) |> fun h =>
        s.lit_le_B h (ten_pow_pos 250)
  exact (A.data.charge_emits.sumElim hextra).mono (by
    have h1 : fuel s ≤ s.B (10^250) := s.B_mono (ten_pow_le (by decide))
    have hp : 1 ≤ s.B (10^250) := s.B_pos (10^250)
    calc
      fuel s + s.B (10^250) ≤ 2 * s.B (10^250) := by omega
      _ ≤ s.B (10^260) := s.mul_B_le_ten ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
private theorem emissions_guessed :
    A.publicCodec.Emits (width s) (A.codec n).src (s.B (10^980))
      (fun g => A.publicSum (contents g.2)) := by
  simp_rw [publicSum, total_contents]
  refine (Codec.Emits.sum fun i => A.emissions_row.optionElim.comp (A.guess_row n i)).mono ?_
  rw [Fintype.card_fin, Nat.mul_zero]
  have h1 := s.B_mono (ten_pow_le (a := 260) (b := 950) (by decide))
  have hp := s.B_pos (10^950)
  have hmul : s.B (10^950) * s.B (10^950) ≤ s.B (10^951) := s.B_mul_B_le_ten (by decide) (by decide)
  have hp1 := s.B_pos (10^951)
  nlinarith [s.mul_B_le_ten (m := 10) (a := 951) (c := 980)
    ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)]
theorem posting {σ : Type} {w : ℕ} {S : Signals σ} {p : σ → A.Packet}
    (hp : A.packetCodec.Easy w S (amountFuel s) p) :
    A.publicCodec.Emits w S (amountFuel s)
      (fun x => postAt (p x).1 (p x).2.val) :=
  .single hp.fst hp.snd.signed_val (fun _ => (p _).2.property) (s.B_pos _)
private theorem emissions_summary :
    A.publicCodec.Emits (width s) (A.codec n).src (s.B (10^980))
      (fun g => A.summary (A.job n g)) := by
  refine (Codec.Emits.sum fun i => A.posting
    ((A.guess_packet n i).mono (Nat.zero_le _))).mono ?_
  rw [← Nat.card_eq_fintype_card]
  have hsn := slots_card n
  have h1 := s.B_mono (ten_pow_le (a := 220) (b := 960) (by decide))
  have hp := s.B_pos (10^960)
  have hmul : s.B (10^960) * s.B (10^960) ≤ s.B (10^961) := s.B_mul_B_le_ten (by decide) (by decide)
  have hp1 := s.B_pos (10^961)
  nlinarith [s.mul_B_le_ten (m := 10) (a := 961) (c := 980)
    ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)]
private theorem test_pass :
    Test (width s) (A.codec n).src (s.B (10^1000))
      (fun g => A.Pass (A.job n g) g.2) := by
  have emissions := ((A.emissions_guessed n).add (A.emissions_summary n).neg).mono
    (k' := s.B (10^990)) (by
      have hp : 1 ≤ s.B (10^980) := s.B_pos (10^980)
      have ha : s.B (10^980) + 2 ≤ 3 * s.B (10^980) := by omega
      have hb : s.B (10^980) + 3 ≤ 4 * s.B (10^980) := by omega
      have hmul : s.B (10^980) * s.B (10^980) ≤ s.B (10^981) :=
        s.B_mul_B_le_ten (a := 980) (b := 980) (c := 981) (by decide) (by decide)
      have h81 : s.B (10^980) ≤ s.B (10^981) := s.B_mono (ten_pow_le (by decide))
      calc
        s.B (10^980) + (s.B (10^980) + 2) * (s.B (10^980) + 3)
            ≤ s.B (10^980) + (3 * s.B (10^980)) * (4 * s.B (10^980)) :=
              Nat.add_le_add le_rfl (Nat.mul_le_mul ha hb)
        _ = s.B (10^980) + 12 * (s.B (10^980) * s.B (10^980)) := by ring
        _ ≤ s.B (10^981) + 12 * s.B (10^981) := Nat.add_le_add h81 (Nat.mul_le_mul_left 12 hmul)
        _ = 13 * s.B (10^981) := by ring
        _ ≤ s.B (10^990) := s.mul_B_le_ten (m := 13) (a := 981) (c := 990)
            ((by decide : 13 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
  refine ((A.test_sorted n).and ((A.test_ordered n).and ((A.test_pure n).and
    (emissions.test_zero.congr fun _ => sub_eq_zero)))).mono ?_
  have hp : A.publicCodec.len ≤ s.B (10^990) :=
    A.public_fast.len_le.trans (s.B_mono (ten_pow_le (a := 210) (b := 990) (by decide)))
  have h80 : s.B (10^980) ≤ s.B (10^990) := s.B_mono (ten_pow_le (a := 980) (b := 990) (by decide))
  have h90 : 1 ≤ s.B (10^990) := s.B_pos (10^990)
  have hmul1 : s.B (10^990) * s.B (10^990) ≤ s.B (10^991) := s.B_mul_B_le_ten (a := 990) (b := 990) (c := 991) (by decide) (by decide)
  have hmul2 : s.B (10^991) * s.B (10^990) ≤ s.B (10^992) := s.B_mul_B_le_ten (a := 991) (b := 990) (c := 992) (by decide) (by decide)
  have hmul3 : s.B (10^992) * s.B (10^990) ≤ s.B (10^993) := s.B_mul_B_le_ten (a := 992) (b := 990) (c := 993) (by decide) (by decide)
  have hmul4 : s.B (10^993) * s.B (10^990) ≤ s.B (10^994) := s.B_mul_B_le_ten (a := 993) (b := 990) (c := 994) (by decide) (by decide)
  have hmul5 : s.B (10^994) * s.B (10^990) ≤ s.B (10^995) := s.B_mul_B_le_ten (a := 994) (b := 990) (c := 995) (by decide) (by decide)
  have h90_91 : s.B (10^990) ≤ s.B (10^991) := s.B_mono (ten_pow_le (by decide))
  have h91_92 : s.B (10^991) ≤ s.B (10^992) := s.B_mono (ten_pow_le (by decide))
  have h92_93 : s.B (10^992) ≤ s.B (10^993) := s.B_mono (ten_pow_le (by decide))
  have h93_94 : s.B (10^993) ≤ s.B (10^994) := s.B_mono (ten_pow_le (by decide))
  have h94_95 : s.B (10^994) ≤ s.B (10^995) := s.B_mono (ten_pow_le (by decide))
  have h91 : 1 ≤ s.B (10^991) := s.B_pos (10^991)
  have h92 : 1 ≤ s.B (10^992) := s.B_pos (10^992)
  have h93 : 1 ≤ s.B (10^993) := s.B_pos (10^993)
  have h94 : 1 ≤ s.B (10^994) := s.B_pos (10^994)
  have h95 : 1 ≤ s.B (10^995) := s.B_pos (10^995)
  have hzc : Codec.Emits.zeroCost A.publicCodec.len (s.B (10^990)) ≤ 1000 * s.B (10^995) := by
    unfold Codec.Emits.zeroCost Codec.Emits.evalCost
    have he1 : A.publicCodec.len * (s.B (10^990) + s.B (10^990) + 2) + s.B (10^990) + 3 ≤ 8 * s.B (10^991) := by
      have ha : s.B (10^990) + s.B (10^990) + 2 ≤ 4 * s.B (10^990) := by omega
      have hb : A.publicCodec.len * (s.B (10^990) + s.B (10^990) + 2) ≤ 4 * s.B (10^991) := by
        calc
          _ ≤ s.B (10^990) * (4 * s.B (10^990)) := Nat.mul_le_mul hp ha
          _ = 4 * (s.B (10^990) * s.B (10^990)) := by ring
          _ ≤ 4 * s.B (10^991) := Nat.mul_le_mul_left 4 hmul1
      omega
    have he2 : (s.B (10^990) + s.B (10^990) + 2) *
        (A.publicCodec.len * (s.B (10^990) + s.B (10^990) + 2) + s.B (10^990) + 3) ≤ 32 * s.B (10^992) := by
      calc
        _ ≤ (4 * s.B (10^990)) * (8 * s.B (10^991)) := Nat.mul_le_mul (by omega) he1
        _ = 32 * (s.B (10^991) * s.B (10^990)) := by ring
        _ ≤ 32 * s.B (10^992) := Nat.mul_le_mul_left 32 hmul2
    have he3 : s.B (10^990) * ((s.B (10^990) + s.B (10^990) + 2) *
        (A.publicCodec.len * (s.B (10^990) + s.B (10^990) + 2) + s.B (10^990) + 3)) + 2 ≤ 34 * s.B (10^993) := by
      have := (Nat.mul_le_mul (le_refl (s.B (10^990))) he2).trans (by
        calc
          s.B (10^990) * (32 * s.B (10^992)) = 32 * (s.B (10^992) * s.B (10^990)) := by ring
          _ ≤ 32 * s.B (10^993) := Nat.mul_le_mul_left 32 hmul3)
      omega
    have he4 : (s.B (10^990) + s.B (10^990) + 2) *
        (s.B (10^990) * ((s.B (10^990) + s.B (10^990) + 2) *
          (A.publicCodec.len * (s.B (10^990) + s.B (10^990) + 2) + s.B (10^990) + 3)) + 2) + 1 ≤ 137 * s.B (10^994) := by
      have := (Nat.mul_le_mul (show s.B (10^990) + s.B (10^990) + 2 ≤ 4 * s.B (10^990) by omega) he3).trans (by
        calc
          _ = 136 * (s.B (10^993) * s.B (10^990)) := by ring
          _ ≤ 136 * s.B (10^994) := Nat.mul_le_mul_left 136 hmul4)
      omega
    have := (Nat.mul_le_mul (le_refl (s.B (10^990))) he4).trans (by
      calc
        s.B (10^990) * (137 * s.B (10^994)) = 137 * (s.B (10^994) * s.B (10^990)) := by ring
        _ ≤ 137 * s.B (10^995) := Nat.mul_le_mul_left 137 hmul5)
    omega
  have h90_95 : s.B (10^990) ≤ s.B (10^995) := s.B_mono (ten_pow_le (by decide))
  calc
    s.B (10^980) + (s.B (10^980) + (s.B (10^980) + Codec.Emits.zeroCost A.publicCodec.len (s.B (10^990)) + 1) + 1) + 1
        ≤ 1006 * s.B (10^995) := by omega
    _ ≤ s.B (10^1000) := s.mul_B_le_ten (m := 1006) (a := 995) (c := 1000)
        ((by omega : 1006 ≤ 10^4).trans (ten_pow_le_horizon (by decide))) (by decide)
private theorem wt_easy :
    Digits (width s) (A.codec n).src (s.B (10^1100)) (A.wt n) := by
  unfold wt
  simp only [Soup.weights, prod_contents]
  refine (Digits.ite (A.test_pass n)
    (Digits.prod_sign _ (fun i _ => (A.data.weight_easy.optionElim 1).comp (A.guess_row n i)) ?_)
    (Digits.const (k := 0) 0)).mono ?_
  · intro i _ g
    cases g.2 i with
    | none => exact Nat.le_refl _
    | some r =>
      have := A.weight_bound r
      simpa [← Int.ofNat_le, Int.natCast_natAbs] using this
  · rw [Finset.card_univ, Fintype.card_fin, Nat.mul_zero]
    have h1 := s.B_mono (ten_pow_le (a := 200) (b := 1000) (by decide))
    have h2 := s.B_mono (ten_pow_le (a := 950) (b := 1000) (by decide))
    have hp := s.B_pos (10^1000)
    have hmul : s.B (10^1000) * s.B (10^1000) ≤ s.B (10^1001) := s.B_mul_B_le_ten (by decide) (by decide)
    have hp1 := s.B_pos (10^1001)
    nlinarith [s.mul_B_le_ten (m := 20) (a := 1001) (c := 1100)
      ((by decide : 20 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide)]
private theorem wt_bound (g : A.Guess n) : |A.wt n g| ≤ 1 := by
  have small (m : Multiset A.Row) : |A.weights m| ≤ 1 := by
    induction m using Multiset.induction_on with
    | empty => simp [Soup.weights]
    | cons r m ih =>
      rw [Soup.weights, Multiset.map_cons, Multiset.prod_cons, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (A.weight_bound r)).trans ih
  unfold wt
  split
  · exact small _
  · simp
theorem sum_mask {I M : Type} [Fintype I] [AddCommMonoid M]
    (p : I → Prop) [DecidablePred p] (f : I → M) :
    ∑ i, (if p i then f i else 0) = ∑ᶠ i : {i // p i}, f i.val := by
  rw [finsum_eq_sum_of_fintype, ← Fintype.sum_subtype_add_sum_subtype p]
  rw [Finset.sum_eq_zero (fun i (_ : i ∈ (Finset.univ : Finset {i // ¬p i})) => if_neg i.property),
    add_zero]
  exact Finset.sum_congr rfl fun i _ => if_pos i.property
private theorem compiled_sum (j : A.Job) :
    (∑ᶠ g, if A.lab j.index g = A.bits j then A.wt j.index g else 0) =
      A.factor j := by
  let := Fintype.ofFinite (A.Field j.index)
  let := Fintype.ofFinite A.Vec
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem (j.key, j.packets) (Finset.mem_univ _)]
  · simp only [lab, job, wt, ite_true]
    exact sum_mask (A.Pass j) _
  · rintro ⟨k, f⟩ _ h
    refine Finset.sum_eq_zero fun v _ => if_neg ?_
    intro e
    obtain ⟨h₁, h₂⟩ := A.bits_inj _ (k := k) (f := f)
      (k' := j.key) (f' := j.packets) e
    exact h (Prod.ext h₁ h₂)
theorem slabs :
    ∃ S : (n : Index s) → Slab (terminals n),
      (∀ n, (S n).Small (s.B (10^1400)) (s.B 10000)) ∧
      (∀ j : A.Job, (S j.index).value (A.bits j) = A.factor j) := by
  choose S small value using fun n => (A.codec_fast n).slab
    ((A.lab_easy n).mono (Nat.zero_le _)) (A.wt_easy n) (A.wt_bound n)
  refine ⟨S, fun n => (small n).mono ?_
    (s.B_add_lit_le ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by omega : 1000 + 1 ≤ 10000)),
    fun j => (value _ _).trans (A.compiled_sum j)⟩
  have hn : terminals n ≤ s.B (10^961) := by
    change (n.val + 1) * s.B (10^230) ≤ _
    have h1 : n.val + 1 ≤ s.B (10^960) := n.isLt
    have h2 : s.B (10^230) ≤ s.B (10^960) := s.B_mono (ten_pow_le (by decide))
    exact (Nat.mul_le_mul h1 h2).trans (s.B_mul_B_le_ten (a := 960) (b := 960) (c := 961) (by decide) (by decide))
  have h1 : terminals n ≤ s.B (10^1100) := hn.trans (s.B_mono (ten_pow_le (a := 961) (b := 1100) (by decide)))
  have hp : 1 ≤ s.B (10^1100) := s.B_pos (10^1100)
  have ha : terminals n + s.B (10^1100) + 6 ≤ 8 * s.B (10^1100) := by omega
  have h2 : s.B (10^1100) * s.B (10^1100) ≤ s.B (10^1101) := s.B_mul_B_le_ten (a := 1100) (b := 1100) (c := 1101) (by decide) (by decide)
  have h3 : s.B (10^1101) * s.B (10^1100) ≤ s.B (10^1102) := s.B_mul_B_le_ten (a := 1101) (b := 1100) (c := 1102) (by decide) (by decide)
  have h4 : s.B (10^1102) * s.B (10^1100) ≤ s.B (10^1103) := s.B_mul_B_le_ten (a := 1102) (b := 1100) (c := 1103) (by decide) (by decide)
  calc
    (terminals n + s.B (10^1100) + 6) ^ 4 ≤ (8 * s.B (10^1100)) ^ 4 := Nat.pow_le_pow_left ha 4
    _ = 4096 * ((s.B (10^1100) * s.B (10^1100)) * s.B (10^1100) * s.B (10^1100)) := by ring
    _ ≤ 4096 * s.B (10^1103) := Nat.mul_le_mul_left 4096
      ((Nat.mul_le_mul (Nat.mul_le_mul h2 le_rfl) le_rfl).trans ((Nat.mul_le_mul h3 le_rfl).trans h4))
    _ ≤ s.B (10^1400) := s.mul_B_le_ten (m := 4096) (a := 1103) (c := 1400)
        ((by omega : 4096 ≤ 10^4).trans (ten_pow_le_horizon (by decide))) (by decide)
end Starter
public structure Stage (A : Starter s) where
  S : (n : Index s) → Slab (terminals n)
  spec (j : A.Job) : (S j.index).value (A.bits j) = A.factor j
  C : Grammar.Compression s recutIndex 10000 S
namespace Stage
theorem obtain_stage (h : HasCompression) :
    ∃ T, ∀ (s : Scale), T ≤ s.T → ∀ A : Starter s, Nonempty (Stage A) := by
  obtain ⟨T, hT⟩ := h (10^1400) recutIndex 10000 (by decide)
  refine ⟨T, fun s hs A => ?_⟩
  obtain ⟨S, small, spec⟩ := A.slabs
  obtain ⟨C⟩ := hT s hs S terminals_pos small
  exact ⟨⟨S, spec, C⟩⟩
variable {A : Starter s} (E : Stage A)
public abbrev kit (n : Index s) := E.C.kit n
public abbrev gate := E.C.costGate
public def bundle (p : A.Profile) : ℝ :=
  bundleValue (fun j : p => E.kit j.val.index) E.gate
    (fun j => A.bits j.val) (A.temperature p)
public def value (x : s.Input) : ℝ :=
  ∑ᶠ p : {p // A.Allowed x p}, E.bundle p.val
theorem bundle_near (x : s.Input) (p : A.Profile) (h : A.Allowed x p) :
    Near (err (volume s * s.B 1))
      (cash (A.temperature p) * ((∏ j : p, A.factor j.val : ℤ) : ℝ))
      (E.bundle p) := by
  simp_rw [← E.spec]
  exact E.C.near _ (A.sum_terminals h) _ _ (A.temperature_le h)
theorem value_near (x : s.Input) :
    Near (1/4) (A.val x) (E.value x) := by
  let := Fintype.ofFinite A.Job
  rw [show (1:ℝ)/4 = err 2 by norm_num [err], A.val_eq, value,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Near.sum_budget (fun p _ => E.bundle_near x _ p.property)
    (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact A.profile_card x)
    (by
      have h2 : 2 ≤ volume s := by
        unfold volume
        have h1 : 2 ≤ s.B 1 := s.two_le_B le_rfl
        have hrec : 1 ≤ recutIndex := by
          rw [recutIndex]
          have h1 : gap / 2 ≤ gap := Nat.div_le_self _ _
          have h2 : gap + 1 ≤ peak :=
            (Nat.add_le_add (le_refl gap) gap_pos).trans (by
              rw [gap_eq, peak_eq]; exact add_ten_pow_le (a := 900) (b := 900) (c := 1000) (by decide) (by decide))
          omega
        exact (h1.trans (s.B_mono hrec)).trans (Nat.le_mul_of_pos_left _ s.N_pos)
      calc
        volume s + 2 ≤ 2 * volume s := by omega
        _ = s.N * (2 * s.B recutIndex) := by unfold volume; ring
        _ ≤ s.N * (s.B 1 * s.B recutIndex) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (s.two_le_B le_rfl))
        _ = volume s * s.B 1 := by unfold volume; ring)
public abbrev State (j : A.Job) := (E.kit j.index).Cfg (A.bits j)
public def cost (p : A.Profile) (v : Jobs.Choices E.State p) :=
  ∑ j : p, (E.kit j.val.index).cost (v j).rows
public def Accept (p : A.Profile) (v : Jobs.Choices E.State p) :=
  E.gate.Accept (A.temperature p) (E.cost p v)
public def exponent (p : A.Profile) (v : Jobs.Choices E.State p) :=
  E.gate.exponent (A.temperature p) (E.cost p v)
public def term (p : A.Profile) (v : Jobs.Choices E.State p) : ℝ :=
  cash (E.exponent p v) *
    ((∏ j : p, (E.kit j.val.index).weight (v j).rows : ℤ) : ℝ)
theorem bounds {x : s.Input} {p : A.Profile} (h : A.Allowed x p)
    {v : Jobs.Choices E.State p} (hv : E.Accept p v) :
    (∑ j : p, (v j).rows.card ≤ volume s * s.B 1) ∧
    -(s.D : ℤ) ≤ E.exponent p v ∧ E.exponent p v ≤ 0 :=
  E.C.bounds _ (A.sum_terminals h) _ _ (A.temperature_le h) v hv
theorem bundle_eq (p : A.Profile) :
    E.bundle p = ∑ᶠ v : {v // E.Accept p v}, E.term p v.val := by
  let : DecidableEq p := fun _ _ => propDecidable _
  simp only [bundle, bundleValue]
  rw [Starter.sum_mask]
  rfl
end Stage
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SocketCharge ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical
variable {K X : Type}
public def pulse (k : Socket K) : Socket K → ℤ :=
  postAt k 1 + postAt k.swap (-1)
public def socketCharge (sock : X → Port → Socket K) (x : X) : Socket K → ℤ :=
  ∑ p, pulse (sock x p)
theorem pulse_swap (k : Socket K) : pulse k.swap = - pulse k := by
  ext a; simp only [pulse, Prod.swap_swap, Pi.add_apply, Pi.neg_apply, postAt_apply]
  split_ifs <;> decide
theorem sum_pulse [DecidableEq K] (s : Multiset (Socket K)) (k : Socket K) :
    (s.map pulse).sum k = (s.count k : ℤ) - s.count k.swap := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons j s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih,
      Multiset.count_cons, Multiset.count_cons]
    have h : k = j.swap ↔ k.swap = j := by
      rw [← Prod.swap_injective.eq_iff, Prod.swap_swap]
    simp only [pulse, Pi.add_apply, postAt_apply, h]
    split_ifs <;> omega
theorem sum_socketCharge (sock : X → Port → Socket K) (m : Multiset X) :
    (m.map (socketCharge sock)).sum = ((sockets sock m).map pulse).sum := by
  simp only [socketCharge, sockets, Multiset.map_bind, Multiset.map_tab, Multiset.sum_bind,
    Multiset.sum_tab]
  rfl
theorem socketCharge_le_iff (sock : X → Port → Socket K) (m : Multiset X) :
    (∀ k, (m.map (socketCharge sock)).sum k ≤ 0) ↔ Bal sock m := by
  simp_rw [sum_socketCharge, sum_pulse, sub_nonpos, Int.ofNat_le]
  rw [Bal, inBal_count]
  exact ⟨fun h k => le_antisymm (by simpa using h k.swap) (h k), fun h k => (h k).ge⟩
variable {c : Codec K} {w : ℕ} {S : Signals X} {k : ℕ}
theorem emits_pulse {f : X → Socket K}
    (hf : (c.prod c).Easy w S k f) (hk : 1 ≤ k) :
    (c.prod c).Emits w S (k+k) (fun x => pulse (f x)) :=
  Codec.Emits.add
    (.single hf (.const 1) (fun _ => Nat.one_le_pow _ _ (by decide)) hk)
    (.single (hf.snd.prod hf.fst) (.const (-1)) (fun _ => Nat.one_le_pow _ _ (by decide)) hk)
theorem emits_socketCharge {sock : X → Port → Socket K}
    (hs : ∀ p, (c.prod c).Easy w S k (fun x => sock x p)) (hk : 1 ≤ k) :
    (c.prod c).Emits w S (4*(k+k)) (socketCharge sock) := by
  simpa only [Fintype.card_fin] using! Codec.Emits.sum (fun p => emits_pulse (hs p) hk)
theorem sum_filter_post {Y M : Type*} [AddCommMonoid M] (m : Multiset Y)
    (p : Y → Prop) [DecidablePred p] (f : Y → M) :
    ((m.filter p).map f).sum = (m.map (fun y => if p y then f y else 0)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons y m ih =>
    by_cases h : p y <;> simp [h, ih]
private theorem sum_zero_of_flip {D A : Type} [Fintype D]
    (f : D → A → ℤ) {g : D → D} (hg : Function.Involutive g)
    (h : ∀ d, f (g d) = - f d) :
    ∑ d, f d = 0 := by
  have he : -(∑ d, f d) = ∑ d, f d := by
    simp_rw [← Finset.sum_neg_distrib, ← h]
    exact Equiv.sum_comp (Function.Involutive.toPerm g hg) f
  ext a
  have := congrFun he a
  rw [Pi.neg_apply] at this
  rw [Pi.zero_apply]
  omega
variable {V Y : Type} [Finite K] [Finite V] {G : Map V}
theorem load_pulse (a : Socket K) : load (pulse a) ≤ 2 :=
  (load_add_le ..).trans (Nat.add_le_add (load_postAt_le ..) (load_postAt_le ..))
theorem socketCharge_sparse [Fintype Y] {sock : X → Port → Socket K}
    {f : V → X} (key : X → Y) (h : G.Match (onPorts sock f)) :
    (∑ y, load ((((Multiset.tab f).filter (fun x => key x = y)).map
      (socketCharge sock)).sum)) ≤
      Nat.card {d : Dart V // key (f d.1) ≠ key (f (G.flip d).1)} * 2 := by
  let := Fintype.ofFinite V
  let q (d : Dart V) := key (f d.1)
  let m (d : Dart V) := pulse (onPorts sock f d)
  have hm (d : Dart V) : m (G.flip d) = -m d := by
    unfold m; rw [h d, pulse_swap]
  let tail (d : Dart V) := if q d ≠ q (G.flip d) then m d else 0
  have cyc (y : Y) :
      ((((Multiset.tab f).filter (fun x => key x = y)).map
        (socketCharge sock)).sum) = ∑ d, if q d = y then tail d else 0 := by
    calc
      _ = ∑ d, if q d = y then m d else 0 := by
        rw [sum_filter_post, Multiset.map_tab, Multiset.sum_tab, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro v _
        by_cases hv : key (f v) = y <;> simp [q, hv]
        rfl
      _ = _ := by
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
        apply sum_zero_of_flip _ G.involutive
        intro d
        by_cases e : q d = q (G.flip d)
        · by_cases a : q (G.flip d) = y <;> simp [tail, e, a, hm]
        · simp [tail, e, Ne.symm e]
  simp_rw [cyc]
  refine (Finset.sum_le_sum (fun _ _ => load_finset_sum_le ..)).trans ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ d, if q d ≠ q (G.flip d) then 2 else 0 := by
      apply Finset.sum_le_sum
      intro d _
      rw [Finset.sum_eq_single_of_mem (q d) (Finset.mem_univ _)]
      · rw [if_pos rfl]
        unfold tail
        split
        · exact load_pulse _
        · exact load_zero.le
      · intro y _ hy
        rw [if_neg (Ne.symm hy), load_zero]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBRows ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
variable {flavor : Flavor} [Working flavor]
open Classical
variable {s : Scale}
public def first (s : Scale) : Fin (tape s) := ⟨0, s.B_pos _⟩
namespace Starter
variable (A : Starter s)
public abbrev Worker := A.Key × Index s
public def worker (j : A.Job) : A.Worker := (j.key, j.index)
public def blank : A.Packet := (A.hot, ⟨0, Nat.zero_le _⟩)
end Starter
namespace Stage
variable {A : Starter s} (E : Stage A)
public abbrev Tile := Σ n, (E.kit n).R
public abbrev Color := Σ n, (E.kit n).K
public def tileBit (t : E.Tile) := (E.kit t.1).bit t.2
public def label (t : E.Tile) :=
  ((E.kit t.1).terminal t.2).map (terminal _).symm
public def slot (t : E.Tile) : Slots t.1 := (E.label t).elim 0 Prod.fst
public def position (t : E.Tile) := (E.label t).map Prod.snd
theorem slot_position (t : E.Tile) (i : Slots t.1) (b : Fin (tape s)) :
    E.slot t = i ∧ E.position t = some b ↔
      (E.kit t.1).terminal t.2 = some (terminal _ (i, b)) := by
  obtain ht | ⟨a, ht⟩ := Option.eq_none_or_eq_some ((E.kit t.1).terminal t.2)
  · simp [slot, position, label, ht]
  · obtain ⟨⟨_, _⟩, rfl⟩ := (terminal _).surjective a
    simp [slot, position, label, ht]
public def Anchor (t : E.Tile) := E.position t = some (first s)
public abbrev Raw := (A.Key × E.Tile) × A.Packet
public def Allowed (r : E.Raw) := ¬ E.Anchor r.1.2 → r.2 = A.blank
public abbrev Row := {r // E.Allowed r}
public def key (r : E.Row) := r.val.1.1
public def tile (r : E.Row) := r.val.1.2
public def packet (r : E.Row) := r.val.2
public def tag (r : E.Row) : A.Worker := (E.key r, (E.tile r).1)
public def decorate (j : A.Job) (r : (E.kit j.index).R) : E.Row :=
  let t : E.Tile := ⟨j.index, r⟩
  ⟨((j.key, t), if E.Anchor t then j.packets (E.slot t) else A.blank), fun h => if_neg h⟩
public def emit (j : A.Job) (v : E.State j) : Multiset E.Row :=
  v.rows.map (E.decorate j)
theorem emit_tagged (j : A.Job) (v : E.State j) :
    ∀ r ∈ E.emit j v, E.tag r = A.worker j := by
  intro r hr
  obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hr
  rfl
theorem emit_ne (j : A.Job) (v : E.State j) : E.emit j v ≠ 0 := by
  intro e
  have := v.valid.roots
  simp [emit] at e
  simp [Knit.roots, e] at this
private theorem tile_inj (n : Index s) :
    Function.Injective (fun r => (⟨n, r⟩:E.Tile)) := by
  intro x y h; cases h; rfl
theorem faithful : Jobs.Faithful A.worker E.tag E.emit where
  tagged := E.emit_tagged
  ne := E.emit_ne
  separates i j v w e := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (E.emit_ne i v)
    have hj : r ∈ E.emit j w := e ▸ hr
    have he := (E.emit_tagged i v r hr).symm.trans (E.emit_tagged j w r hj)
    rcases i with ⟨k, n, f⟩
    rcases j with ⟨k', m, g⟩
    cases he
    have hm := congrArg (Multiset.map E.tile) e
    rw [emit, emit, Multiset.map_map, Multiset.map_map] at hm
    have hrows : v.rows = w.rows := Multiset.map_injective (E.tile_inj n) hm
    have hn : v.rows ≠ 0 := by
      intro h
      have := E.emit_ne _ v
      simp [emit, h] at this
    have hb : A.bits ⟨k, n, f⟩ = A.bits ⟨k, n, g⟩ :=
      (Knit.existsUnique_valid v.valid.bal v.valid.roots.le hn).unique v.valid (by
        rw [hrows]; exact w.valid)
    exact congrArg _ (A.bits_inj n hb).2
  inj j v w e := by
    exact Knit.Cfg.ext _ (Multiset.map_injective (f := E.decorate j)
      (fun _ _ he => E.tile_inj j.index (congrArg E.tile he)) e)
variable {n : Index s}
private theorem each {x : Terminals n → Bool} {V : Type} [Finite V]
    (f : V → (E.kit n).R)
    (h : (E.kit n).Valid x (Multiset.tab f)) (i : Slots n) (b : Fin (tape s)) :
    ∃! a : V, E.slot ⟨n, f a⟩ = i ∧ E.position ⟨n, f a⟩ = some b := by
  obtain ⟨G, hm⟩ := h.exists_match rfl
  simp_rw [E.slot_position]
  exact (h.sound rfl hm).2.each _
theorem position_sum {x : Terminals n → Bool} {m : Multiset (E.kit n).R}
    (h : (E.kit n).Valid x m) {M : Type} [AddCommMonoid M]
    (b : Fin (tape s)) (q : Slots n → Bool → M) :
    (m.map fun r =>
      if E.position ⟨n, r⟩ = some b then
        q (E.slot ⟨n, r⟩) ((E.kit n).bit r) else 0).sum =
      ∑ i, q i (x (terminal n (i, b))) := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  rw [Multiset.map_tab, Multiset.sum_tab]
  calc
    _ = ∑ a, ∑ i : Slots n, if E.slot ⟨n, f a⟩ = i ∧ E.position ⟨n, f a⟩ = some b then
          q i ((E.kit n).bit (f a)) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single_of_mem (E.slot ⟨n, f a⟩) (Finset.mem_univ _)]
        · simp
        · exact fun i _ hi => if_neg fun e => hi e.1.symm
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        obtain ⟨a, ha, hu⟩ := E.each f h i b
        rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _), if_pos ha]
        · rw [Knit.exposes_tab.mp h.exposes a _ ((E.slot_position ..).mp ha)]
        · exact fun c _ hc => if_neg fun e => hc (hu c e)
theorem anchor_sum (j : A.Job) (v : E.State j)
    {M : Type} [AddCommMonoid M] (g : A.Packet → M) :
    Jobs.total (fun r => if E.Anchor (E.tile r) then g (E.packet r) else 0) (E.emit j v) =
      ∑ i, g (j.packets i) := by
  refine Eq.trans ?_ (E.position_sum v.valid (first s) (fun i _ => g (j.packets i)))
  change ((v.rows.map (E.decorate j)).map _).sum = _
  rw [Multiset.map_map]
  congr 2
  funext r
  simp only [Function.comp_apply, packet, tile, decorate, Anchor]
  split <;> simp_all
public abbrev Query (s : Scale) := Fin (tape s) × Bool
public abbrev Token (s : Scale) := Index s × Query s
public def addressEmb (n : Index s) : Slots n ↪ Index s := Fin.castLEEmb n.isLt
public def address (t : E.Tile) := addressEmb _ (E.slot t)
public def vote (z a : Bool) : ℤ := if z = a then 1 else 0
public def ballot (r : E.Row) (q : Query s) : ℤ :=
  (if E.position (E.tile r) = some q.1 then vote q.2 (E.tileBit (E.tile r)) else 0) -
  (if E.Anchor (E.tile r) then vote q.2 (A.word (E.key r) (E.packet r) q.1) else 0)
public def token (r : E.Row) (q : Token s) : ℤ :=
  if q.1 = E.address (E.tile r) then E.ballot r q.2 else 0
private theorem token_jobs (j : A.Job)
    {x : Terminals j.index → Bool} {m : Multiset (E.kit j.index).R}
    (h : (E.kit j.index).Valid x m)
    (k : Index s) (b : Fin (tape s)) (z : Bool) :
    Jobs.total (fun r => E.token r (k, b, z)) (m.map (E.decorate j)) =
    ∑ i : Slots j.index, if k = addressEmb _ i then
      vote z (x (terminal _ (i, b))) -
      vote z (A.bits j (terminal _ (i, b))) else 0 := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  have ho := E.position_sum h b fun i z' => if k = addressEmb _ i then vote z z' else 0
  have he := E.position_sum h (first s) fun i _ =>
    if k = addressEmb _ i then vote z (A.bits j (terminal _ (i, b))) else 0
  simp only [Multiset.map_tab, Multiset.sum_tab] at ho he
  refine Eq.trans ?_ ((congrArg₂ (· - ·) ho he).trans ?_)
  · rw [← Finset.sum_sub_distrib]
    change (Multiset.map (fun r => E.token r (k, b, z)) (Multiset.map (E.decorate j) (Multiset.tab f))).sum = _
    simp only [Multiset.map_tab, Multiset.sum_tab]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [token, ballot, decorate, packet, tile, key, tileBit, Anchor, A.bits_terminal]
    simp only [address]
    by_cases ha : k = addressEmb j.index (E.slot ⟨j.index, f a⟩)
    · by_cases hh : E.position ⟨j.index, f a⟩ = some (first s) <;> simp [ha, hh]; rfl
    · simp [ha]
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> simp
public def TokensPass (m : Multiset E.Row) :=
  ∀ q, Jobs.total (fun r => E.token r q) m ≤ 0
theorem tokens_iff (j : A.Job)
    {x : Terminals j.index → Bool} {m : Multiset (E.kit j.index).R}
    (h : (E.kit j.index).Valid x m) :
    E.TokensPass (m.map (E.decorate j)) ↔ x = A.bits j := by
  constructor
  · intro hpass
    funext t
    obtain ⟨⟨i, b⟩, rfl⟩ := (terminal _).surjective t
    have := hpass (addressEmb _ i, b, x (terminal _ (i, b)))
    rw [E.token_jobs j h] at this
    simp only [EmbeddingLike.apply_eq_iff_eq] at this
    by_contra hn
    simp [vote, hn] at this
  · intro e
    rintro ⟨k, b, z⟩
    rw [E.token_jobs j h, e]
    simp
public def tint (n : Index s) (o : Socket (E.kit n).K) : Socket E.Color :=
  (⟨n, o.1⟩, ⟨n, o.2⟩)
public def socket (t : E.Tile) (p : Port) :=
  E.tint _ ((E.kit t.1).sock t.2 p)
public def root (t : E.Tile) : ℤ :=
  if (E.kit t.1).terminal t.2 = some ⟨0, (E.kit t.1).pos⟩ then 1 else 0
theorem root_nonneg (t : E.Tile) : 0 ≤ E.root t := by
  unfold root; split <;> decide
public abbrev roots := Jobs.total (fun r => E.root (E.tile r))
public abbrev Balanced := Bal (E.socket ∘ E.tile)
variable {V : Type} [Fintype V]
theorem bal_iff (g : V → E.Row) (f : V → (E.kit n).R)
    (he : ∀ a, E.tile (g a) = ⟨n, f a⟩) :
    E.Balanced (Multiset.tab g) ↔ Bal (E.kit n).sock (Multiset.tab f) := by
  rw [Balanced, Bal, Bal, sockets_tab, sockets_tab,
      ← inBal_map (s := Multiset.tab (onPorts (E.kit n).sock f)) (E.tint n) (fun _ => rfl) ?_,
      Multiset.map_tab]
  · unfold onPorts
    simp only [Function.comp_apply, he]
    rfl
  · rintro ⟨_, _⟩ ⟨_, _⟩ e; cases e; rfl
theorem roots_eq (g : V → E.Row) (f : V → (E.kit n).R)
    (he : ∀ a, E.tile (g a) = ⟨n, f a⟩) :
    E.roots (Multiset.tab g) = (E.kit n).roots (Multiset.tab f) := by
  rw [Knit.roots, Multiset.map_tab, Multiset.count_tab,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  change ((Multiset.tab g).map _).sum = _
  rw [Multiset.map_tab, Multiset.sum_tab]
  simp only [he]
  simp only [root, ← Finset.sum_filter]
  simp
theorem balanced_emit (j : A.Job) (v : E.State j) : E.Balanced (E.emit j v) := by
  rcases v with ⟨m, h⟩
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [emit, Multiset.map_tab]
  exact (E.bal_iff _ f (fun _ => rfl)).mpr h.bal
theorem roots_emit (j : A.Job) (v : E.State j) : E.roots (E.emit j v) = 1 := by
  rcases v with ⟨m, h⟩
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [emit, Multiset.map_tab]
  rw [E.roots_eq _ f (fun _ => rfl), h.roots, Int.ofNat_one]
public abbrev Local := Socket E.Color ⊕ Token s
public def check (r : E.Row) : E.Local → ℤ :=
  Sum.elim (socketCharge (E.socket ∘ E.tile) r) (E.token r)
public def Good (m : Multiset E.Row) :=
  ∀ c : E.Local, Jobs.total (fun r => E.check r c) m ≤ 0
theorem good_iff (m : Multiset E.Row) : E.Good m ↔ E.Balanced m ∧ E.TokensPass m := by
  rw [Balanced, ← socketCharge_le_iff]
  obtain ⟨V, _, g, rfl⟩ := Multiset.exists_tab m
  simp only [Good, Sum.forall, check, Sum.elim_inl, Sum.elim_inr, TokensPass, Jobs.total,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, Multiset.map_tab, Multiset.sum_tab,
    Finset.sum_apply]
  refine and_congr_right fun _ => forall_congr' fun q => ?_
  change (∑ i, E.token (g i) q) ≤ 0 ↔ (Multiset.map (fun r => E.token r q) (Multiset.tab g)).sum ≤ 0
  simp only [Multiset.map_tab, Multiset.sum_tab]
theorem good_emit (j : A.Job) (v : E.State j) : E.Good (E.emit j v) :=
  (E.good_iff _).mpr ⟨E.balanced_emit _ _, (E.tokens_iff j v.valid).mpr rfl⟩
theorem decode (w : A.Worker) (m : Multiset E.Row) (hne : m ≠ 0)
    (hp : ∀ r ∈ m, E.tag r = w) (hr : E.roots m ≤ 1) (hg : E.Good m) :
    ∃ j, A.worker j = w ∧ ∃ v, E.emit j v = m := by
  rcases w with ⟨k, n⟩
  obtain ⟨V, _, g, rfl⟩ := Multiset.exists_tab m
  obtain ⟨hb, ht⟩ := (E.good_iff _).mp hg
  have htag (a) := hp (g a) (Multiset.mem_tab.mpr ⟨a, rfl⟩)
  choose f hf using show ∀ a, ∃ r, E.tile (g a) = ⟨n, r⟩ from by
    intro a
    have he : (E.tile (g a)).1 = n := congrArg Prod.snd (htag a)
    subst n; exact ⟨_, rfl⟩
  rw [E.roots_eq g f hf] at hr
  obtain ⟨x, hx⟩ := (Knit.existsUnique_valid ((E.bal_iff g f hf).mp hb)
    (by omega) (by simpa [← Multiset.card_eq_zero] using hne)).exists
  choose pick _ hpick using fun i => E.each f hx i (first s)
  let j : A.Job := ⟨k, n, fun i => E.packet (g (pick i))⟩
  have decorated : (Multiset.tab f).map (E.decorate j) = Multiset.tab g := by
    rw [Multiset.map_tab]
    refine congrArg Multiset.tab (funext fun a => Subtype.ext
      (Prod.ext (Prod.ext (congrArg Prod.fst (htag a)).symm (hf a).symm) ?_))
    let t : E.Tile := ⟨n, f a⟩
    change (if E.Anchor t then E.packet (g (pick (E.slot t))) else A.blank) = E.packet (g a)
    split
    · rename_i ha; rw [← hpick (E.slot t) a ⟨rfl, ha⟩]
    · rename_i ha
      refine ((g a).property ?_).symm
      change ¬ E.Anchor (E.tile (g a))
      rw [hf]; exact ha
  have bits := (E.tokens_iff j hx).mp (by rw [decorated]; exact ht)
  subst x
  exact ⟨j, rfl, ⟨_, hx⟩, decorated⟩
end Stage
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
variable {flavor : Flavor} [Working flavor]
open Classical
private theorem total_at {X C : Type} (q : X → C → ℤ) (m : Multiset X) (c : C) :
    Jobs.total q m c = Jobs.total (fun r => q r c) m := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  change (Multiset.map q (Multiset.tab f)).sum c = (Multiset.map (fun r => q r c) (Multiset.tab f)).sum
  simp only [Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]
private theorem total_mix {X : Type} (p q : X → ℤ) (a : ℤ) (m : Multiset X) :
    Jobs.total (fun r => p r + a * q r) m = Jobs.total p m + a * Jobs.total q m := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  change (Multiset.map (fun r => p r + a * q r) (Multiset.tab f)).sum = (Multiset.map p (Multiset.tab f)).sum + a * (Multiset.map q (Multiset.tab f)).sum
  simp [Multiset.map_tab, Multiset.sum_tab, Finset.sum_add_distrib, Finset.mul_sum]
namespace Stage
variable {s : Scale} {A : Starter s} (E : Stage A)
public def post (r : E.Row) : A.Public → ℤ :=
  if E.Anchor (E.tile r) then postAt (E.packet r).1 (E.packet r).2.val else 0
public def unitCharge (r : E.Row) : ℤ :=
  if E.Anchor (E.tile r) then 1 else 0
public def fee (t : E.Tile) := (E.kit t.1).charge t.2
public def score (t : E.Tile) := (E.kit t.1).wt t.2
public def mix (r : E.Row) (d : E.C.D) (a : ℤ) :=
  E.fee (E.tile r) d + a * E.post r A.hot
public abbrev aggregate := Jobs.aggregate E.emit
variable (p : A.Profile) (v : Jobs.Choices E.State p)
theorem total_post (c : A.Public) :
    Jobs.total (fun r => E.post r c) (E.aggregate p v) = A.net p c := by
  rw [← total_at, aggregate, Jobs.aggregate, map_sum]
  refine congrFun (Finset.sum_congr rfl fun j _ => ?_) c
  exact E.anchor_sum _ (v j) (fun a => postAt a.1 a.2.val)
theorem total_unit :
    Jobs.total E.unitCharge (E.aggregate p v) = (Capsule.volume p : ℤ) := by
  rw [aggregate, Jobs.aggregate, map_sum, Capsule.volume, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa [Capsule.length] using! E.anchor_sum _ (v j) (fun _ => (1:ℤ))
theorem total_fee :
    Jobs.total (fun r => E.fee (E.tile r)) (E.aggregate p v) = E.cost p v := by
  rw [aggregate, Jobs.aggregate, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (((v j).rows.map _).map _).sum = _
  rw [Multiset.map_map]
  rfl
theorem total_blend (d : E.C.D) (a : ℤ) :
    Jobs.total (fun r => E.mix r d a) (E.aggregate p v) =
      E.cost p v d + a * A.temperature p := by
  unfold mix
  rw [total_mix, total_post, ← total_at, total_fee]
  rfl
local instance colorFinite : Finite E.Color := by
  let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
  exact inferInstance
public abbrev Small := Option E.C.D
public abbrev Coord := A.Public ⊕ E.Small ⊕ A.Key ⊕ (A.Worker × E.Local)
public def tax (r : E.Row) (d : E.Small) : ℤ :=
  d.elim (E.unitCharge r) (fun a => E.mix r a (E.gate.slope a))
public def offset (d : E.Small) : ℤ :=
  - d.elim (quota s : ℤ) E.gate.limit
public def perKey (r : E.Row) := postAt (E.key r) (E.root (E.tile r))
public def perWorker (r : E.Row) (u : A.Worker × E.Local) :=
  if u.1 = E.tag r then E.check r u.2 else 0
public abbrev output : Soup s where
  Row := E.Row
  Coord := E.Coord
  Key := A.Key
  key := E.key
  cap := volume s * s.B 1
  charge r := Sum.elim (E.post r)
    (Sum.elim (E.tax r) (Sum.elim (E.perKey r) (E.perWorker r)))
  extCharge a b := Sum.elim (A.publicExt a b) (Sum.elim (once s E.offset a) 0)
  threshold := Sum.elim A.publicThreshold (Sum.elim (fun _ => false)
    (Sum.elim (fun _ => true) (fun _ => false)))
  exp r := E.mix r E.gate.τ 1
  weight r := E.score (E.tile r)
  weight_bound r := (E.kit _).cheap (E.tile r).2
theorem small : E.output.SmallB := by
  change volume s * s.B 1 ≤ s.N * s.B (peak - gap / 10)
  unfold volume
  rw [mul_assoc, ← s.B_add]
  exact Nat.mul_le_mul_left _ (s.B_mono (by
    have hsub := Scale.peak_sub_gap_add_le (a := 10) (b := 2) (k := 1)
      (by decide) (by decide) (by decide) (by decide) (by have := ten_pow_pos 800; omega)
    simpa [recutIndex] using hsub))
public def ChargesOK (x : s.Input) (m : Multiset E.Row) :=
  ∀ c, E.output.charges m c + ∑ a, E.output.extCharge a (x a) c ≤
    (E.output.threshold c).toNat
theorem charges_iff (x : s.Input) (m : Multiset E.Row) :
    E.ChargesOK x m ↔
      (∀ c, Jobs.total (fun r => E.post r c) m + ∑ a, A.publicExt a (x a) c ≤
        (A.publicThreshold c).toNat) ∧
      (∀ d, Jobs.total (fun r => E.tax r d) m + E.offset d ≤ 0) ∧
      (∀ k, Jobs.total (fun r => E.perKey r k) m ≤ 1) ∧
      ∀ u, Jobs.total (fun r => E.perWorker r u) m ≤ 0 := by
  change (∀ c, Jobs.total E.output.charge m c + _ ≤ _) ↔ _
  simp_rw [total_at]
  simp only [Coord, Sum.forall, Sum.elim_inl, Sum.elim_inr, sum_once, Pi.zero_apply,
    Finset.sum_const_zero, add_zero]
  rfl
theorem total_worker (m : Multiset E.Row) (w : A.Worker) (c : E.Local) :
    Jobs.total (fun r => E.perWorker r (w, c)) m =
      Jobs.total (fun r => E.check r c) (Jobs.fiber E.tag m w) := by
  have hq : Jobs.total (fun r => E.perWorker r (w, c)) m = (m.map (fun r => E.perWorker r (w, c))).sum := rfl
  rw [hq]
  have hq2 : Jobs.total (fun r => E.check r c) (Jobs.fiber E.tag m w) = ((Jobs.fiber E.tag m w).map (fun r => E.check r c)).sum := rfl
  have hf : Jobs.fiber E.tag m w = m.filter (fun x => E.tag x = w) := by simp only [Jobs.fiber, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; convert Multiset.filter_congr fun _ _ => Iff.rfl
  rw [hq2, hf, sum_filter_post]
  congr 1; refine Multiset.map_congr rfl fun r _ => ?_
  by_cases h : E.tag r = w
  · simp [perWorker, h]
  · simp [perWorker, h, Ne.symm h]
private theorem roots_fiber (m : Multiset E.Row) (w : A.Worker) :
    E.roots (Jobs.fiber E.tag m w) ≤ Jobs.total (fun r => E.perKey r w.1) m := by
  change (Multiset.map _ ((Jobs.fiber E.tag m w))).sum ≤ (Multiset.map (fun r => E.perKey r w.1) m).sum
  have hf : Jobs.fiber E.tag m w = m.filter (fun x => E.tag x = w) := by simp only [Jobs.fiber, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; convert Multiset.filter_congr fun _ _ => Iff.rfl
  rw [hf, sum_filter_post]
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [Multiset.map_tab, Multiset.sum_tab, perKey, postAt_apply]
  refine Finset.sum_le_sum fun a _ => ?_
  split
  · rename_i h; subst w; simp [tag]
  · split
    · exact E.root_nonneg _
    · exact le_rfl
theorem localize (x : s.Input) (m : Multiset E.Row) (h : E.output.Valid x m)
    (w : A.Worker) (hne : Jobs.fiber E.tag m w ≠ 0) :
    ∃ j, A.worker j = w ∧ ∃ v, E.emit j v = Jobs.fiber E.tag m w := by
  obtain ⟨_, _, hk, hw⟩ := (E.charges_iff x m).mp h.charges
  exact E.decode w _ hne (fun _ hr => ((Jobs.mem_fiber _).mp hr).2)
    ((E.roots_fiber ..).trans (hk _))
    (fun c => (E.total_worker m w c) ▸ hw (w, c))
theorem worker_checks (hd : Jobs.Distinct A.worker p) (u : A.Worker × E.Local) :
    Jobs.total (fun r => E.perWorker r u) (E.aggregate p v) ≤ 0 := by
  rcases u with ⟨w, c⟩
  rw [total_worker]
  by_cases h : ∃ j : p, A.worker j.val = w
  · obtain ⟨j, rfl⟩ := h
    rw [aggregate, E.faithful.read hd]
    exact E.good_emit _ _ _
  · rw [aggregate, E.faithful.read_miss _ _ _ (not_exists.mp h), map_zero]
private theorem key_job (k : A.Key) (j : A.Job) (t : E.State j) :
    Jobs.total (fun r => E.perKey r k) (E.emit j t) =
      if k = j.key then 1 else 0 := by
  obtain ⟨V, _, f, hf⟩ := Multiset.exists_tab (E.emit j t)
  have hk (a : V) : E.key (f a) = j.key :=
    congrArg Prod.fst (E.emit_tagged j t _ (hf ▸ Multiset.mem_tab.mpr ⟨a, rfl⟩))
  rw [← E.roots_emit j t, ← hf]
  have hq : ∀ (g : E.Row → ℤ) (l : Multiset E.Row), Jobs.total g l = (l.map g).sum := fun _ _ => rfl
  change (Multiset.map (fun r => E.perKey r k) (Multiset.tab f)).sum = if k = j.key then (Multiset.map _ (Multiset.tab f)).sum else 0
  simp only [perKey, Multiset.map_tab, Multiset.sum_tab, postAt_apply, hk]
  split <;> simp_all
theorem key_checks :
    (∀ k, Jobs.total (fun r => E.perKey r k) (E.aggregate p v) ≤ 1) ↔
      Jobs.Distinct Capsule.key p := by
  simp only [aggregate, Jobs.aggregate, map_sum, key_job, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le_one,
    Finset.card_le_one_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h _ _ e => h _ rfl e, fun h _ _ _ e f => h (e.symm.trans f)⟩
theorem tax_checks :
    (∀ d, Jobs.total (fun r => E.tax r d) (E.aggregate p v) + E.offset d ≤ 0) ↔
      Capsule.volume p ≤ quota s ∧ E.Accept p v := by
  simp only [Small, Option.forall, tax, offset, Option.elim_none, Option.elim_some,
    total_unit, total_blend, ← sub_eq_add_neg, sub_nonpos, Int.ofNat_le]
  rfl
theorem aggregate_charges (x : s.Input) (hd : Jobs.Distinct A.worker p) :
    E.ChargesOK x (E.aggregate p v) ↔ A.Allowed x p ∧ E.Accept p v := by
  rw [charges_iff, key_checks, tax_checks]
  simp_rw [total_post]
  exact ⟨fun ⟨a, ⟨vol, h⟩, d, _⟩ => ⟨⟨d, vol, a⟩, h⟩, fun ⟨hp, h⟩ =>
    ⟨hp.admits, ⟨hp.volume, h⟩, hp.distinct, E.worker_checks _ _ hd⟩⟩
theorem aggregate_size :
    (E.aggregate p v).card = ∑ j : p, (v j).rows.card := by
  simp [aggregate, Jobs.aggregate, Multiset.card_sum, emit]
theorem aggregate_exponent :
    E.output.exponent (E.aggregate p v) = E.exponent p v :=
  (E.total_blend p v _ _).trans (by rw [one_mul, add_comm]; rfl)
theorem aggregate_valid (x : s.Input) (hd : Jobs.Distinct A.worker p) :
    E.output.Valid x (E.aggregate p v) ↔ A.Allowed x p ∧ E.Accept p v := by
  refine ⟨fun hv => (E.aggregate_charges p v x hd).mp hv.charges, fun h => ?_⟩
  obtain ⟨hs, hl, hu⟩ := E.bounds h.1 h.2
  exact ⟨(E.aggregate_size p v).trans_le hs,
    hl.trans_eq (E.aggregate_exponent p v).symm,
    (E.aggregate_exponent p v).trans_le hu,
    (E.aggregate_charges p v x hd).mpr h⟩
theorem aggregate_term :
    E.output.term (E.aggregate p v) = E.term p v := by
  rw [Soup.term, aggregate_exponent, aggregate, Jobs.aggregate,
      Starter.weights_sum, term]
  refine congrArg (_ * ·) (congrArg Int.cast (Finset.prod_congr rfl fun j _ => ?_))
  rw [Soup.weights, emit, Multiset.map_map]
  rfl
theorem value_eq (x : s.Input) :
    E.output.val x = E.value x := by
  refine (E.faithful.tally _ _ (A.Allowed x) E.Accept (E.localize x)
    (fun p h _ _ e => h.distinct (congrArg Prod.fst e))
    (fun p hd v => E.aggregate_valid p v x hd)).trans ?_
  refine finsum_congr fun p => ?_
  rw [bundle_eq]
  exact finsum_congr fun _ => E.aggregate_term _ _
open Codec
public abbrev w (s : Scale) := s.B 30000
public abbrev budget (s : Scale) := s.B (10^600)
public abbrev rawCodec : Codec E.Raw :=
  (A.data.key.prod (tiny E.Tile)).prod A.packetCodec
public abbrev rowCodec : Codec E.Row := E.rawCodec.subtype E.Allowed
public abbrev workerCodec (A : Starter s) := A.data.key.prod (tiny (Index s))
public abbrev localCodec : Codec E.Local :=
  ((tiny E.Color).prod (tiny E.Color)).sum
    ((tiny (Index s)).prod (tiny (Query s)))
public abbrev coordCodec : Codec E.Coord :=
  A.publicCodec.sum ((tiny E.Small).sum
    (A.data.key.sum ((workerCodec A).prod E.localCodec)))
private theorem short {X : Type} [Finite X]
    (h : Nat.card X ≤ 2 ^ s.B 20000) :
    (tiny X).Fast (w s) (s.B 21000) := by
  have hlen : Nat.clog 2 (Nat.card X) ≤ s.B 20000 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr h
  exact (fast_tiny _).mono (by
    calc
      (Nat.clog 2 (Nat.card X) + 3) * 3 ≤ 12 * s.B 20000 := by have := s.B_pos 20000; omega
      _ ≤ s.B 1 * s.B 20000 := Nat.mul_le_mul_right _
        (s.lit_le_B ((by decide : 12 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) le_rfl)
      _ = s.B 20001 := (s.B_add 1 20000).symm
      _ ≤ s.B 21000 := s.B_mono (by omega))
private theorem short_sigma {F : Index s → Type} [∀ n, Finite (F n)]
    (h : ∀ n, Nat.card (F n) ≤ 2 ^ s.B 10100) :
    Nat.card (Sigma F) ≤ 2 ^ s.B 20000 := by
  rw [Nat.card_sigma]
  refine (Finset.sum_le_sum (fun n _ => h n)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hpl : packetLimit s ≤ 2 ^ s.B 10100 := by
    change s.B (10^960) ≤ _
    rw [s.B_eq]
    exact Nat.pow_le_pow_right (by decide) (by
      have h1 : 10^960 ≤ s.T := s.lit_le_T (ten_pow_le_horizon (by decide))
      calc
        10^960 * s.T ≤ s.T * s.T := Nat.mul_le_mul_right _ h1
        _ = s.T ^ 2 := (pow_two s.T).symm
        _ ≤ s.B 1 := (s.T_pow_lt_B1 ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))).le
        _ ≤ s.B 10100 := s.B_mono (by omega))
  exact (Nat.mul_le_mul_right _ hpl).trans (by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (s.B_add_le (i := 10100) (j := 10100) (k := 20000) (by omega) (by omega)))
private theorem tile_fast : (tiny E.Tile).Fast (w s) (s.B 21000) :=
  short (short_sigma (fun n => (E.C.tiny n).records))
private theorem tile_len : (tiny E.Tile).len ≤ max 4 (w s) :=
  (E.tile_fast.len_le.trans (s.B_mono (by omega : 21000 ≤ 30000))).trans (le_max_right ..)
private theorem small_card : Nat.card E.Small ≤ s.B 2 := by
  let := Fintype.ofFinite E.C.D
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  exact (Nat.add_le_add E.C.dim le_rfl).trans
    (s.B_add_lit_le ((by decide : 1 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) le_rfl)
private theorem query_card : Fintype.card (Query s) ≤ s.B (10^240) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  calc
    tape s * 2 ≤ s.B (10^230) * s.B 1 := Nat.mul_le_mul_left _ (s.two_le_B le_rfl)
    _ = s.B (10^230 + 1) := (s.B_add _ _).symm
    _ ≤ s.B (10^240) := s.B_mono (by
      have := add_ten_pow_le (a := 230) (b := 230) (c := 240) (by decide) (by decide)
      have := ten_pow_pos 230; omega)
private theorem widen : width s ≤ w s := s.B_mono (by omega : 1000 ≤ 30000)
private theorem coord_fast : E.coordCodec.Fast (w s) (budget s) := by
  have C : (tiny E.Color).Fast (w s) (s.B 21000) := by
    let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
    exact short (short_sigma (fun n => (E.C.tiny n).alphabet))
  have I : (tiny (Index s)).Fast (w s) (s.B 21000) :=
    short (by
      rw [Nat.card_fin]
      change s.B (10^960) ≤ _
      rw [s.B_eq]
      exact Nat.pow_le_pow_right (by decide) (by
        have h1 : 10^960 ≤ s.T := s.lit_le_T (ten_pow_le_horizon (by decide))
        calc
          10^960 * s.T ≤ s.T ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ h1
          _ ≤ s.B 1 := (s.T_pow_lt_B1 ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))).le
          _ ≤ s.B 20000 := s.B_mono (by omega)))
  have D : (tiny E.Small).Fast (w s) (s.B 21000) :=
    short (E.small_card.trans ((s.B_mono (by decide : 2 ≤ 20000)).trans Nat.lt_two_pow_self.le))
  have Q : (tiny (Query s)).Fast (w s) (s.B 21000) :=
    short (by
      rw [Nat.card_eq_fintype_card]
      refine (query_card (s := s)).trans ?_
      rw [s.B_eq]
      exact Nat.pow_le_pow_right (by decide) (by
        have h1 : 10^240 ≤ s.T := s.lit_le_T (ten_pow_le_horizon (by decide))
        calc
          10^240 * s.T ≤ s.T ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ h1
          _ ≤ s.B 1 := (s.T_pow_lt_B1 ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))).le
          _ ≤ s.B 20000 := s.B_mono (by omega)))
  have L := (C.prod C).sum (I.prod Q)
  have K := A.data.key_fast.widen widen
  exact ((A.public_fast.widen widen).sum (D.sum (K.sum ((K.prod I).prod L)))).mono (by
    have h1 : s.B 21000 ≤ s.B (10^210) :=
      s.B_mono (le_trans (by omega : 21000 ≤ 10^5) (ten_pow_le (a := 5) (b := 210) (by decide)))
    have h2 : fuel s ≤ s.B (10^210) := s.B_mono (ten_pow_le (a := 200) (b := 210) (by decide))
    have hp : 1 ≤ s.B (10^210) := s.B_pos (10^210)
    have hKL : 3 * (s.B 21000 + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1)) + 5) + 5 ≤ 60 * s.B (10^210) := by omega
    have hKprod : fuel s + s.B 21000 + 1 +
        (3 * (s.B 21000 + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1)) + 5) + 5) + 1 ≤ 70 * s.B (10^210) := by omega
    calc
      _ ≤ 1000 * s.B (10^210) := by omega
      _ ≤ budget s := s.mul_B_le_ten ((by omega : 1000 ≤ 10^3).trans (ten_pow_le_horizon (by decide))) (by decide))
private theorem threshold_easy :
    Bit (w s) E.coordCodec.src (budget s) E.output.threshold := by
  exact (((A.data.threshold_easy.widen widen).sumElim (.const (k := 0) _)).sumElim
    ((Bit.const (k := 0) _).sumElim
      ((Bit.const (k := 0) _).sumElim (.const (k := 0) _)))).mono (by
        have h1 : fuel s ≤ s.B (10^210) := s.B_mono (ten_pow_le (by decide))
        have hp : 1 ≤ s.B (10^210) := s.B_pos (10^210)
        calc
          _ ≤ 10 * s.B (10^210) := by omega
          _ ≤ budget s := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
private theorem row_fast : E.rowCodec.Fast (w s) (budget s) := by
  have F := ((A.data.key_fast.widen widen).prod E.tile_fast).prod (A.packet_fast.widen widen)
  have h := Easy.id (w := w s) (k := 0) E.rawCodec
  refine (F.subtype (((h.fst.snd.gate_test E.tile_len E.Anchor).not).imp
    (h.snd.eq_const A.blank))).mono ?_
  rw [Nat.mul_zero]
  have hpk : A.packetCodec.len ≤ s.B (10^225) := A.packet_fast.len_le
  have h1 : fuel s ≤ s.B (10^225) := s.B_mono (ten_pow_le (by decide))
  have h2 : s.B 21000 ≤ s.B (10^225) :=
    s.B_mono (le_trans (by omega : 21000 ≤ 10^5) (ten_pow_le (a := 5) (b := 225) (by decide)))
  have hp : 1 ≤ s.B (10^225) := s.B_pos (10^225)
  calc
    _ ≤ 20 * s.B (10^225) := by omega
    _ ≤ budget s := s.mul_B_le_ten ((by decide : 20 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide)
private theorem key_easy {k} : A.data.key.Easy (w s) E.rowCodec.src k E.key :=
  (Easy.id E.rowCodec).val.fst.fst
private theorem packet_easy {k} : A.packetCodec.Easy (w s) E.rowCodec.src k E.packet :=
  (Easy.id E.rowCodec).val.snd
private theorem tile_easy : (tiny E.Tile).Easy (w s) E.rowCodec.src 0 E.tile :=
  (Easy.id E.rowCodec).val.fst.snd
private theorem anchor_easy :
    Test (w s) E.rowCodec.src 1 (fun r => E.Anchor (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_test E.tile_len E.Anchor
private theorem any_tile {X : Type} {c : Codec X} (f : E.Tile → X) :
    c.Easy (w s) E.rowCodec.src 1 (fun r => f (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_easy (d := c) E.tile_len f
private theorem any_amount (f : E.Tile → ℤ) :
    Digits (w s) E.rowCodec.src 1 (fun r => f (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_digits E.tile_len f
private theorem post_emits :
    A.publicCodec.Emits (w s) E.rowCodec.src (s.B (10^250)) E.post :=
  (Emits.ite E.anchor_easy (A.posting E.packet_easy) (Emits.zero (k := 0))).mono (by
    have h1 : 1 ≤ s.B (10^220) := s.B_pos (10^220)
    have ham : amountFuel s = s.B (10^220) := rfl
    calc
      _ ≤ 5 * s.B (10^220) := by omega
      _ ≤ s.B (10^250) := s.mul_B_le_ten ((by decide : 5 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
private theorem mix_fast (d : E.C.D) {a : ℤ} (ha : |a| ≤ 1) :
    Digits (w s) E.rowCodec.src (s.B (10^300)) (fun r => E.mix r d a) ∧
      ∀ r, (E.mix r d a).natAbs ≤ 2 ^ s.B (10^270) := by
  have hm (r : E.Row) : (a * E.post r A.hot).natAbs ≤ 2 ^ s.B (10^260) := by
    have : a.natAbs ≤ 1 := by simpa [← Int.ofNat_le]
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul this (E.post_emits.bound_two r A.hot)).trans
      (by rw [one_mul]; exact Nat.pow_le_pow_right (by decide) (s.B_add_B_le_ten (a := 250) (b := 250) (c := 260) (by decide) (by decide)))
  have hf (t : E.Tile) : (E.fee t d).natAbs ≤ 2 ^ s.B 1 := by
    rw [← Int.ofNat_le, Int.natCast_natAbs, Int.natCast_pow]
    exact (E.C.tiny _).charge t.2 d
  have h (r) : (E.mix r d a).natAbs ≤ 2 ^ s.B (10^270) := by
    refine (Int.natAbs_add_le ..).trans ?_
    have h1 : 2 ^ s.B 1 ≤ 2 ^ s.B (10^260) := Nat.pow_le_pow_right (by decide) (s.B_mono (ten_pow_pos 260))
    calc
      (E.fee (E.tile r) d).natAbs + (a * E.post r A.hot).natAbs
          ≤ 2 * 2 ^ s.B (10^260) := by have := hm r; have := hf (E.tile r); omega
      _ = 2 ^ (s.B (10^260) + 1) := (pow_succ' ..).symm
      _ ≤ 2 ^ s.B (10^270) := Nat.pow_le_pow_right (by decide)
          (s.B_add_lit_le ((by decide : 1 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))
            (by have := add_ten_pow_le (a := 260) (b := 260) (c := 270) (by decide) (by decide); have := ten_pow_pos 260; omega))
  have hp := E.post_emits.eval (Easy.const (k := 0) A.hot)
  refine ⟨((E.any_amount (E.fee · d)).add
    ((Digits.const (k := 0) a).mul hp _ hm) _ h).mono ?_, h⟩
  have hpl : A.publicCodec.len ≤ s.B (10^250) :=
    A.public_fast.len_le.trans (s.B_mono (ten_pow_le (a := 210) (b := 250) (by decide)))
  have hp250 : 1 ≤ s.B (10^250) := s.B_pos (10^250)
  have h250_270 : s.B (10^250) ≤ s.B (10^270) := s.B_mono (ten_pow_le (a := 250) (b := 270) (by decide))
  have h260_270 : s.B (10^260) ≤ s.B (10^270) := s.B_mono (ten_pow_le (a := 260) (b := 270) (by decide))
  have hp270 : 1 ≤ s.B (10^270) := s.B_pos (10^270)
  have hmul : s.B (10^250) * s.B (10^250) ≤ s.B (10^251) :=
    s.B_mul_B_le_ten (a := 250) (b := 250) (c := 251) (by decide) (by decide)
  have hmul2 : s.B (10^251) * s.B (10^250) ≤ s.B (10^252) :=
    s.B_mul_B_le_ten (a := 251) (b := 250) (c := 252) (by decide) (by decide)
  have h52_70 : s.B (10^252) ≤ s.B (10^270) := s.B_mono (ten_pow_le (a := 252) (b := 270) (by decide))
  have h51_70 : s.B (10^251) ≤ s.B (10^270) := s.B_mono (ten_pow_le (a := 251) (b := 270) (by decide))
  have hmul3 : s.B (10^270) * s.B (10^270) ≤ s.B (10^271) :=
    s.B_mul_B_le_ten (a := 270) (b := 270) (c := 271) (by decide) (by decide)
  have h70_71 : s.B (10^270) ≤ s.B (10^271) := s.B_mono (ten_pow_le (a := 270) (b := 271) (by decide))
  have hp271 : 1 ≤ s.B (10^271) := s.B_pos (10^271)
  have hev : Codec.Emits.evalCost A.publicCodec.len (s.B (10^250)) 0 ≤ 28 * s.B (10^253) := by
    unfold Codec.Emits.evalCost
    have ha : s.B (10^250) + s.B (10^250) + 2 ≤ 4 * s.B (10^250) := by omega
    have hb : A.publicCodec.len * (0 + s.B (10^250) + 2) + s.B (10^250) + 3 ≤ 7 * s.B (10^251) := by
      have h0 : 0 + s.B (10^250) + 2 ≤ 3 * s.B (10^250) := by omega
      have h1 : A.publicCodec.len * (0 + s.B (10^250) + 2) ≤ 3 * s.B (10^251) := by
        calc
          _ ≤ s.B (10^250) * (3 * s.B (10^250)) := Nat.mul_le_mul hpl h0
          _ = 3 * (s.B (10^250) * s.B (10^250)) := by ring
          _ ≤ 3 * s.B (10^251) := Nat.mul_le_mul_left 3 hmul
      have h250_51 : s.B (10^250) ≤ s.B (10^251) := s.B_mono (ten_pow_le (a := 250) (b := 251) (by decide))
      have hp251 : 1 ≤ s.B (10^251) := s.B_pos (10^251)
      omega
    have hc : (s.B (10^250) + s.B (10^250) + 2) *
        (A.publicCodec.len * (0 + s.B (10^250) + 2) + s.B (10^250) + 3) ≤ 28 * s.B (10^252) := by
      calc
        _ ≤ (4 * s.B (10^250)) * (7 * s.B (10^251)) := Nat.mul_le_mul ha hb
        _ = 28 * (s.B (10^251) * s.B (10^250)) := by ring
        _ ≤ 28 * s.B (10^252) := Nat.mul_le_mul_left 28 hmul2
    have hmul3' : s.B (10^252) * s.B (10^250) ≤ s.B (10^253) :=
      s.B_mul_B_le_ten (a := 252) (b := 250) (c := 253) (by decide) (by decide)
    exact (Nat.mul_le_mul (le_refl (s.B (10^250))) hc).trans (by
      calc
        s.B (10^250) * (28 * s.B (10^252)) = 28 * (s.B (10^252) * s.B (10^250)) := by ring
        _ ≤ 28 * s.B (10^253) := Nat.mul_le_mul_left 28 hmul3')
  have h53_70 : s.B (10^253) ≤ s.B (10^270) := s.B_mono (ten_pow_le (a := 253) (b := 270) (by decide))
  have hp253 : 1 ≤ s.B (10^253) := s.B_pos (10^253)
  have hmul_out : (0 + 2) * (0 + (28 * s.B (10^253) + 0 + 1) + 2) ≤ 62 * s.B (10^270) := by omega
  have hadd_out : (1 + (28 * s.B (10^253) + 2)) ≤ 31 * s.B (10^270) := by omega
  have hev' : Codec.Emits.evalCost A.publicCodec.len (s.B (10^250)) 0 ≤ 28 * s.B (10^270) :=
    hev.trans (Nat.mul_le_mul_left 28 h53_70)
  have hcost : s.B (10^270) + 2 ≤ 3 * s.B (10^270) := by omega
  have h260 : s.B (10^260) + 2 ≤ 3 * s.B (10^270) := by omega
  have hmid : 0 + Codec.Emits.evalCost A.publicCodec.len (s.B (10^250)) 0 + 3 * (s.B (10^260) + 2) ≤ 37 * s.B (10^270) := by omega
  have hprod1 : (s.B (10^260) + 2) * (0 + Codec.Emits.evalCost A.publicCodec.len (s.B (10^250)) 0 + 3 * (s.B (10^260) + 2)) ≤ 111 * s.B (10^271) := by
    calc
      _ ≤ (3 * s.B (10^270)) * (37 * s.B (10^270)) := Nat.mul_le_mul h260 hmid
      _ = 111 * (s.B (10^270) * s.B (10^270)) := by ring
      _ ≤ 111 * s.B (10^271) := Nat.mul_le_mul_left 111 hmul3
  have hinner : 1 + (s.B (10^260) + 2) * (0 + Codec.Emits.evalCost A.publicCodec.len (s.B (10^250)) 0 + 3 * (s.B (10^260) + 2)) + 2 ≤ 114 * s.B (10^271) := by omega
  have hmul4 : s.B (10^271) * s.B (10^270) ≤ s.B (10^272) :=
    s.B_mul_B_le_ten (a := 271) (b := 270) (c := 272) (by decide) (by decide)
  calc
    (s.B (10^270) + 2) * (1 + (s.B (10^260) + 2) * (0 + Codec.Emits.evalCost A.publicCodec.len (s.B (10^250)) 0 + 3 * (s.B (10^260) + 2)) + 2)
        ≤ (3 * s.B (10^270)) * (114 * s.B (10^271)) := Nat.mul_le_mul hcost hinner
    _ = 342 * (s.B (10^271) * s.B (10^270)) := by ring
    _ ≤ 342 * s.B (10^272) := Nat.mul_le_mul_left 342 hmul4
    _ ≤ s.B (10^300) := s.mul_B_le_ten (m := 342) (a := 272) (c := 300)
        ((by omega : 342 ≤ 10^3).trans (ten_pow_le_horizon (by decide))) (by decide)
private theorem tax_emits :
    (tiny E.Small).Emits (w s) E.rowCodec.src (s.B (10^300)) E.tax := by
  let := Fintype.ofFinite E.Small
  refine .dense ?_ ?_ ?_
  · rintro (_ | d)
    · exact (E.any_amount (fun t => if E.Anchor t then 1 else 0)).mono (s.B_pos _)
    · exact (E.mix_fast d (E.C.slope d)).1
  · rintro r (_ | d)
    · change (E.unitCharge r).natAbs ≤ _
      unfold unitCharge
      split
      · exact Nat.one_le_pow _ _ (by decide)
      · exact Nat.zero_le _
    · exact ((E.mix_fast d (E.C.slope d)).2 r).trans
        (Nat.pow_le_pow_right (by decide) (s.B_mono (ten_pow_le (by decide))))
  · rw [← Nat.card_eq_fintype_card]
    exact E.small_card.trans (s.B_mono (le_trans (by decide : 2 ≤ 10^1) (ten_pow_le (by decide))))
private theorem key_emits :
    A.data.key.Emits (w s) E.rowCodec.src 1 E.perKey := by
  refine .single E.key_easy (E.any_amount E.root) ?_ le_rfl
  intro r
  unfold root
  split <;> decide
private theorem ballot_emits :
    (tiny (Query s)).Emits (w s) E.rowCodec.src (s.B (10^250)) E.ballot := by
  refine .dense ?_ ?_ ((query_card (s := s)).trans (s.B_mono (ten_pow_le (by decide))))
  · intro q
    have hw := A.word_easy (E.key_easy (k := 0)) E.packet_easy q.1
    let f (p : E.Tile × Bool) :=
      (if E.position p.1 = some q.1 then vote q.2 (E.tileBit p.1) else 0)
        - if E.Anchor p.1 then vote q.2 p.2 else 0
    refine ((E.tile_easy.prod (easy_bool_iff.mpr hw)).gate_digits ?_ f).mono ?_
    · rw [len_prod, len_bool]
      have ht := E.tile_fast.len_le
      calc
        (tiny E.Tile).len + 1 ≤ s.B 21000 + 1 := by omega
        _ ≤ s.B 21001 := s.B_add_lit_le ((by decide : 1 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) le_rfl
        _ ≤ w s := s.B_mono (by omega)
        _ ≤ max 4 (w s) := le_max_right ..
    · rw [Nat.mul_zero]; exact s.B_pos _
  · intro r q
    refine le_trans ?_ (Nat.one_le_pow _ _ (by decide))
    unfold ballot vote
    split_ifs <;> decide
private theorem token_emits :
    ((tiny (Index s)).prod (tiny (Query s))).Emits
      (w s) E.rowCodec.src (s.B (10^250)) E.token := by
  apply (E.ballot_emits.tag ((E.any_tile E.address).mono (s.B_pos _))).congr
  intro r q
  unfold token
  split <;> simp_all
private theorem check_emits :
    E.localCodec.Emits (w s) E.rowCodec.src (s.B (10^260)) E.check := by
  refine ((emits_socketCharge (sock := E.socket ∘ E.tile)
    (fun p => E.any_tile (E.socket · p)) le_rfl).sumElim E.token_emits).mono ?_
  have hp : 1 ≤ s.B (10^250) := s.B_pos (10^250)
  calc
    _ ≤ 10 * s.B (10^250) := by omega
    _ ≤ s.B (10^260) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (a := 1) (by decide))) (by decide)
private theorem worker_emits :
    ((workerCodec A).prod E.localCodec).Emits (w s) E.rowCodec.src (s.B (10^260)) E.perWorker := by
  apply (E.check_emits.tag (u := E.tag)
    ((E.key_easy.prod (E.any_tile Sigma.fst)).mono (s.B_pos _))).congr
  intro r u
  unfold perWorker
  split <;> simp_all
private theorem charge_emits :
    E.coordCodec.Emits (w s) E.rowCodec.src (budget s) E.output.charge :=
  (E.post_emits.sumElim (E.tax_emits.sumElim (E.key_emits.sumElim E.worker_emits))).mono (by
    have h1 := s.B_mono (ten_pow_le (a := 250) (b := 300) (by decide))
    have h2 := s.B_mono (ten_pow_le (a := 260) (b := 300) (by decide))
    have hp := s.B_pos (10^300)
    calc
      _ ≤ 10 * s.B (10^300) := by omega
      _ ≤ budget s := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
private theorem once_emits {X : Type} [Finite X] {c : Codec X} (f : X → ℤ)
    (hf : ∀ x, (f x).natAbs ≤ 2 ^ s.B (10^200))
    (hc : Nat.card X ≤ s.B 2) :
    c.Emits (w s) (Soup.inputCodec s).src (s.B (10^220)) (fun p => once s f p.1) := by
  let := Fintype.ofFinite X
  have h : c.Emits (w s) (Soup.inputCodec s).src (s.B (10^200)) (fun _ => f) :=
    .dense (fun _ => .const _) (fun _ => hf) (by
      rw [← Nat.card_eq_fintype_card]; exact hc.trans (s.B_mono (le_trans (by decide : 2 ≤ 10^1) (ten_pow_le (by decide)))))
  refine (Emits.ite ((Easy.id (k := 0) _).fst.eq_const _) h (Emits.zero (k := 0))).mono ?_
  rw [len_word, Nat.card_fin]
  have hL := s.L_le_B_ten (c := 200) (by decide)
  have hp := s.B_pos (10^200)
  calc
    _ ≤ 10 * s.B (10^200) := by omega
    _ ≤ s.B (10^220) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)
private theorem aux_pow_mul (a b c d : ℕ) (h1 : b ≤ 2 ^ c) (h2 : a + c ≤ d) :
    2 ^ a * b ≤ 2 ^ d :=
  (Nat.mul_le_mul_left (2 ^ a) h1).trans
    ((Nat.pow_add 2 a c).symm.le.trans (Nat.pow_le_pow_right (by decide) h2))
private theorem ext_emits :
    E.coordCodec.Emits (w s) (Soup.inputCodec s).src (budget s)
      (fun p => E.output.extCharge p.1 p.2) := by
  have hD_le : s.D ≤ 2 ^ s.B (10^200) := by
    rw [Scale.D_eq_two_pow]
    exact Nat.pow_le_pow_right (by decide) (by
      calc
        2 * s.B 1000000 ≤ s.B 1 * s.B 1000000 := Nat.mul_le_mul_right _ (s.two_le_B le_rfl)
        _ = s.B 1000001 := (s.B_add 1 1000000).symm
        _ ≤ s.B (10^200) := s.B_mono ((by omega : 1000001 ≤ 10^7).trans (ten_pow_le (by decide))))
  have hp (x) : (A.offsets x).natAbs ≤ 2 ^ s.B (10^200) := by
    rcases x with (_ | (_ | _))
    · rw [Starter.offsets, extra, Int.natAbs_neg, Int.natAbs_natCast]
      refine A.small.cap.trans ?_
      rw [Scale.N]
      have h1 : s.B (peak + 10^20) ≤ 2 ^ s.B 1 := by
        rw [s.B_eq]
        exact Nat.pow_le_pow_right (by decide) (by
          have hsub : peak + 10^20 ≤ s.T := s.lit_le_T (by
            rw [peak_eq, horizon_eq]
            exact add_ten_pow_le (a := 1000) (b := 20) (c := 5000) (by decide) (by decide))
          calc
            (peak + 10^20) * s.T ≤ s.T ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hsub
            _ ≤ s.B 1 := (s.T_pow_lt_B1 ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (a := 1) (by decide)))).le)
      have hsum : s.B 1000000 + s.B 1 ≤ s.B 1000001 :=
        s.B_add_le (i := 1000000) (j := 1) (k := 1000001) (by omega) (by omega)
      have h200 : s.B 1000001 ≤ s.B (10^200) :=
        s.B_mono ((by omega : 1000001 ≤ 10^7).trans (ten_pow_le (a := 7) (b := 200) (by decide)))
      have hL_eq : s.L = s.B 1000000 := rfl
      rw [hL_eq]
      exact aux_pow_mul (s.B 1000000) (s.B (peak + 10^20)) (s.B 1) (s.B (10^200)) h1 (Nat.le_trans hsum h200)
    · rw [Starter.offsets, extra, Int.natAbs_neg, Int.natAbs_natCast]
      exact hD_le
    · exact Nat.zero_le _
  have hd (d) : (E.offset d).natAbs ≤ 2 ^ s.B (10^200) := by
    rw [offset, Int.natAbs_neg]
    cases d with
    | none =>
      rw [Option.elim_none, Int.natAbs_natCast]
      unfold quota
      have h1 : s.B (peak - gap) ≤ 2 ^ s.B 1 := by
        rw [s.B_eq]
        exact Nat.pow_le_pow_right (by decide) (by
          have hsub : peak - gap ≤ s.T := s.lit_le_T ((Nat.sub_le _ _).trans peak_le_horizon)
          calc
            (peak - gap) * s.T ≤ s.T ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hsub
            _ ≤ s.B 1 := (s.T_pow_lt_B1 ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))).le)
      have h3 : 3 ≤ 2 ^ 2 := by decide
      have hsum : s.B 1000000 + s.B 1 ≤ s.B 1000001 :=
        s.B_add_le (i := 1000000) (j := 1) (k := 1000001) (by omega) (by omega)
      have hlit : s.B 1000001 + 2 ≤ s.B 1000002 :=
        s.B_add_lit_le (i := 1000001) (m := 2) (k := 1000002)
          ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (a := 1) (by decide))) (by omega)
      have h200 : s.B 1000002 ≤ s.B (10^200) :=
        s.B_mono ((by omega : 1000002 ≤ 10^7).trans (ten_pow_le (a := 7) (b := 200) (by decide)))
      have hL_eq : s.L = s.B 1000000 := rfl
      rw [Scale.N, hL_eq]
      have hs1 : 3 * (2 ^ s.B 1000000 * s.B (peak - gap)) ≤ 2 ^ 2 * (2 ^ s.B 1000000 * 2 ^ s.B 1) :=
        Nat.mul_le_mul h3 (Nat.mul_le_mul_left (2 ^ s.B 1000000) h1)
      have hs2 : 2 ^ 2 * (2 ^ s.B 1000000 * 2 ^ s.B 1) = 2 ^ (2 + (s.B 1000000 + s.B 1)) := by
        rw [Nat.pow_add, Nat.pow_add]
      have hs3 : 2 ^ (2 + (s.B 1000000 + s.B 1)) ≤ 2 ^ s.B (10^200) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.le_trans hs1 (Nat.le_trans (Nat.le_of_eq hs2) hs3)
    | some d =>
      have h : (E.gate.limit d).natAbs ≤ s.D := by
        rw [← Int.ofNat_le, Int.natCast_natAbs]; exact E.C.limit d
      exact h.trans hD_le
  have hc : Nat.card Extra ≤ s.B 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_bool]
    exact (by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide)) |> fun h =>
      s.lit_le_B h (by decide : 1 ≤ 2)
  exact (((A.data.ext_emits.widen widen).sumElim (once_emits _ hp hc)).sumElim
    ((once_emits _ hd E.small_card).sumElim (Emits.zero (k := 0)))).mono (by
      have h1 : fuel s ≤ s.B (10^220) := s.B_mono (ten_pow_le (a := 200) (b := 220) (by decide))
      have hp : 1 ≤ s.B (10^220) := s.B_pos (10^220)
      calc
        _ ≤ 10 * s.B (10^220) := by omega
        _ ≤ budget s := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem fast : E.output.FastB := by
  obtain ⟨he, hs⟩ := E.mix_fast E.gate.τ (a := 1) (by decide)
  exact ⟨{
    row := E.rowCodec
    key := A.data.key
    coord := E.coordCodec
    row_fast := E.row_fast
    key_fast := (A.data.key_fast.widen widen).mono (s.B_mono (ten_pow_le (by decide)))
    coord_fast := E.coord_fast
    key_easy := E.key_easy
    threshold_easy := E.threshold_easy
    weight_easy := (E.any_amount E.score).mono (s.B_pos _)
    exp_small r := (hs r).trans (Nat.pow_le_pow_right (by decide) (s.B_mono (ten_pow_le (by decide))))
    exp_easy := he.mono (s.B_mono (ten_pow_le (by decide)))
    charge_emits := E.charge_emits
    ext_emits := E.ext_emits
  }⟩
end Stage
theorem stepFlavor : CompressionImpliesPhaseB := by
  intro h
  obtain ⟨T, hT⟩ := Stage.obtain_stage h
  refine ⟨T, ?_⟩
  rintro s hs A small ⟨f⟩
  obtain ⟨E⟩ := hT s hs ⟨A, small, f⟩
  refine ⟨E.output, E.small, E.fast, fun x => ?_⟩
  rw [E.value_eq]
  exact E.value_near x
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
theorem assemblyStep :
    CompressionImpliesPhaseB := stepFlavor
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end

theorem OMA.solution : OMA.R_mo_222130_R3_H1_R1_H1_R1_H1_R1_H1_R1.H3 :=
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.assemblyStep
