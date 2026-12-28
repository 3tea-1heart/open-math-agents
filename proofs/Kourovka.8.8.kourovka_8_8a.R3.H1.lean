import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R3
import Mathlib

/-
Adapted from Nilradical v2.0.0, Kourovka 21.80 (including 21.79),
https://github.com/alunik/kourovka-lean/tree/164b795ca63cd80551f366f3241d5007f036fe4d/Kourovka/Problem2180
Based on the labelled line of Hyde, Lodha, Navas and Rivas and the
encoding methods of Le Roux and Mann, and Belk, Hyde and Matucci.
Ported to the OMA Mathlib revision and reorganized for Kourovka 8.8a.
-/

-- K2179.Insertion
section
namespace K2179.Insert
abbrev X := ℕ → Bool
abbrev Pair := Bool → X → X
abbrev Word := List Bool
def cons (a : Bool) (x : X) : X
  | 0 => a
  | n + 1 => x n
def tail (x : X) : X := fun n => x (n + 1)
@[simp] theorem eta (x : X) : cons (x 0) (tail x) = x := by
  funext n
  cases n <;> rfl
def put : Word → X → X
  | [], x => x
  | a :: w, x => cons a (put w x)
@[simp] theorem put_append (u v : Word) (x : X) :
    put (u ++ v) x = put u (put v x) := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append, put, ih]
def Agree (n : ℕ) (x y : X) : Prop := ∀ i, i < n → x i = y i
theorem Agree.symm {n : ℕ} {x y : X} (h : Agree n x y) : Agree n y x :=
  fun i hi => (h i hi).symm
theorem agree_cons (n : ℕ) (a b : Bool) (x y : X) :
    Agree (n+1) (cons a x) (cons b y) ↔ a = b ∧ Agree n x y := by
  constructor
  · intro h
    exact ⟨h 0 (Nat.zero_lt_succ _), fun i hi => h (i+1) (Nat.succ_lt_succ hi)⟩
  · rintro ⟨hab, h⟩ (_ | i) hi
    · exact hab
    · exact h i (Nat.lt_of_succ_lt_succ hi)
theorem Agree.put_left {n : ℕ} {x y : X} (h : Agree n x y) (u : Word) :
    Agree (n + u.length) (put u x) (put u y) := by
  induction u with
  | nil => exact h
  | cons a u ih =>
    rw [List.length_cons, ← Nat.add_assoc, put, put, agree_cons]
    exact ⟨rfl, ih⟩
theorem Agree.weaken {m n : ℕ} {x y : X} (h : Agree n x y) (hm : m ≤ n) :
    Agree m x y := fun i hi => h i (lt_of_lt_of_le hi hm)
theorem same_head {u : Word} {x y : X} {n : ℕ}
    (h : Agree (n + u.length) (put u x) y) :
    ∃ z, y = put u z ∧ Agree n x z := by
  induction u generalizing y with
  | nil => exact ⟨y, rfl, h⟩
  | cons a u ih =>
    have hy : Agree (n + u.length + 1) (cons a (put u x)) (cons (y 0) (tail y)) := by
      rw [eta]
      rw [List.length_cons, ← Nat.add_assoc] at h
      exact h
    obtain ⟨ha, ht⟩ := (agree_cons _ _ _ _ _).mp hy
    obtain ⟨z, hz, h'⟩ := ih ht
    refine ⟨z, ?_, h'⟩
    rw [put, ha, ← hz, eta]
theorem put_inj (u : Word) : Function.Injective (put u) := by
  induction u with
  | nil => exact fun _ _ h => h
  | cons a u ih =>
    intro x y h
    apply ih
    funext i
    exact congrFun h (i+1)
def Earlier (x y : X) : Prop :=
  ∃ i, Agree i x y ∧ x i = false ∧ y i = true
theorem earlier_cons (a b : Bool) (x y : X) :
    Earlier (cons a x) (cons b y) ↔ (a = false ∧ b = true) ∨ (a = b ∧ Earlier x y) := by
  constructor
  · rintro ⟨_ | i, h, hl, hr⟩
    · exact Or.inl ⟨hl, hr⟩
    · obtain ⟨he, ht⟩ := (agree_cons _ _ _ _ _).mp h
      exact Or.inr ⟨he, i, ht, hl, hr⟩
  · rintro (⟨hl, hr⟩ | ⟨ha, i, h, hl, hr⟩)
    · exact ⟨0, fun j hj => False.elim (Nat.not_lt_zero j hj), hl, hr⟩
    · exact ⟨i+1, (agree_cons _ _ _ _ _).mpr ⟨ha, h⟩, hl, hr⟩
theorem earlier_put (u : Word) (x y : X) :
    Earlier (put u x) (put u y) ↔ Earlier x y := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [put, put, earlier_cons, ih]
    cases a <;> simp
theorem earlier_replace {u : Word} {x y : X} (h : ¬ ∃ z, y = put u z) (z : X) :
    (Earlier (put u x) y ↔ Earlier (put u z) y) ∧
    (Earlier y (put u x) ↔ Earlier y (put u z)) := by
  induction u generalizing y with
  | nil => exact (h ⟨y, rfl⟩).elim
  | cons a u ih =>
    by_cases he : a = y 0
    · have hh : ¬ ∃ t, tail y = put u t := by
        rintro ⟨t, ht⟩
        exact h ⟨t, by rw [put, he, ← ht, eta]⟩
      obtain ⟨hl, hr⟩ := ih hh
      rw [put, put, he]
      constructor
      · conv_lhs => rhs; rw [← eta y]
        conv_rhs => rhs; rw [← eta y]
        rw [earlier_cons, earlier_cons, hl]
      · conv_lhs => lhs; rw [← eta y]
        conv_rhs => lhs; rw [← eta y]
        rw [earlier_cons, earlier_cons, hr]
    · rw [put, put]
      constructor
      · conv_lhs => rhs; rw [← eta y]
        conv_rhs => rhs; rw [← eta y]
        simp only [earlier_cons, he, false_and]
      · conv_lhs => lhs; rw [← eta y]
        conv_rhs => lhs; rw [← eta y]
        simp only [earlier_cons, Ne.symm he, false_and]
def Near (n : ℕ) (f g : Pair) : Prop := ∀ b x, Agree n (f b x) (g b x)
structure Valid (f : Pair) : Prop where
  undo : ∀ b x, f (!b) (f b x) = x
  cont : ∀ b x n, ∃ m, ∀ y, Agree m x y → Agree n (f b x) (f b y)
  inc : ∀ b x y, Earlier x y → Earlier (f b x) (f b y)
def blank : Pair := fun _ x => x
theorem blank_valid : Valid blank :=
  ⟨fun _ _ => rfl, fun _ _ n => ⟨n, fun _ h => h⟩, fun _ _ _ h => h⟩
def approx (T : Pair → Pair) : ℕ → Pair
  | 0 => blank
  | n+1 => T (approx T n)
def limit (T : Pair → Pair) : Pair := fun b x i => approx T (i+1) b x i
def Shrinks (T : Pair → Pair) : Prop :=
  ∀ (n : ℕ) (f g : Pair), Near n f g → Near (n+1) (T f) (T g)
theorem near_approx {T : Pair → Pair} (hT : Shrinks T) {n k m : ℕ}
    (hk : n ≤ k) (hm : n ≤ m) : Near n (approx T k) (approx T m) := by
  induction n generalizing k m with
  | zero => exact fun _ _ i hi => (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases m with
      | zero => omega
      | succ m =>
        exact hT _ _ _ (ih (Nat.le_of_succ_le_succ hk) (Nat.le_of_succ_le_succ hm))
theorem near_limit {T : Pair → Pair} (hT : Shrinks T) {n k : ℕ} (hk : n ≤ k) :
    Near n (limit T) (approx T k) :=
  fun b x i hi => near_approx hT (le_refl (i+1)) (le_trans hi hk) b x i (Nat.lt_succ_self _)
theorem fixed {T : Pair → Pair} (hT : Shrinks T) : T (limit T) = limit T := by
  funext b x i
  exact hT i _ _ (near_limit hT (le_refl i)) b x i (Nat.lt_succ_self _)
theorem unique {T : Pair → Pair} (hT : Shrinks T) {f : Pair} (hf : T f = f) :
    f = limit T := by
  have a (n : ℕ) : Near n f (limit T) := by
    induction n with
    | zero => exact fun _ _ i hi => (Nat.not_lt_zero i hi).elim
    | succ n ih =>
      have b := hT n _ _ ih
      rwa [hf, fixed hT] at b
  funext b x i
  exact a (i+1) b x i (Nat.lt_succ_self _)
theorem limit_valid {T : Pair → Pair} (hT : Shrinks T)
    (hV : ∀ f, Valid f → Valid (T f)) : Valid (limit T) := by
  have v (n : ℕ) : Valid (approx T n) := by
    induction n with
    | zero => exact blank_valid
    | succ n ih => exact hV _ ih
  have undo : ∀ b x, limit T (!b) (limit T b x) = x := by
    intro b x
    funext i
    obtain ⟨m, hm⟩ := (v (i+1)).cont (!b) (limit T b x) (i+1)
    let k := max m (i+1)
    have h : Agree m (limit T b x) (approx T k b x) :=
      near_limit hT (le_max_left _ _) b x
    calc
      _ = approx T (i+1) (!b) (limit T b x) i :=
        near_limit hT (le_refl (i+1)) _ _ _ (Nat.lt_succ_self _)
      _ = approx T (i+1) (!b) (approx T k b x) i := hm _ h _ (Nat.lt_succ_self _)
      _ = approx T k (!b) (approx T k b x) i :=
        near_approx hT (le_refl (i+1)) (le_max_right _ _) _ _ _ (Nat.lt_succ_self _)
      _ = x i := congrFun ((v k).undo b x) i
  refine ⟨undo, ?_, ?_⟩
  · intro b x n
    obtain ⟨m, hm⟩ := (v n).cont b x n
    refine ⟨m, fun y h i hi => ?_⟩
    exact (near_limit hT (le_refl n) b x i hi).trans
      ((hm y h i hi).trans (near_limit hT (le_refl n) b y i hi).symm)
  · intro b x y hxy
    have ne : limit T b x ≠ limit T b y := by
      intro eq
      have he : x = y := (undo b x).symm.trans ((congrArg (limit T (!b)) eq).trans (undo b y))
      obtain ⟨i, _, hx, hy⟩ := hxy
      rw [he, hy] at hx
      contradiction
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ne
    obtain ⟨i, hp, hx, hy⟩ := (v (j+1)).inc b x y hxy
    have ax := near_limit hT (le_refl (j+1)) b x
    have ay := near_limit hT (le_refl (j+1)) b y
    have hi : i < j+1 := by
      by_contra hc
      exact hj ((ax j (Nat.lt_succ_self _)).trans ((hp j (by omega)).trans
        (ay j (Nat.lt_succ_self _)).symm))
    exact ⟨i, fun k hk => (ax k (by omega)).trans
      ((hp k hk).trans (ay k (by omega)).symm), (ax i hi).trans hx, (ay i hi).trans hy⟩
variable {ι : Type*}
def Sep (d : ι → Word) : Prop :=
  ∀ i j x y, put (d i) x = put (d j) y → i = j
def Hit (d : ι → Word) (x : X) : Prop := ∃ i y, x = put (d i) y
noncomputable def pack (d : ι → Word) (F : ι → Pair) : Pair := by
  classical
  exact fun b x =>
    if h : Hit d x then
      put (d h.choose) (F h.choose b h.choose_spec.choose)
    else x
theorem pack_out {d : ι → Word} {x : X} (hx : ¬Hit d x) (F : ι → Pair) (b : Bool) :
    pack d F b x = x := by
  classical
  simp only [pack, dif_neg hx]
theorem pack_in {d : ι → Word} (hd : Sep d) (F : ι → Pair) (b : Bool) (i : ι) (x : X) :
    pack d F b (put (d i) x) = put (d i) (F i b x) := by
  classical
  have hit : Hit d (put (d i) x) := ⟨i, x, rfl⟩
  have eq := hit.choose_spec.choose_spec
  change put (d i) x = put (d hit.choose) hit.choose_spec.choose at eq
  have hi := hd _ _ _ _ eq
  have hx : x = hit.choose_spec.choose := put_inj (d i)
    (eq.trans (congrArg (fun j => put (d j) hit.choose_spec.choose) hi.symm))
  simp only [pack, dif_pos hit]
  exact congrArg₂ (fun j y => put (d j) (F j b y)) hi.symm hx.symm
theorem pack_valid {d : ι → Word} (hd : Sep d) {F : ι → Pair}
    (hF : ∀ i, Valid (F i)) : Valid (pack d F) := by
  classical
  constructor
  · intro b x
    by_cases h : Hit d x
    · obtain ⟨i, y, rfl⟩ := h
      rw [pack_in hd, pack_in hd, (hF i).undo]
    · rw [pack_out h, pack_out h]
  · intro b x n
    by_cases h : Hit d x
    · obtain ⟨i, x, rfl⟩ := h
      obtain ⟨m, hm⟩ := (hF i).cont b x n
      refine ⟨m + (d i).length, fun y hy => ?_⟩
      obtain ⟨z, rfl, hz⟩ := same_head hy
      rw [pack_in hd, pack_in hd]
      exact ((hm _ hz).put_left (d i)).weaken (Nat.le_add_right _ _)
    · refine ⟨n, fun y hy => ?_⟩
      rw [pack_out h]
      by_cases h' : Hit d y
      · obtain ⟨i, z, rfl⟩ := h'
        have hn : n ≤ (d i).length := by
          by_contra hn
          obtain ⟨t, ht, _⟩ := same_head (u := d i) (n := 0) (hy.symm.weaken (by omega))
          exact h ⟨i, t, ht⟩
        rw [pack_in hd]
        have hz : Agree 0 z (F i b z) := fun _ hi => (Nat.not_lt_zero _ hi).elim
        exact fun k hk => (hy k hk).trans (hz.put_left (d i) k (by omega))
      · rwa [pack_out h']
  · intro b x y hxy
    by_cases hx : Hit d x
    · obtain ⟨i, x, rfl⟩ := hx
      rw [pack_in hd]
      by_cases h : ∃ z, y = put (d i) z
      · obtain ⟨z, rfl⟩ := h
        rw [pack_in hd, earlier_put]
        exact (hF i).inc _ _ _ ((earlier_put _ _ _).mp hxy)
      · have a := (earlier_replace (x := x) h (F i b x)).1.mp hxy
        by_cases hy : Hit d y
        · obtain ⟨j, z, rfl⟩ := hy
          have hh : ¬ ∃ t, put (d i) (F i b x) = put (d j) t := by
            rintro ⟨t, ht⟩
            have eq := hd _ _ _ _ ht
            exact h ⟨z, by rw [eq]⟩
          rw [pack_in hd]
          exact (earlier_replace (x := z) hh _).2.mp a
        · rwa [pack_out hy]
    · rw [pack_out hx]
      by_cases hy : Hit d y
      · obtain ⟨j, z, rfl⟩ := hy
        have h : ¬ ∃ t, x = put (d j) t := fun ⟨t, ht⟩ => hx ⟨j, t, ht⟩
        rw [pack_in hd]
        exact (earlier_replace (x := z) h _).2.mp hxy
      · rwa [pack_out hy]
structure Target (T : Pair → Pair) : Prop where
  valid : ∀ f, Valid f → Valid (T f)
  call : ∀ b x, (∃ y, ∀ f, T f b x = y) ∨
    ∃ (s : Bool) (v : Word) (z : X), ∀ f, T f b x = put v (f s z)
theorem Target.nonexpanding {T : Pair → Pair} (h : Target T)
    {n : ℕ} {f g : Pair} (hfg : Near n f g) : Near n (T f) (T g) := by
  intro b x
  rcases h.call b x with ⟨y, hy⟩ | ⟨s, v, z, hz⟩
  · rw [hy, hy]
    exact fun _ _ => rfl
  · rw [hz, hz]
    exact ((hfg s z).put_left v).weaken (Nat.le_add_right _ _)
theorem const_target {f : Pair} (hf : Valid f) : Target (fun _ => f) :=
  ⟨fun _ _ => hf, fun b x => Or.inl ⟨f b x, fun _ => rfl⟩⟩
noncomputable def store (d : ι → Word) (T : ι → Pair → Pair) (f : Pair) : Pair :=
  pack d (fun i => T i f)
theorem store_target {d : ι → Word} (hd : Sep d) {T : ι → Pair → Pair}
    (hT : ∀ i, Target (T i)) : Target (store d T) := by
  classical
  refine ⟨fun f hf => pack_valid hd (fun i => (hT i).valid f hf), ?_⟩
  intro b x
  by_cases h : Hit d x
  · obtain ⟨i, x, rfl⟩ := h
    rcases (hT i).call b x with ⟨y, hy⟩ | ⟨s, v, z, hz⟩
    · exact Or.inl ⟨put (d i) y, fun f => by rw [store, pack_in hd, hy]⟩
    · exact Or.inr ⟨s, d i ++ v, z, fun f => by rw [store, pack_in hd, hz, put_append]⟩
  · exact Or.inl ⟨x, fun _ => pack_out h _ _⟩
theorem store_shrinks {d : ι → Word} (hd : Sep d) (hl : ∀ i, 0 < (d i).length)
    {T : ι → Pair → Pair} (hT : ∀ i, Target (T i)) : Shrinks (store d T) := by
  classical
  intro n f g hfg b x
  by_cases h : Hit d x
  · obtain ⟨i, x, rfl⟩ := h
    rw [store, store, pack_in hd, pack_in hd]
    exact ((((hT i).nonexpanding hfg) b x).put_left (d i)).weaken
      (Nat.add_le_add_left (hl i) n)
  · rw [store, store, pack_out h, pack_out h]
    exact fun _ _ => rfl
def Prescribed (d : ι → Word) (T : ι → Pair → Pair) (f : Pair) : Prop :=
  (∀ i b x, f b (put (d i) x) = put (d i) (T i f b x)) ∧
  (∀ x, ¬Hit d x → ∀ b, f b x = x)
theorem prescribed_iff {d : ι → Word} (hd : Sep d)
    {T : ι → Pair → Pair} {f : Pair} :
    Prescribed d T f ↔ store d T f = f := by
  classical
  constructor
  · intro h
    funext b x
    by_cases hx : Hit d x
    · obtain ⟨i, x, rfl⟩ := hx
      rw [store, pack_in hd, h.1]
    · rw [store, pack_out hx, h.2 x hx]
  · intro h
    constructor
    · intro i b x
      exact (congrArg (fun g : Pair => g b (put (d i) x)) h.symm).trans (pack_in hd _ _ _ _)
    · intro x hx b
      exact (congrArg (fun g : Pair => g b x) h.symm).trans (pack_out hx _ _)
theorem insertion {d : ι → Word} (hd : Sep d) (hl : ∀ i, 0 < (d i).length)
    {T : ι → Pair → Pair} (hT : ∀ i, Target (T i)) :
    ∃! f, Valid f ∧ Prescribed d T f := by
  have hc := store_shrinks hd hl hT
  refine ⟨limit (store d T), ⟨limit_valid hc (store_target hd hT).valid,
    (prescribed_iff hd).mpr (fixed hc)⟩, ?_⟩
  exact fun _ h => unique hc ((prescribed_iff hd).mp h.2)
def flip (s : Bool) (f : Pair) : Pair := fun b => f (if s then !b else b)
theorem Valid.flip {f : Pair} (h : Valid f) (s : Bool) : Valid (flip s f) := by
  constructor
  · intro b x
    cases s <;> cases b
    · exact h.undo false x
    · exact h.undo true x
    · exact h.undo true x
    · exact h.undo false x
  · exact fun _ => h.cont _
  · exact fun _ => h.inc _
def compose (g f : Pair) : Pair
  | false => fun x => g false (f false x)
  | true => fun x => f true (g true x)
theorem Valid.compose {f g : Pair} (hg : Valid g) (hf : Valid f) : Valid (compose g f) := by
  constructor
  · rintro (_ | _) x
    · change f true (g true (g false (f false x))) = x
      rw [show g true (g false (f false x)) = f false x from hg.undo false _]
      exact hf.undo false x
    · change g false (f false (f true (g true x))) = x
      rw [show f false (f true (g true x)) = g true x from hf.undo true _]
      exact hg.undo true x
  · rintro (_ | _) x n
    · obtain ⟨m, hm⟩ := hg.cont false (f false x) n
      obtain ⟨k, hk⟩ := hf.cont false x m
      exact ⟨k, fun y hy => hm _ (hk y hy)⟩
    · obtain ⟨m, hm⟩ := hf.cont true (g true x) n
      obtain ⟨k, hk⟩ := hg.cont true x m
      exact ⟨k, fun y hy => hm _ (hk y hy)⟩
  · rintro (_ | _) x y h
    · exact hg.inc false _ _ (hf.inc false x y h)
    · exact hf.inc true _ _ (hg.inc true x y h)
noncomputable def requests (B : Pair) (u : ι → Word) (s : ι → Bool) (f : Pair) : Pair :=
  compose B (pack u (fun i => flip (s i) f))
theorem requests_target {B : Pair} (hB : Valid B) {u v : ι → Word} (hu : Sep u)
    (hv : ∀ i x, B false (put (u i) x) = put (v i) x) (s : ι → Bool) :
    Target (requests B u s) := by
  classical
  refine ⟨fun _ hf => hB.compose (pack_valid hu (fun i => hf.flip (s i))), ?_⟩
  rintro (_ | _) x
  · by_cases h : Hit u x
    · obtain ⟨i, x, rfl⟩ := h
      refine Or.inr ⟨if s i then true else false, v i, x, fun f => ?_⟩
      simp only [requests, compose, pack_in hu, hv, flip, Bool.not_false]
    · exact Or.inl ⟨B false x, fun f => by simp only [requests, compose, pack_out h]⟩
  · by_cases h : Hit u (B true x)
    · obtain ⟨i, y, hy⟩ := h
      refine Or.inr ⟨if s i then false else true, u i, y, fun f => ?_⟩
      simp only [requests, compose, hy, pack_in hu, flip, Bool.not_true]
    · exact Or.inl ⟨B true x, fun f => by simp only [requests, compose, pack_out h]⟩
def entries (T : ι → Pair → Pair) (q : Pair) : Option ι → Pair → Pair
  | none => fun _ => q
  | some i => T i
noncomputable def solve (d : Option ι → Word) (T : ι → Pair → Pair) (q : Pair) : Pair :=
  limit (store d (entries T q))
theorem solve_spec {d : Option ι → Word} (hd : Sep d) (hl : ∀ i, 0 < (d i).length)
    {T : ι → Pair → Pair} (hT : ∀ i, Target (T i)) (q : Pair) :
    Prescribed d (entries T q) (solve d T q) := by
  classical
  apply (prescribed_iff hd).mpr
  apply fixed
  intro n f g hfg b x
  by_cases h : Hit d x
  · obtain ⟨i, x, rfl⟩ := h
    rw [store, store, pack_in hd, pack_in hd]
    cases i with
    | none => exact fun _ _ => rfl
    | some i =>
      exact ((((hT i).nonexpanding hfg) b x).put_left (d (some i))).weaken
        (Nat.add_le_add_left (hl (some i)) n)
  · rw [store, store, pack_out h, pack_out h]
    exact fun _ _ => rfl
theorem solve_reaches {d : Option ι → Word} (hd : Sep d) (hl : ∀ i, 0 < (d i).length)
    {T : ι → Pair → Pair} (hT : ∀ i, Target (T i)) (q r : Pair) (n : ℕ) (b : Bool) (x : X)
    (h : ¬Agree n (solve d T q b x) (solve d T r b x)) :
    ∃ (s : Bool) (v : Word) (z : X), ∀ t, solve d T t b x = put v (t s z) := by
  classical
  have hs := solve_spec hd hl hT
  induction n generalizing b x with
  | zero => exact (h (fun j hj => (Nat.not_lt_zero j hj).elim)).elim
  | succ n ih =>
    by_cases hx : Hit d x
    · obtain ⟨i, y, rfl⟩ := hx
      cases i with
      | none => exact ⟨b, d none, y, fun t => (hs t).1 none b y⟩
      | some i =>
        have he (t : Pair) : solve d T t b (put (d (some i)) y) =
            put (d (some i)) (T i (solve d T t) b y) := (hs t).1 (some i) b y
        rw [he, he] at h
        rcases (hT i).call b y with ⟨z, hz⟩ | ⟨c, w, z, hz⟩
        · rw [hz, hz] at h
          exact (h (fun _ _ => rfl)).elim
        · rw [hz, hz] at h
          have h' : ¬Agree n (solve d T q c z) (solve d T r c z) := by
            intro ha
            have hp := hl (some i)
            exact h (((ha.put_left w).put_left (d (some i))).weaken (by omega))
          obtain ⟨s, v, a, hv⟩ := ih c z h'
          exact ⟨s, d (some i) ++ (w ++ v), a, fun t => by rw [he, hz, hv, put_append, put_append]⟩
    · rw [(hs q).2 x hx b, (hs r).2 x hx b] at h
      exact (h (fun _ _ => rfl)).elim
theorem solve_target {d : Option ι → Word} (hd : Sep d) (hl : ∀ i, 0 < (d i).length)
    {T : ι → Pair → Pair} (hT : ∀ i, Target (T i)) : Target (solve d T) := by
  classical
  constructor
  · intro q hq
    have hv : ∀ i, Target (entries T q i) := by
      rintro (_ | i)
      · exact const_target hq
      · exact hT i
    exact limit_valid (store_shrinks hd hl hv) (store_target hd hv).valid
  · intro b x
    by_cases h : ∀ q, solve d T q b x = solve d T blank b x
    · exact Or.inl ⟨_, h⟩
    · push Not at h
      obtain ⟨q, hq⟩ := h
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hq
      exact Or.inr (solve_reaches hd hl hT q blank (j+1) b x
        (fun he => hj (he j (Nat.lt_succ_self _))))
def Calls (T : Pair → Pair) : Prop :=
  ∀ b x, (∃ y, ∀ f, T f b x = y) ∨
    ∃ (s : Bool) (u v : Word) (z : X), x = put u z ∧
      ∀ f y, T f b (put u y) = put v (f s y)
def Patch (f : Pair) (b : Bool) (p : Word) : Prop :=
  ∃ w v : Word, ∀ x, f b (put (p ++ w) x) = put v x
def Patches (f : Pair) : Prop := ∀ b p, Patch f b p
structure Family (T : Pair → Pair) : Prop where
  valid : ∀ f, Valid f → Valid (T f)
  calls : Calls T
  patches : Patches (T blank)
theorem Family.target {T : Pair → Pair} (h : Family T) : Target T := by
  refine ⟨h.valid, fun b x => ?_⟩
  rcases h.calls b x with h | ⟨s, u, v, z, rfl, hz⟩
  · exact Or.inl h
  · exact Or.inr ⟨s, v, z, fun f => hz f z⟩
theorem blank_patches : Patches blank :=
  fun _ p => ⟨[], p, fun _ => by simp only [List.append_nil, blank]⟩
theorem const_family {f : Pair} (hf : Valid f) (hp : Patches f) : Family (fun _ => f) :=
  ⟨fun _ _ => hf, fun b x => Or.inl ⟨f b x, fun _ => rfl⟩, hp⟩
theorem comparable {u v : Word} {x y : X} (h : put u x = put v y) :
    (∃ r, u = v ++ r) ∨ (∃ r, v = u ++ r) := by
  induction u generalizing v with
  | nil => exact Or.inr ⟨v, rfl⟩
  | cons a u ih =>
    cases v with
    | nil => exact Or.inl ⟨a :: u, rfl⟩
    | cons b v =>
      have hab : a = b := congrFun h 0
      subst b
      have ht : put u x = put v y := funext fun k => congrFun h (k+1)
      rcases ih ht with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact Or.inl ⟨r, congrArg (List.cons a) hr⟩
      · exact Or.inr ⟨r, congrArg (List.cons a) hr⟩
theorem put_ext {u v : Word} (h : ∀ x, put u x = put v x) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons a v =>
      have hn : (!a) = a := congrFun (h (fun _ => !a)) 0
      cases a <;> cases hn
  | cons a u ih =>
    cases v with
    | nil =>
      have hn : a = (!a) := congrFun (h (fun _ => !a)) 0
      cases a <;> cases hn
    | cons b v =>
      have hab : a = b := congrFun (h (fun _ => false)) 0
      have huv := ih (v := v) (fun x => funext fun n => congrFun (h x) (n+1))
      rw [hab, huv]
def Request (T : Pair → Pair) (b c : Bool) (u v : Word) : Prop :=
  ∀ f z, T f b (put u z) = put v (f c z)
theorem Request.disjoint {T : Pair → Pair} {b c c' : Bool} {u u' v v' : Word} {x y : X}
    (h : Request T b c u v) (k : Request T b c' u' v') (he : put u x = put u' y) :
    u = u' ∧ c = c' ∧ v = v' := by
  have eq (f : Pair) (z t : X) (hz : put u z = put u' t) : put v (f c z) = put v' (f c' t) :=
    (h f z).symm.trans ((congrArg (T f b) hz).trans (k f t))
  have hv : v = v' := put_ext fun a => eq (fun _ _ => a) x y he
  subst v'
  have hc : c = c' := congrFun (put_inj _ (eq (fun a _ _ => a) x y he)) 0
  have ht (z t : X) (hz : put u z = put u' t) : z = t := put_inj _ (eq blank z t hz)
  refine ⟨?_, hc, rfl⟩
  rcases comparable he with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hnil : [] = r := put_ext fun z => ht z (put r z) (by rw [hr, put_append])
    rw [hr, ← hnil, List.append_nil]
  · have hnil : r = [] := put_ext fun z => ht (put r z) z (by rw [hr, put_append])
    rw [hr, hnil, List.append_nil]
theorem patch_via {f g : Pair} {b c : Bool} {p u v : Word} {x y : X}
    (he : put p x = put u y)
    (hc : ∀ t, f b (put u t) = put v (g c t))
    (hg : ∀ r : Word, r = [] ∨ p = u ++ r → Patch g c r) :
    Patch f b p := by
  rcases comparable he with ⟨r, hr⟩ | ⟨r, hr⟩
  · obtain ⟨w, a, hw⟩ := hg r (Or.inr hr)
    refine ⟨w, v ++ a, fun t => ?_⟩
    rw [hr, List.append_assoc, put_append, hc, hw, put_append]
  · obtain ⟨w, a, hw⟩ := hg [] (Or.inl rfl)
    refine ⟨r ++ w, v ++ a, fun t => ?_⟩
    simp only [List.nil_append] at hw
    rw [← List.append_assoc, ← hr, put_append, hc, hw, put_append]
theorem pack_patch {d : ι → Word} (hd : Sep d) {F : ι → Pair} (b : Bool) (p : Word)
    (hF : ∀ i r, r = [] ∨ p = d i ++ r → Patch (F i) b r) :
    Patch (pack d F) b p := by
  classical
  by_cases h : ∃ x, Hit d (put p x)
  · obtain ⟨x, i, y, he⟩ := h
    exact patch_via he (pack_in hd F b i) (hF i)
  · refine ⟨[], p, fun x => ?_⟩
    rw [List.append_nil, pack_out (fun ht => h ⟨x, ht⟩)]
theorem pack_patches {d : ι → Word} (hd : Sep d) {F : ι → Pair}
    (hF : ∀ i, Patches (F i)) : Patches (pack d F) :=
  fun b p => pack_patch hd b p (fun i r _ => hF i b r)
theorem Family.patch {T : Pair → Pair} (h : Family T) {f : Pair} (b : Bool) (p : Word)
    (hf : ∀ c (r : Word), r.length ≤ p.length → Patch f c r) : Patch (T f) b p := by
  classical
  by_cases he : ∀ x, T f b (put p x) = T blank b (put p x)
  · obtain ⟨w, v, hw⟩ := h.patches b p
    refine ⟨w, v, fun x => ?_⟩
    rw [put_append, he, ← put_append, hw]
  · push Not at he
    obtain ⟨x, hx⟩ := he
    rcases h.calls b (put p x) with ⟨y, hy⟩ | ⟨s, u, v, y, hy, hc⟩
    · exact (hx ((hy _).trans (hy _).symm)).elim
    · apply patch_via hy (hc f)
      intro r hr
      apply hf
      rcases hr with rfl | rfl <;> simp
theorem Family.preserve {T : Pair → Pair} (h : Family T) {f : Pair} (hf : Patches f) :
    Patches (T f) := fun b p => h.patch b p (fun c r _ => hf c r)
theorem Family.substitute {T U : Pair → Pair} (h : Family T) (k : Family U) :
    Family (fun f => T (U f)) := by
  refine ⟨fun f hf => h.valid _ (k.valid f hf), ?_, h.preserve k.patches⟩
  intro b x
  rcases h.calls b x with ⟨y, hy⟩ | ⟨s, u, v, z, rfl, hz⟩
  · exact Or.inl ⟨y, fun f => hy (U f)⟩
  · rcases k.calls s z with ⟨y, hy⟩ | ⟨c, w, a, t, rfl, ht⟩
    · exact Or.inl ⟨put v y, fun f => by simp only [hz, hy]⟩
    · exact Or.inr ⟨c, u ++ w, v ++ a, t, (put_append _ _ _).symm,
        fun f y => by simp only [put_append, hz, ht]⟩
theorem store_family {d : ι → Word} (hd : Sep d) {T : ι → Pair → Pair}
    (hT : ∀ i, Family (T i)) : Family (store d T) := by
  classical
  refine ⟨(store_target hd (fun i => (hT i).target)).valid, ?_,
    pack_patches hd (fun i => (hT i).patches)⟩
  intro b x
  by_cases h : Hit d x
  · obtain ⟨i, x, rfl⟩ := h
    rcases (hT i).calls b x with ⟨y, hy⟩ | ⟨s, u, v, z, rfl, hz⟩
    · exact Or.inl ⟨put (d i) y, fun f => by rw [store, pack_in hd, hy]⟩
    · exact Or.inr ⟨s, d i ++ u, d i ++ v, z, (put_append _ _ _).symm,
        fun f y => by rw [put_append, store, pack_in hd, hz, put_append]⟩
  · exact Or.inl ⟨x, fun _ => pack_out h _ _⟩
theorem requests_family {B : Pair} (hB : Valid B) (hp : Patches B)
    {u v : ι → Word} (hu : Sep u)
    (hv : ∀ i x, B false (put (u i) x) = put (v i) x) (s : ι → Bool) :
    Family (requests B u s) := by
  classical
  refine ⟨(requests_target hB hu hv s).valid, ?_, ?_⟩
  · rintro (_ | _) x
    · by_cases h : Hit u x
      · obtain ⟨i, x, rfl⟩ := h
        refine Or.inr ⟨if s i then true else false, u i, v i, x, rfl, fun f y => ?_⟩
        simp only [requests, compose, pack_in hu, hv, flip, Bool.not_false]
      · exact Or.inl ⟨B false x, fun f => by simp only [requests, compose, pack_out h]⟩
    · by_cases h : Hit u (B true x)
      · obtain ⟨i, y, hy⟩ := h
        have inv (z : X) : B true (put (v i) z) = put (u i) z := by
          rw [← hv]
          exact hB.undo false _
        have hx : x = put (v i) y := by
          rw [← hv, ← hy]
          exact (hB.undo true _).symm
        refine Or.inr ⟨if s i then false else true, v i, u i, y, hx, fun f t => ?_⟩
        simp only [requests, compose, inv, pack_in hu, flip, Bool.not_true]
      · exact Or.inl ⟨B true x, fun f => by simp only [requests, compose, pack_out h]⟩
  · have e : pack u (fun i => flip (s i) blank) = blank := by
      funext b x
      by_cases h : Hit u x
      · obtain ⟨i, x, rfl⟩ := h
        rw [pack_in hu]
        rfl
      · exact pack_out h _ _
    have eb : requests B u s blank = B := by
      rw [requests, e]
      funext b x
      cases b <;> rfl
    rwa [eb]
theorem solve_calls {d : Option ι → Word} (hd : Sep d) (hl : ∀ i, 0 < (d i).length)
    {T : ι → Pair → Pair} (hT : ∀ i, Family (T i)) : Calls (solve d T) := by
  classical
  have hs := solve_spec hd hl (fun i => (hT i).target)
  have aux (n : ℕ) (b : Bool) (x : X) (q : Pair)
      (h : ¬Agree n (solve d T q b x) (solve d T blank b x)) :
      ∃ (s : Bool) (u v : Word) (z : X), x = put u z ∧
        ∀ f y, solve d T f b (put u y) = put v (f s y) := by
    induction n generalizing b x with
    | zero => exact (h (fun j hj => (Nat.not_lt_zero j hj).elim)).elim
    | succ n ih =>
      by_cases hx : Hit d x
      · obtain ⟨i, y, rfl⟩ := hx
        cases i with
        | none =>
          exact ⟨b, d none, d none, y, rfl, fun t z => (hs t).1 none b z⟩
        | some i =>
          have he (t : Pair) (z : X) : solve d T t b (put (d (some i)) z) =
              put (d (some i)) (T i (solve d T t) b z) := (hs t).1 (some i) b z
          rw [he, he] at h
          rcases (hT i).calls b y with ⟨z, hz⟩ | ⟨c, l, r, z, rfl, hz⟩
          · rw [hz, hz] at h
            exact (h (fun _ _ => rfl)).elim
          · rw [hz, hz] at h
            have h' : ¬Agree n (solve d T q c z) (solve d T blank c z) := by
              intro ha
              have hp := hl (some i)
              exact h (((ha.put_left r).put_left (d (some i))).weaken (by omega))
            obtain ⟨s, u, v, a, rfl, hv⟩ := ih c z h'
            refine ⟨s, d (some i) ++ (l ++ u), d (some i) ++ (r ++ v), a, ?_, ?_⟩
            · rw [put_append, put_append]
            · intro t w
              rw [put_append, put_append, he, hz, hv, put_append, put_append]
      · rw [(hs q).2 x hx b, (hs blank).2 x hx b] at h
        exact (h (fun _ _ => rfl)).elim
  intro b x
  by_cases h : ∀ q, solve d T q b x = solve d T blank b x
  · exact Or.inl ⟨_, h⟩
  · push Not at h
    obtain ⟨q, hq⟩ := h
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hq
    exact Or.inr (aux (j+1) b x q (fun he => hj (he j (Nat.lt_succ_self _))))
theorem solve_patches {d : Option ι → Word} (hd : Sep d) (hl : ∀ i, 0 < (d i).length)
    {T : ι → Pair → Pair} (hT : ∀ i, Family (T i)) {q : Pair} (hq : Patches q) :
    Patches (solve d T q) := by
  have hs := solve_spec hd hl (fun i => (hT i).target) q
  have h0 (b : Bool) : Patch (solve d T q) b [] := by
    obtain ⟨w, v, hw⟩ := hq b []
    simp only [List.nil_append] at hw
    refine ⟨d none ++ w, d none ++ v, fun x => ?_⟩
    rw [List.nil_append, put_append, hs.1]
    change put (d none) (q b (put w x)) = _
    rw [hw, put_append]
  have aux (n : ℕ) (b : Bool) (p : Word) (hp : p.length ≤ n) :
      Patch (solve d T q) b p := by
    induction n generalizing b p with
    | zero =>
      have he : p = [] := List.length_eq_zero_iff.mp (by omega)
      rw [he]
      exact h0 b
    | succ n ih =>
      rw [← (prescribed_iff hd).mp hs, store]
      apply pack_patch hd
      intro i r hr
      cases i with
      | none => exact hq b r
      | some i =>
        refine (hT i).patch (f := solve d T q) b r ?_
        intro c w hw
        apply ih c w
        have hh := hl (some i)
        rcases hr with rfl | rfl
        · simp only [List.length_nil] at hw
          omega
        · rw [List.length_append] at hp
          omega
  exact fun b p => aux p.length b p le_rfl
theorem solve_family {d : Option ι → Word} (hd : Sep d) (hl : ∀ i, 0 < (d i).length)
    {T : ι → Pair → Pair} (hT : ∀ i, Family (T i)) : Family (solve d T) :=
  ⟨(solve_target hd hl (fun i => (hT i).target)).valid, solve_calls hd hl hT,
    solve_patches hd hl hT blank_patches⟩
section Extraction
variable {α β γ : Type*}
def comm (P S : Equiv.Perm α) : Equiv.Perm α := P * S * P⁻¹ * S⁻¹
theorem comm_eval (P S : Equiv.Perm α) (x : α) :
    comm P S (S (P x)) = P (S x) := by
  change P (S (P.symm (S.symm (S (P x))))) = _
  rw [S.symm_apply_apply, P.symm_apply_apply]
def OnBox (P : Equiv.Perm α) (i : β → α) (f : Equiv.Perm β) : Prop :=
  (∀ x, P (i x) = i (f x)) ∧ (∀ y, (¬ ∃ x, y = i x) → P y = y)
theorem stack_cancel (z : ℕ → β → α) (P S : Equiv.Perm α) (h : Equiv.Perm β)
    (sep : ∀ n x y, z 0 x ≠ z (n+1) y)
    (shift : ∀ n x, S (z n x) = z (n+1) x)
    (copies : ∀ n x, P (z n x) = z n (h x))
    (outside : ∀ a, (¬ ∃ n x, a = z n x) → P a = a) :
    OnBox (comm P S) (z 0) h := by
  classical
  constructor
  · intro x
    have hh : P (S.symm (z 0 x)) = S.symm (z 0 x) := by
      apply outside
      rintro ⟨n, y, hy⟩
      have e := congrArg S hy
      rw [S.apply_symm_apply, shift] at e
      exact sep n x y e
    have e := comm_eval P S (S.symm (z 0 x))
    rwa [hh, S.apply_symm_apply, copies] at e
  · intro a ha
    obtain ⟨y, rfl⟩ := S.surjective a
    obtain ⟨x, rfl⟩ := P.surjective y
    rw [comm_eval]
    by_cases hx : ∃ n t, x = z n t
    · obtain ⟨n, t, rfl⟩ := hx
      rw [shift, copies, copies, shift]
    · have he := outside x hx
      rw [he] at ha ⊢
      apply outside
      rintro ⟨_ | n, t, ht⟩
      · exact ha ⟨t, ht⟩
      · rw [← shift] at ht
        exact hx ⟨n, t, S.injective ht⟩
theorem transport (i j : β → α) (A R L : Equiv.Perm α)
    (P S : Equiv.Perm β) (hA : ∀ x, A (i x) = j (P x))
    (hR : OnBox R i S) (hL : OnBox L j S) :
    OnBox (A * R * A⁻¹ * L⁻¹) j (comm P S) := by
  constructor
  · intro x
    obtain ⟨y, rfl⟩ := S.surjective x
    obtain ⟨t, rfl⟩ := P.surjective y
    change A (R (A.symm (L.symm (j (S (P t)))))) = _
    rw [← hL.1, L.symm_apply_apply, ← hA, A.symm_apply_apply, hR.1, hA, comm_eval]
  · intro a ha
    have hl : L.symm a = a := by
      exact L.injective ((L.apply_symm_apply _).trans (hL.2 _ ha).symm)
    have hr : R (A.symm a) = A.symm a := by
      apply hR.2
      rintro ⟨x, hx⟩
      have ht := congrArg A hx
      rw [A.apply_symm_apply, hA] at ht
      exact ha ⟨P x, ht⟩
    change A (R (A.symm (L.symm a))) = _
    rw [hl, hr, A.apply_symm_apply]
theorem OnBox.comp {P : Equiv.Perm α} {Q : Equiv.Perm β} {R : Equiv.Perm γ}
    {i : β → α} {j : γ → β} (hp : OnBox P i Q) (hq : OnBox Q j R) :
    OnBox P (i ∘ j) R := by
  classical
  constructor
  · intro x
    simp only [Function.comp_apply, hp.1, hq.1]
  · intro x hx
    by_cases h : ∃ y, x = i y
    · obtain ⟨y, rfl⟩ := h
      have hn : ¬∃ a, y = j a := by
        rintro ⟨a, rfl⟩
        exact hx ⟨a, rfl⟩
      rw [hp.1, hq.2 y hn]
    · exact hp.2 _ h
theorem OnBox.conjugate {P : Equiv.Perm α} {Q : Equiv.Perm β} {i : β → α}
    (hp : OnBox P i Q) (B : Equiv.Perm α) : OnBox (B * P * B⁻¹) (B ∘ i) Q := by
  constructor
  · intro x
    change B (P (B.symm (B (i x)))) = B (i (Q x))
    rw [B.symm_apply_apply, hp.1]
  · intro a ha
    have hn : ¬ ∃ x, B.symm a = i x := by
      rintro ⟨x, hx⟩
      exact ha ⟨x, (B.apply_symm_apply a).symm.trans (congrArg B hx)⟩
    change B (P (B.symm a)) = _
    rw [hp.2 _ hn, B.apply_symm_apply]
end Extraction
def perm {f : Pair} (hf : Valid f) : Equiv.Perm X where
  toFun := f false
  invFun := f true
  left_inv := hf.undo false
  right_inv := hf.undo true
def addresses : ℕ → Word
  | 0 => [true, false]
  | n+1 => true :: addresses n
theorem begins (n : ℕ) (x : X) : put (addresses n) x 0 = true := by
  cases n <;> rfl
theorem addresses_sep : Sep addresses := by
  intro n
  induction n with
  | zero =>
    rintro (_ | j) x y h
    · rfl
    · have h1 : false = put (addresses j) y 0 := congrFun h 1
      rw [begins] at h1
      contradiction
  | succ n ih =>
    rintro (_ | j) x y h
    · have h1 : put (addresses n) x 0 = false := congrFun h 1
      rw [begins] at h1
      contradiction
    · exact congrArg Nat.succ (ih j x y (funext (fun k => congrFun h (k+1))))
noncomputable def stack (h : Pair) : Pair := pack addresses (fun _ => h)
theorem stack_valid {h : Pair} (hh : Valid h) : Valid (stack h) :=
  pack_valid addresses_sep (fun _ => hh)
theorem stack_target {T : Pair → Pair} (hT : Target T) :
    Target (fun f => stack (T f)) :=
  store_target (T := fun _ => T) addresses_sep (fun _ => hT)
theorem stack_family {T : Pair → Pair} (hT : Family T) :
    Family (fun f => stack (T f)) :=
  store_family (T := fun _ => T) addresses_sep (fun _ => hT)
theorem extract {h : Pair} (hh : Valid h) (S : Equiv.Perm X)
    (shift : ∀ n x, S (put (addresses n) x) = put (addresses (n+1)) x) :
    OnBox (comm (perm (stack_valid hh)) S) (put (addresses 0)) (perm hh) := by
  refine stack_cancel (fun n => put (addresses n)) _ _ _ ?_ shift ?_ ?_
  · intro n x y he
    exact Nat.zero_ne_add_one n (addresses_sep _ _ _ _ he)
  · exact fun n x => pack_in addresses_sep (fun _ => h) false n x
  · exact fun _ hx => pack_out hx (fun _ => h) false
def binaryShift : Pair
  | false => fun x =>
    if x 0 then cons true x
    else if x 1 then cons true (cons false (tail (tail x)))
    else tail x
  | true => fun x =>
    if x 0 then
      if x 1 then tail x else cons false (cons true (tail (tail x)))
    else cons false x
def chart : Bool → Option Bool → Word
  | false, none => [false, false]
  | false, some false => [false, true]
  | false, some true => [true]
  | true, none => [false]
  | true, some false => [true, false]
  | true, some true => [true, true]
theorem chart_cover (b : Bool) (x : X) : ∃ i y, x = put (chart b i) y := by
  obtain ⟨a, c, y, rfl⟩ : ∃ a c y, x = cons a (cons c y) :=
    ⟨x 0, tail x 0, tail (tail x), by rw [eta, eta]⟩
  cases b <;> cases a <;> cases c
  · exact ⟨none, y, rfl⟩
  · exact ⟨some false, y, rfl⟩
  · exact ⟨some true, cons false y, rfl⟩
  · exact ⟨some true, cons true y, rfl⟩
  · exact ⟨none, cons false y, rfl⟩
  · exact ⟨none, cons true y, rfl⟩
  · exact ⟨some false, y, rfl⟩
  · exact ⟨some true, y, rfl⟩
theorem shift_chart (b : Bool) (i : Option Bool) (x : X) :
    binaryShift b (put (chart b i) x) = put (chart (!b) i) x := by
  cases b <;> rcases i with _ | (_ | _) <;> rfl
theorem binaryShift_valid : Valid binaryShift := by
  constructor
  · intro b x
    obtain ⟨i, x, rfl⟩ := chart_cover b x
    rw [shift_chart, shift_chart, Bool.not_not]
  · intro b x n
    obtain ⟨i, x, rfl⟩ := chart_cover b x
    refine ⟨n + (chart b i).length, fun y hy => ?_⟩
    obtain ⟨z, rfl, hz⟩ := same_head hy
    rw [shift_chart, shift_chart]
    exact (hz.put_left _).weaken (Nat.le_add_right _ _)
  · intro b x y h
    obtain ⟨i, x, rfl⟩ := chart_cover b x
    obtain ⟨j, y, rfl⟩ := chart_cover b y
    rw [shift_chart, shift_chart]
    cases b <;> rcases i with _ | (_ | _) <;> rcases j with _ | (_ | _) <;>
      simp [chart, put, earlier_cons] at h ⊢ <;> exact h
def S : Equiv.Perm X := perm binaryShift_valid
theorem S_step (n : ℕ) (x : X) : S (put (addresses n) x) = put (addresses (n+1)) x := by
  cases n <;> rfl
theorem extract_stack {h : Pair} (hh : Valid h) :
    OnBox (comm (perm (stack_valid hh)) S) (put [true, false]) (perm hh) :=
  extract hh S S_step
theorem extract_in_box {α : Type*} {h : Pair} (hh : Valid h) (i j : X → α)
    (A R L : Equiv.Perm α) (hA : ∀ x, A (i x) = j (stack h false x))
    (hR : OnBox R i S) (hL : OnBox L j S) :
    OnBox (A * R * A⁻¹ * L⁻¹) (j ∘ put [true, false]) (perm hh) :=
  (transport i j A R L (perm (stack_valid hh)) S hA hR hL).comp (extract_stack hh)
def parallel {α : Type*} (P : ι → Equiv.Perm α) : Equiv.Perm (ι × α) where
  toFun x := (x.1, P x.1 x.2)
  invFun x := (x.1, (P x.1).symm x.2)
  left_inv := by rintro ⟨t, x⟩; simp
  right_inv := by rintro ⟨t, x⟩; simp
theorem parallel_box {α β : Type*} {P : ι → Equiv.Perm α} {Q : ι → Equiv.Perm β}
    {i : β → α} (h : ∀ t, OnBox (P t) i (Q t)) :
    OnBox (parallel P) (fun x : ι × β => (x.1, i x.2)) (parallel Q) := by
  constructor
  · rintro ⟨t, x⟩
    exact congrArg (Prod.mk t) ((h t).1 x)
  · rintro ⟨t, x⟩ hx
    have hm : ¬ ∃ y, x = i y := by
      rintro ⟨y, rfl⟩
      exact hx ⟨(t, y), rfl⟩
    exact congrArg (Prod.mk t) ((h t).2 x hm)
theorem extract_many {α : Type*} {h : ι → Pair} (hh : ∀ t, Valid (h t))
    (i j : ι × X → α) (A R L : Equiv.Perm α)
    (hA : ∀ t x, A (i (t, x)) = j (t, stack (h t) false x))
    (hR : OnBox R i (parallel (fun _ => S))) (hL : OnBox L j (parallel (fun _ => S))) :
    OnBox (A * R * A⁻¹ * L⁻¹) (fun x : ι × X => j (x.1, put [true, false] x.2))
      (parallel (fun t => perm (hh t))) := by
  have a := transport i j A R L (parallel (fun t => perm (stack_valid (hh t))))
    (parallel (fun _ => S)) (fun x => hA x.1 x.2) hR hL
  exact a.comp (parallel_box (fun t => extract_stack (hh t)))
noncomputable def program (d : Option ι → Word) (T : ι → Pair → Pair) : Pair → Pair :=
  solve d (fun i f => stack (T i f))
theorem program_family {d : Option ι → Word} (hd : Sep d) (hl : ∀ i, 0 < (d i).length)
    {T : ι → Pair → Pair} (hT : ∀ i, Family (T i)) : Family (program d T) :=
  solve_family hd hl (fun i => stack_family (hT i))
theorem program_free {d : Option ι → Word} (hd : Sep d) (hl : ∀ i, 0 < (d i).length)
    {T : ι → Pair → Pair} (hT : ∀ i, Family (T i)) (q : Pair) (b : Bool) (x : X) :
    program d T q b (put (d none) x) = put (d none) (q b x) :=
  (solve_spec hd hl (fun i => (stack_family (hT i)).target) q).1 none b x
theorem program_read {α : Type*} {d : Option ι → Word} (hd : Sep d)
    (hl : ∀ i, 0 < (d i).length) {T : ι → Pair → Pair} (hT : ∀ i, Family (T i))
    {q : Pair} (hq : Valid q) (t : ι) (i j : X → α) (A R L : Equiv.Perm α)
    (hA : ∀ x, A (i x) = j (program d T q false x))
    (hR : OnBox R (i ∘ put (d (some t))) S) (hL : OnBox L (j ∘ put (d (some t))) S) :
    OnBox (A * R * A⁻¹ * L⁻¹) ((j ∘ put (d (some t))) ∘ put [true, false])
      (perm ((hT t).valid _ ((program_family hd hl hT).valid q hq))) := by
  refine extract_in_box ((hT t).valid _ ((program_family hd hl hT).valid q hq))
    _ _ A R L ?_ hR hL
  intro x
  have he : program d T q false (put (d (some t)) x) =
      put (d (some t)) (stack (T t (program d T q)) false x) :=
    (solve_spec hd hl (fun k => (stack_family (hT k)).target) q).1 (some t) false x
  simp only [Function.comp_apply, hA, he]
end K2179.Insert
end

-- K2179.Charts
section
namespace K2179.Charts
noncomputable section
abbrev Line := ℝ ≃o ℝ
def dyad : Subring ℝ := Subring.closure (Set.range fun n : ℤ => (2 : ℝ) ^ n)
theorem two_pow (n : ℤ) : (2 : ℝ) ^ n ∈ dyad := Subring.subset_closure ⟨n, rfl⟩
def TwoPieces (h : Line) : Prop :=
  ∃ (n : ℤ) (t u v : ℝ), t ∈ dyad ∧ u ∈ dyad ∧ v ∈ dyad ∧
    (∀ x, x ≤ t → h x = (2 : ℝ) ^ (n+1) * x + u) ∧
    (∀ x, t ≤ x → h x = (2 : ℝ) ^ n * x + v)
theorem TwoPieces.preserves {h : Line} (hp : TwoPieces h) (x : ℝ) :
    h x ∈ dyad ↔ x ∈ dyad := by
  obtain ⟨n, t, u, v, _, hu, hv, hl, hr⟩ := hp
  have aff (k : ℤ) (w : ℝ) (hw : w ∈ dyad) :
      (2 : ℝ) ^ k * x + w ∈ dyad ↔ x ∈ dyad := by
    constructor
    · intro hx
      have a := dyad.mul_mem (two_pow (-k)) (dyad.sub_mem hx hw)
      rw [add_sub_cancel_right, zpow_neg, inv_mul_cancel_left₀ (by positivity)] at a
      exact a
    · exact fun hx => dyad.add_mem (dyad.mul_mem (two_pow k) hx) hw
  rcases le_total x t with hx | hx
  · rw [hl _ hx]; exact aff _ _ hu
  · rw [hr _ hx]; exact aff _ _ hv
theorem interpolate {a b c d : ℝ} (ha : a ∈ dyad) (hb : b ∈ dyad)
    (hc : c ∈ dyad) (hd : d ∈ dyad) (hab : a < b) (hcd : c < d) :
    ∃ h : Line, TwoPieces h ∧ h a = c ∧ h b = d := by
  have hx : 0 < b - a := by linarith
  have hy : 0 < d - c := by linarith
  obtain ⟨n, h₁, h₂⟩ := exists_mem_Ico_zpow (div_pos hy hx) (show (1 : ℝ) < 2 by norm_num)
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] at h₂
  let r := (2 : ℝ)^n
  have pos : 0 < r := by unfold r; positivity
  have lo : r * (b-a) ≤ d-c := (le_div_iff₀ hx).mp h₁
  have hi : d-c < r * 2 * (b-a) := (div_lt_iff₀ hx).mp h₂
  let t := a + ((d-c)/r - (b-a))
  let u := c - 2*r*a
  let v := d - r*b
  have eq : r*t = r*a + (d-c) - r*(b-a) := by
    dsimp only [t]
    rw [mul_add, mul_sub r (_ / r), mul_div_cancel₀ _ pos.ne']
    ring
  have at₁ : a ≤ t := le_of_mul_le_mul_left (by linarith [eq]) pos
  have at₂ : t ≤ b := le_of_mul_le_mul_left (by linarith [eq]) pos
  have ht : t ∈ dyad := by
    have hi' : r⁻¹ ∈ dyad := by
      rw [← zpow_neg (2 : ℝ) n]; exact two_pow _
    unfold t
    rw [div_eq_mul_inv]
    exact dyad.add_mem ha (dyad.sub_mem (dyad.mul_mem (dyad.sub_mem hd hc) hi') (dyad.sub_mem hb ha))
  have hu : u ∈ dyad := dyad.sub_mem hc
    (dyad.mul_mem (dyad.mul_mem (by simp) (two_pow n)) ha)
  have hv : v ∈ dyad := dyad.sub_mem hd (dyad.mul_mem (two_pow n) hb)
  have join : 2*r*t + u = r*t + v := by unfold u v; linarith [eq]
  let f (x : ℝ) := min (2*r*x + u) (r*x + v)
  have left (x : ℝ) (h : x ≤ t) : f x = 2*r*x + u :=
    min_eq_left (by linarith [mul_le_mul_of_nonneg_left h pos.le])
  have right (x : ℝ) (h : t ≤ x) : f x = r*x + v :=
    min_eq_right (by linarith [mul_le_mul_of_nonneg_left h pos.le])
  have mono : StrictMono f := by
    intro x y h
    have lt := mul_lt_mul_of_pos_left h pos
    exact lt_min (lt_of_le_of_lt (min_le_left _ _) (by linarith))
      (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have onto : Function.Surjective f := by
    intro y
    rcases le_total y (r*t + v) with h | h
    · have le : (y-u)/(2*r) ≤ t := (div_le_iff₀ (by positivity)).mpr (by linarith)
      exact ⟨_, (left _ le).trans (by rw [mul_div_cancel₀ _ (by positivity)]; ring)⟩
    · have le : t ≤ (y-v)/r := (le_div_iff₀ pos).mpr (by linarith)
      exact ⟨_, (right _ le).trans (by rw [mul_div_cancel₀ _ pos.ne']; ring)⟩
  refine ⟨StrictMono.orderIsoOfSurjective f mono onto, ⟨n, t, u, v, ht, hu, hv, ?_, right⟩, ?_, ?_⟩
  · intro x hx'
    change f x = _
    rw [left _ hx', zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    unfold r
    ring
  · exact (left _ at₁).trans (by unfold u; ring)
  · exact (right _ at₂).trans (by unfold v; ring)
end
end K2179.Charts
end

-- K2179.Split
section
namespace K2179.Split
open K2179.Insert K2179.Charts
noncomputable section
abbrev project : X → unitInterval := Real.fromBinary
def value (x : X) : ℝ := project x
theorem project_onto : Function.Surjective project := Real.fromBinary_surjective
theorem project_continuous : Continuous project := Real.fromBinary_continuous
theorem value_bounds (x : X) : 0 ≤ value x ∧ value x ≤ 1 := (project x).property
theorem value_onto {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∃ x, value x = t := by
  obtain ⟨x, hx⟩ := project_onto ⟨t, ht⟩
  exact ⟨x, congrArg (fun z : unitInterval => (z : ℝ)) hx⟩
theorem project_eq {x y : X} : project x = project y ↔ value x = value y :=
  Subtype.ext_iff
theorem value_cons (a : Bool) (x : X) :
    value (cons a x) = ((if a then 1 else 0) + value x) / 2 := by
  let d (z : X) := fun n => finTwoEquiv.symm (z n)
  change Real.ofDigits (d (cons a x)) = ((if a then 1 else 0) + Real.ofDigits (d x)) / 2
  rw [Real.ofDigits_eq_sum_add_ofDigits (d (cons a x)) 1]
  have ht : (fun i => d (cons a x) (i + 1)) = d x := rfl
  rw [ht, Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm]
  have hd : d (cons a x) 0 = (if a then 1 else 0 : Fin 2) := by cases a <;> rfl
  rw [hd]
  cases a <;> norm_num <;> ring
def low : X := fun _ => false
def high : X := fun _ => true
@[simp] theorem value_low : value low = 0 := by
  have e : cons false low = low := eta low
  have h := value_cons false low
  rw [e] at h
  norm_num at h
  linarith
@[simp] theorem value_high : value high = 1 := by
  have e : cons true high = high := eta high
  have h := value_cons true high
  rw [e] at h
  norm_num at h
  linarith
def origin (u : Word) : ℝ := value (put u low)
def scale (u : Word) : ℝ := ((2 : ℝ) ^ u.length)⁻¹
theorem scale_pos (u : Word) : 0 < scale u := by unfold scale; positivity
theorem value_put (u : Word) (x : X) : value (put u x) = origin u + scale u * value x := by
  induction u with
  | nil => simp [put, origin, scale]
  | cons a u ih =>
    have s : scale (a :: u) = scale u / 2 := by
      simp only [scale, List.length_cons, pow_succ, mul_inv]
      ring
    have e : origin (a :: u) = ((if a then 1 else 0) + origin u) / 2 :=
      value_cons a (put u low)
    rw [put, value_cons, ih, s, e]
    ring
theorem value_put_eq (u : Word) {x y : X} :
    value (put u x) = value (put u y) ↔ value x = value y := by
  rw [value_put, value_put, add_right_inj, mul_right_inj' (scale_pos u).ne']
theorem value_put_lt (u : Word) {x y : X} :
    value (put u x) < value (put u y) ↔ value x < value y := by
  rw [value_put, value_put, add_lt_add_iff_left, mul_lt_mul_iff_of_pos_left (scale_pos u)]
theorem value_put_le (u : Word) {x y : X} :
    value (put u x) ≤ value (put u y) ↔ value x ≤ value y := by
  rw [← not_lt, ← not_lt (a := value y), value_put_lt]
theorem scale_mem (u : Word) : scale u ∈ dyad := by
  have h := two_pow (-(u.length : ℤ))
  rwa [zpow_neg, zpow_natCast] at h
theorem origin_mem (u : Word) : origin u ∈ dyad := by
  induction u with
  | nil => simp [origin, put]
  | cons a u ih =>
    have h : (2 : ℝ)⁻¹ ∈ dyad := by simpa using two_pow (-1)
    have e : origin (a :: u) = ((if a then 1 else 0) + origin u) / 2 :=
      value_cons a (put u low)
    rw [e, div_eq_mul_inv]
    exact dyad.mul_mem (dyad.add_mem (by cases a <;> simp) ih) h
theorem value_put_mem (u : Word) (x : X) : value (put u x) ∈ dyad ↔ value x ∈ dyad := by
  rw [value_put]
  constructor
  · intro h
    have h' := dyad.sub_mem h (origin_mem u)
    rw [add_sub_cancel_left] at h'
    have hm := dyad.mul_mem (two_pow (u.length : ℤ)) h'
    rw [zpow_natCast, scale, mul_inv_cancel_left₀ (by positivity)] at hm
    exact hm
  · exact fun h => dyad.add_mem (origin_mem u) (dyad.mul_mem (scale_mem u) h)
variable {x y z : X}
theorem earlier_total (h : x ≠ y) : Earlier x y ∨ Earlier y x := by
  classical
  have hd := Function.ne_iff.mp h
  let i := Nat.find hd
  have hi : x i ≠ y i := Nat.find_spec hd
  have eq : Agree i x y := fun j hj => not_not.mp (Nat.find_min hd hj)
  cases a : x i <;> cases b : y i
  · exact (hi (a.trans b.symm)).elim
  · exact Or.inl ⟨i, eq, a, b⟩
  · exact Or.inr ⟨i, eq.symm, b, a⟩
  · exact (hi (a.trans b.symm)).elim
theorem earlier_asymm (h : Earlier x y) (k : Earlier y x) : False := by
  obtain ⟨i, hi, xi, yi⟩ := h
  obtain ⟨j, hj, yj, xj⟩ := k
  rcases lt_trichotomy i j with lt | eq | gt
  · have he := hj i lt
    rw [yi, xi] at he
    contradiction
  · subst j
    rw [xi] at xj
    contradiction
  · have he := hi j gt
    rw [xj, yj] at he
    contradiction
theorem first_difference (h : Earlier x y) :
    ∃ u s t, x = put u (cons false s) ∧ y = put u (cons true t) := by
  obtain ⟨i, hi, hx, hy⟩ := h
  induction i generalizing x y with
  | zero =>
    refine ⟨[], tail x, tail y, ?_, ?_⟩
    · rw [put, ← hx, eta]
    · rw [put, ← hy, eta]
  | succ i ih =>
    have eq : Agree i (tail x) (tail y) :=
      fun j hj => hi (j + 1) (Nat.succ_lt_succ hj)
    obtain ⟨u, s, t, he, hk⟩ := ih eq hx hy
    refine ⟨x 0 :: u, s, t, ?_, ?_⟩
    · rw [put, ← he, eta]
    · rw [put, ← hk, hi 0 (Nat.zero_lt_succ _), eta]
theorem earlier_bounds (h : Earlier x y) :
    value x ≤ value y ∧ value x < 1 ∧ 0 < value y := by
  obtain ⟨u, s, t, rfl, rfl⟩ := first_difference h
  refine ⟨(value_put_le u).mpr ?_, ?_, ?_⟩
  · simp only [value_cons, Bool.false_eq_true, ↓reduceIte]
    linarith [(value_bounds s).2, (value_bounds t).1]
  · apply lt_of_lt_of_le _ (value_bounds (put u high)).2
    apply (value_put_lt u).mpr
    simp only [value_cons, value_high, Bool.false_eq_true, ↓reduceIte]
    linarith [(value_bounds s).2]
  · apply lt_of_le_of_lt (value_bounds (put u low)).1
    apply (value_put_lt u).mpr
    simp only [value_cons, value_low, ↓reduceIte]
    linarith [(value_bounds t).1]
theorem earlier_of_lt (h : value x < value y) : Earlier x y := by
  have ne : x ≠ y := fun e => h.ne (congrArg value e)
  exact (earlier_total ne).resolve_right (fun he => h.not_ge (earlier_bounds he).1)
theorem eq_low (h : value x = 0) : x = low := by
  by_contra hn
  rcases earlier_total hn with he | he
  · linarith [(earlier_bounds he).2.2, value_low]
  · linarith [(earlier_bounds he).2.2]
theorem eq_high (h : value x = 1) : x = high := by
  by_contra hn
  rcases earlier_total hn with he | he
  · linarith [(earlier_bounds he).2.1]
  · linarith [(earlier_bounds he).2.1, value_high]
theorem fiber_pair (h : Earlier x y) (e : value x = value y) :
    ∃ u, x = put u (cons false high) ∧ y = put u (cons true low) := by
  obtain ⟨u, s, t, rfl, rfl⟩ := first_difference h
  have v := (value_put_eq u).mp e
  simp only [value_cons, Bool.false_eq_true, ↓reduceIte] at v
  have es : s = high := eq_high (by linarith [(value_bounds s).2, (value_bounds t).1])
  have et : t = low := eq_low (by linarith [(value_bounds s).2, (value_bounds t).1])
  exact ⟨u, by rw [es], by rw [et]⟩
theorem no_middle (h : Earlier x y) (e : value x = value y)
    (hx : Earlier x z) (hy : Earlier z y) : False := by
  obtain ⟨u, rfl, rfl⟩ := fiber_pair h e
  by_cases hz : ∃ t, z = put u t
  · obtain ⟨t, rfl⟩ := hz
    rw [earlier_put] at hx hy
    have ex := (earlier_cons false (t 0) high (tail t)).mp (by rwa [eta])
    have ey := (earlier_cons (t 0) true (tail t) low).mp (by rwa [eta])
    have nh : ¬ Earlier high (tail t) := fun he => by
      linarith [value_high, (earlier_bounds he).2.1]
    have nl : ¬ Earlier (tail t) low := fun he => by
      linarith [value_low, (earlier_bounds he).2.2]
    cases h0 : t 0 <;> simp [h0, nh, nl] at ex ey
  · exact earlier_asymm ((earlier_replace hz (cons true low)).1.mp hx) hy
theorem earlier_trans (h : Earlier x y) (k : Earlier y z) : Earlier x z := by
  obtain ⟨i, hi, xi, yi⟩ := h
  obtain ⟨j, hj, yj, zj⟩ := k
  rcases lt_trichotomy i j with lt | eq | gt
  · exact ⟨i, fun n hn => (hi n hn).trans (hj n (hn.trans lt)), xi,
      (hj i lt).symm.trans yi⟩
  · subst j
    rw [yi] at yj
    contradiction
  · exact ⟨j, fun n hn => (hi n (hn.trans gt)).trans (hj n hn), (hi j gt).trans yj, zj⟩
variable {f g : Pair}
theorem preserves_fiber (hf : Valid f) (b : Bool) (e : value x = value y) :
    value (f b x) = value (f b y) := by
  have aux : ∀ s t : X, value s = value t → ¬ value (f b s) < value (f b t) := by
    intro s t hs ht
    obtain ⟨r, hsr, hrt⟩ := exists_between ht
    obtain ⟨z, rfl⟩ := value_onto
      (show r ∈ Set.Icc (0 : ℝ) 1 from
        ⟨(value_bounds _).1.trans hsr.le, hrt.le.trans (value_bounds _).2⟩)
    have h₁ := hf.inc (!b) _ _ (earlier_of_lt hsr)
    have h₂ := hf.inc (!b) _ _ (earlier_of_lt hrt)
    rw [hf.undo b] at h₁ h₂
    exact no_middle (earlier_trans h₁ h₂) hs h₁ h₂
  exact le_antisymm (le_of_not_gt (aux y x e.symm)) (le_of_not_gt (aux x y e))
def address (t : unitInterval) : X := Classical.choose (project_onto t)
@[simp] theorem project_address (t : unitInterval) : project (address t) = t :=
  Classical.choose_spec (project_onto t)
def act (f : Pair) (b : Bool) (t : unitInterval) : unitInterval :=
  project (f b (address t))
theorem act_project (hf : Valid f) (b : Bool) (x : X) :
    act f b (project x) = project (f b x) :=
  project_eq.mpr (preserves_fiber hf b (project_eq.mp (project_address (project x))))
theorem act_undo (hf : Valid f) (b : Bool) (t : unitInterval) :
    act f (!b) (act f b t) = t := by
  obtain ⟨x, rfl⟩ := project_onto t
  rw [act_project hf, act_project hf, hf.undo b]
theorem act_mono (hf : Valid f) (b : Bool) : Monotone (act f b) := by
  intro s t hst
  obtain ⟨x, rfl⟩ := project_onto s
  obtain ⟨y, rfl⟩ := project_onto t
  rcases hst.eq_or_lt with e | h
  · rw [e]
  rw [act_project hf, act_project hf]
  exact (earlier_bounds (hf.inc b _ _ (earlier_of_lt (show value x < value y from h)))).1
def descend (hf : Valid f) : unitInterval ≃o unitInterval where
  toFun := act f false
  invFun := act f true
  left_inv := act_undo hf false
  right_inv := act_undo hf true
  map_rel_iff' := by
    intro x y
    change act f false x ≤ act f false y ↔ x ≤ y
    refine ⟨fun h => ?_, fun h => act_mono hf false h⟩
    have he := act_mono hf (!false) h
    rwa [act_undo hf, act_undo hf] at he
@[simp] theorem descend_project (hf : Valid f) (x : X) :
    descend hf (project x) = project (f false x) := act_project hf false x
@[simp] theorem descend_symm_project (hf : Valid f) (x : X) :
    (descend hf).symm (project x) = project (f true x) := act_project hf true x
@[simp] theorem descend_blank : descend blank_valid = 1 := by
  apply OrderIso.ext
  funext t
  obtain ⟨x, rfl⟩ := project_onto t
  rw [descend_project]
  rfl
theorem descend_compose (hg : Valid g) (hf : Valid f) :
    descend (hg.compose hf) = descend hg * descend hf := by
  apply OrderIso.ext
  funext t
  obtain ⟨x, rfl⟩ := project_onto t
  change descend (hg.compose hf) (project x) = descend hg (descend hf (project x))
  rw [descend_project, descend_project, descend_project]
  rfl
theorem descend_flip (hf : Valid f) :
    descend (hf.flip true) = (descend hf)⁻¹ := by
  apply OrderIso.ext
  funext t
  rfl
theorem descend_injective (hf : Valid f) (hg : Valid g)
    (he : descend hf = descend hg) : f = g := by
  have same : ∀ b x, value (f b x) = value (g b x) := by
    intro b x
    apply project_eq.mp
    cases b
    · rw [← descend_project hf, ← descend_project hg, he]
    · rw [← descend_symm_project hf, ← descend_symm_project hg, he]
  have aux : ∀ {p q : Pair}, Valid p → Valid q → ∀ b,
      (∀ x, value (p b x) = value (q b x)) → ∀ x, ¬ Earlier (p b x) (q b x) := by
    intro p q hp hq b e x h
    let z := q (!b) (p b x)
    have hz : Earlier z x := by
      have hh := hq.inc (!b) _ _ h
      rwa [hq.undo b] at hh
    have qz : q b z = p b x := by
      simpa only [Bool.not_not] using hq.undo (!b) (p b x)
    have hl := hp.inc b _ _ hz
    have hv := (e z).trans ((congrArg value qz).trans (e x))
    exact no_middle (earlier_trans hl h) hv hl h
  funext b x
  by_contra hn
  exact (earlier_total hn).elim (aux hf hg b (same b) x)
    (aux hg hf b (fun y => (same b y).symm) x)
theorem denominator {r : ℝ} (h : r ∈ dyad) :
    ∃ (n : ℕ) (z : ℤ), (2 : ℝ) ^ n * r = z := by
  unfold dyad at h
  induction h using Subring.closure_induction with
  | mem r hr =>
    obtain ⟨k, rfl⟩ := hr
    cases k with
    | ofNat n => exact ⟨0, (2 : ℤ) ^ n, by simp⟩
    | negSucc n =>
      refine ⟨n + 1, 1, ?_⟩
      change (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (Int.negSucc n) = ((1 : ℤ) : ℝ)
      rw [zpow_negSucc, mul_inv_cancel₀ (by positivity), Int.cast_one]
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨0, 1, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨n, z, hz⟩ := ha
    obtain ⟨m, w, hw⟩ := hb
    refine ⟨n + m, 2 ^ m * z + 2 ^ n * w, ?_⟩
    push_cast
    rw [pow_add, ← hz, ← hw]
    ring
  | neg a _ ha =>
    obtain ⟨n, z, hz⟩ := ha
    exact ⟨n, -z, by rw [mul_neg, hz, Int.cast_neg]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨n, z, hz⟩ := ha
    obtain ⟨m, w, hw⟩ := hb
    refine ⟨n + m, z * w, ?_⟩
    rw [pow_add, Int.cast_mul, ← hz, ← hw]
    ring
def Boundary (x : X) : Prop :=
  x = low ∨ x = high ∨ ∃ y, x ≠ y ∧ value x = value y
theorem boundary_cons (a : Bool) (h : Boundary x) : Boundary (cons a x) := by
  rcases h with h | h | ⟨y, hn, he⟩
  · subst x
    cases a
    · exact Or.inl (eta low)
    · refine Or.inr (Or.inr ⟨cons false high, ?_, ?_⟩)
      · intro e
        have he : true = false := congrFun e 0
        contradiction
      · norm_num [value_cons]
  · subst x
    cases a
    · refine Or.inr (Or.inr ⟨cons true low, ?_, ?_⟩)
      · intro e
        have he : false = true := congrFun e 0
        contradiction
      · norm_num [value_cons]
    · exact Or.inr (Or.inl (eta high))
  · refine Or.inr (Or.inr ⟨cons a y, ?_, ?_⟩)
    · intro e
      exact hn (funext fun i => congrFun e (i + 1))
    · rw [value_cons, value_cons, he]
theorem boundary_of_denominator (n : ℕ) (z : ℤ) (h : (2 : ℝ) ^ n * value x = z) :
    Boundary x := by
  induction n generalizing z x with
  | zero =>
    rw [pow_zero, one_mul] at h
    have v := value_bounds x
    have l : (0 : ℝ) ≤ z := h ▸ v.1
    have r : (z : ℝ) ≤ 1 := h ▸ v.2
    have zl : 0 ≤ z := by exact_mod_cast l
    have zr : z ≤ 1 := by exact_mod_cast r
    rcases show z = 0 ∨ z = 1 by omega with hz | hz
    · exact Or.inl (eq_low (by simpa [hz] using h))
    · exact Or.inr (Or.inl (eq_high (by simpa [hz] using h)))
  | succ n ih =>
    have head := value_cons (x 0) (tail x)
    rw [eta] at head
    rw [head, pow_succ] at h
    have ht : Boundary (tail x) := by
      cases e : x 0
      · apply ih z
        simp only [e, Bool.false_eq_true, ↓reduceIte] at h
        linarith
      · apply ih (z - 2 ^ n)
        simp only [e, ↓reduceIte] at h
        push_cast
        linarith
    simpa only [eta] using boundary_cons (x 0) ht
theorem pair_dyadic (h : Earlier x y) (e : value x = value y) : value x ∈ dyad := by
  obtain ⟨u, rfl, _⟩ := fiber_pair h e
  apply (value_put_mem u _).mpr
  rw [value_cons, value_high]
  convert two_pow (-1) using 1
  norm_num
theorem dyadic_iff (x : X) : value x ∈ dyad ↔ Boundary x := by
  constructor
  · intro hd
    obtain ⟨n, z, hz⟩ := denominator hd
    exact boundary_of_denominator n z hz
  · rintro (rfl | rfl | ⟨y, hn, he⟩)
    · simp
    · simp
    rcases earlier_total hn with h | h
    · exact pair_dyadic h he
    · rw [he]
      exact pair_dyadic h he.symm
theorem low_fixed (hf : Valid f) (b : Bool) : f b low = low := by
  by_contra hn
  rcases earlier_total hn with h | h
  · linarith [(earlier_bounds h).2.2, value_low]
  · have h' := hf.inc (!b) _ _ h
    rw [hf.undo b] at h'
    linarith [(earlier_bounds h').2.2, value_low]
theorem high_fixed (hf : Valid f) (b : Bool) : f b high = high := by
  by_contra hn
  rcases earlier_total hn with h | h
  · have h' := hf.inc (!b) _ _ h
    rw [hf.undo b] at h'
    linarith [(earlier_bounds h').2.1, value_high]
  · linarith [(earlier_bounds h).2.1, value_high]
theorem boundary_map (hf : Valid f) (b : Bool) (hx : Boundary x) : Boundary (f b x) := by
  rcases hx with rfl | rfl | ⟨y, hn, he⟩
  · exact Or.inl (low_fixed hf b)
  · exact Or.inr (Or.inl (high_fixed hf b))
  refine Or.inr (Or.inr ⟨f b y, ?_, preserves_fiber hf b he⟩)
  intro e
  apply hn
  exact (hf.undo b x).symm.trans ((congrArg (f (!b)) e).trans (hf.undo b y))
theorem value_preserves (hf : Valid f) (b : Bool) (x : X) :
    value (f b x) ∈ dyad ↔ value x ∈ dyad := by
  rw [dyadic_iff, dyadic_iff]
  refine ⟨fun h => ?_, boundary_map hf b⟩
  simpa only [hf.undo b] using boundary_map hf (!b) h
theorem descend_preserves (hf : Valid f) (t : unitInterval) :
    (descend hf t : ℝ) ∈ dyad ↔ (t : ℝ) ∈ dyad := by
  obtain ⟨x, rfl⟩ := project_onto t
  rw [descend_project]
  exact value_preserves hf false x
def cylinder (u : Word) (t : unitInterval) : unitInterval :=
  project (put u (address t))
@[simp] theorem cylinder_project (u : Word) (x : X) :
    cylinder u (project x) = project (put u x) :=
  project_eq.mpr ((value_put_eq u).mpr (project_eq.mp (project_address (project x))))
theorem cylinder_affine (u : Word) (t : unitInterval) :
    (cylinder u t : ℝ) = origin u + scale u * (t : ℝ) := by
  obtain ⟨x, rfl⟩ := project_onto t
  rw [cylinder_project]
  exact value_put u x
theorem cylinder_strict (u : Word) : StrictMono (cylinder u) := by
  intro s t h
  obtain ⟨x, rfl⟩ := project_onto s
  obtain ⟨y, rfl⟩ := project_onto t
  rw [cylinder_project, cylinder_project]
  exact (value_put_lt u).mpr h
theorem cylinder_preserves (u : Word) (t : unitInterval) :
    (cylinder u t : ℝ) ∈ dyad ↔ (t : ℝ) ∈ dyad := by
  obtain ⟨x, rfl⟩ := project_onto t
  rw [cylinder_project]
  exact value_put_mem u x
theorem cylinder_append (u v : Word) (t : unitInterval) :
    cylinder (u ++ v) t = cylinder u (cylinder v t) := by
  obtain ⟨x, rfl⟩ := project_onto t
  rw [cylinder_project, cylinder_project, cylinder_project, put_append]
def cell (u : Word) : Set ℝ := Set.Icc (origin u) (origin u + scale u)
theorem cell_mem (u : Word) (t : unitInterval) : (cylinder u t : ℝ) ∈ cell u := by
  rw [cylinder_affine]
  have hp := (scale_pos u).le
  exact ⟨le_add_of_nonneg_right (mul_nonneg hp t.property.1),
    by linarith [mul_le_of_le_one_right hp t.property.2]⟩
theorem cell_surj (u : Word) {t : ℝ} (ht : t ∈ cell u) :
    ∃ s : unitInterval, (cylinder u s : ℝ) = t := by
  let s : unitInterval := ⟨(t - origin u) / scale u, div_nonneg (sub_nonneg.mpr ht.1)
    (scale_pos u).le, (div_le_one (scale_pos u)).mpr (by linarith [ht.2])⟩
  refine ⟨s, ?_⟩
  rw [cylinder_affine]
  change origin u + scale u * ((t - origin u) / scale u) = t
  rw [mul_div_cancel₀ _ (scale_pos u).ne', add_sub_cancel]
def intervalChart (u : Word) : unitInterval ≃o cell u :=
  StrictMono.orderIsoOfSurjective (fun t => ⟨(cylinder u t : ℝ), cell_mem u t⟩)
    (fun _ _ h => cylinder_strict u h) (by
      intro y
      obtain ⟨t, ht⟩ := cell_surj u y.property
      exact ⟨t, Subtype.ext ht⟩)
theorem intervalChart_project (u : Word) (x : X) :
    (intervalChart u (project x) : ℝ) = value (put u x) := by
  change (cylinder u (project x) : ℝ) = _
  rw [cylinder_project]
  rfl
theorem intervalChart_preserves (u : Word) (t : unitInterval) :
    (intervalChart u t : ℝ) ∈ dyad ↔ (t : ℝ) ∈ dyad := cylinder_preserves u t
theorem descend_call (hf : Valid f) (hg : Valid g) {u v : Word}
    (h : ∀ x, f false (put u x) = put v (g false x)) (t : unitInterval) :
    descend hf (cylinder u t) = cylinder v (descend hg t) := by
  obtain ⟨x, rfl⟩ := project_onto t
  rw [cylinder_project, descend_project, h, descend_project, cylinder_project]
theorem descend_pack {ι : Type*} {d : ι → Word} {F : ι → Pair} (hd : Sep d)
    (hF : ∀ i, Valid (F i)) (i : ι) (t : unitInterval) :
    descend (pack_valid hd hF) (cylinder (d i) t) = cylinder (d i) (descend (hF i) t) :=
  descend_call _ _ (pack_in hd F false i) t
end
end K2179.Split
end

-- K2179.Unsplit
section
namespace K2179.Split
open K2179.Insert K2179.Charts
noncomputable section
variable {x y : X} {f g : Pair}
theorem stable_left (h : Earlier x y) :
    ∃ m, ∀ z, Agree m x z → Earlier z y := by
  obtain ⟨i, he, hx, hy⟩ := h
  exact ⟨i + 1, fun z hz => ⟨i, fun j hj => (hz j (by omega)).symm.trans (he j hj),
    (hz i (Nat.lt_succ_self _)).symm.trans hx, hy⟩⟩
theorem stable_right (h : Earlier x y) :
    ∃ m, ∀ z, Agree m y z → Earlier x z := by
  obtain ⟨i, he, hx, hy⟩ := h
  exact ⟨i + 1, fun z hz => ⟨i, fun j hj => (he j hj).trans (hz j (by omega)), hx,
    (hz i (Nat.lt_succ_self _)).symm.trans hy⟩⟩
theorem take_prefix (x : X) (n : ℕ) :
    ∃ (u : Word) (a : Bool) (s : X), u.length = n ∧ x = put u (cons a s) := by
  induction n generalizing x with
  | zero => exact ⟨[], x 0, tail x, rfl, (eta x).symm⟩
  | succ n ih =>
    obtain ⟨u, a, s, hu, he⟩ := ih (tail x)
    exact ⟨x 0 :: u, a, s, by rw [List.length_cons, hu], by rw [put, ← he, eta]⟩
theorem lt_right_half (x : X) (h : Earlier x (cons true low)) : x 0 = false := by
  rcases (earlier_cons (x 0) true (tail x) low).mp (by rwa [eta]) with h | h
  · exact h.1
  · exfalso
    linarith [(earlier_bounds h.2).2.2, value_low]
theorem gt_left_half (x : X) (h : Earlier (cons false high) x) : x 0 = true := by
  rcases (earlier_cons false (x 0) high (tail x)).mp (by rwa [eta]) with h | h
  · exact h.2
  · exfalso
    linarith [(earlier_bounds h.2).2.1, value_high]
theorem separator (x : X) (n : ℕ) :
    (∃ z, Earlier x z ∧ ∀ y, Agree n x y → Earlier y z → Agree (n + 1) x y) ∨
    (∃ z, Earlier z x ∧ ∀ y, Agree n x y → Earlier z y → Agree (n + 1) x y) := by
  obtain ⟨u, a, s, rfl, rfl⟩ := take_prefix x n
  cases a
  · left
    refine ⟨put u (cons true low), (earlier_put ..).mpr
      ((earlier_cons ..).mpr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
    intro y hy he
    obtain ⟨t, rfl, _⟩ := same_head (u := u) (x := cons false s) (y := y) (n := 0)
      (by simpa using hy)
    have ht := lt_right_half t ((earlier_put ..).mp he)
    have h : Agree 1 (cons false s) t := by
      intro i hi
      obtain rfl : i = 0 := by omega
      exact ht.symm
    rw [Nat.add_comm]
    exact h.put_left u
  · right
    refine ⟨put u (cons false high), (earlier_put ..).mpr
      ((earlier_cons ..).mpr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
    intro y hy he
    obtain ⟨t, rfl, _⟩ := same_head (u := u) (x := cons true s) (y := y) (n := 0)
      (by simpa using hy)
    have ht := gt_left_half t ((earlier_put ..).mp he)
    have h : Agree 1 (cons true s) t := by
      intro i hi
      obtain rfl : i = 0 := by omega
      exact ht.symm
    rw [Nat.add_comm]
    exact h.put_left u
theorem valid_of_order (undo : ∀ b x, f (!b) (f b x) = x)
    (inc : ∀ b x y, Earlier x y → Earlier (f b x) (f b y)) : Valid f := by
  refine ⟨undo, ?_, inc⟩
  intro b x n
  have cancel (z : X) : f b (f (!b) z) = z := by
    simpa only [Bool.not_not] using undo (!b) z
  induction n with
  | zero => exact ⟨0, fun _ _ i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih
    rcases separator (f b x) n with ⟨z, hz, hs⟩ | ⟨z, hz, hs⟩
    · have hh := inc (!b) _ _ hz
      rw [undo b] at hh
      obtain ⟨k, hk⟩ := stable_left hh
      refine ⟨max m k, fun y hy => hs _ (hm y (hy.weaken (le_max_left ..))) ?_⟩
      have h := inc b _ _ (hk y (hy.weaken (le_max_right ..)))
      rwa [cancel] at h
    · have hh := inc (!b) _ _ hz
      rw [undo b] at hh
      obtain ⟨k, hk⟩ := stable_right hh
      refine ⟨max m k, fun y hy => hs _ (hm y (hy.weaken (le_max_left ..))) ?_⟩
      have h := inc b _ _ (hk y (hy.weaken (le_max_right ..)))
      rwa [cancel] at h
def LeftAddress (x : X) : Prop := ∃ y, Earlier x y ∧ value x = value y
theorem not_left (h : Earlier x y) (e : value x = value y) : ¬ LeftAddress y := by
  rintro ⟨z, hz, he⟩
  exact no_middle (earlier_trans h hz) (e.trans he) h hz
theorem address_ext (e : project x = project y) (tag : LeftAddress x ↔ LeftAddress y) :
    x = y := by
  by_contra hn
  rcases earlier_total hn with h | h
  · exact not_left h (project_eq.mp e) (tag.mp ⟨y, h, project_eq.mp e⟩)
  · exact not_left h (project_eq.mp e.symm) (tag.mpr ⟨x, h, project_eq.mp e.symm⟩)
theorem earlier_iff :
    Earlier x y ↔ project x < project y ∨
      (project x = project y ∧ LeftAddress x ∧ ¬ LeftAddress y) := by
  constructor
  · intro h
    rcases (earlier_bounds h).1.eq_or_lt with he | hl
    · exact Or.inr ⟨project_eq.mpr he, ⟨y, h, he⟩, not_left h he⟩
    · exact Or.inl hl
  · rintro (h | ⟨he, hx, hy⟩)
    · exact earlier_of_lt h
    have hn : x ≠ y := fun e => hy (e ▸ hx)
    exact (earlier_total hn).resolve_right (fun h => hy ⟨x, h, project_eq.mp he.symm⟩)
theorem right_address (t : unitInterval) : ∃ x, project x = t ∧ ¬ LeftAddress x := by
  obtain ⟨x, rfl⟩ := project_onto t
  by_cases h : LeftAddress x
  · obtain ⟨y, hy, he⟩ := h
    exact ⟨y, project_eq.mpr he.symm, not_left hy he⟩
  · exact ⟨x, rfl, h⟩
theorem left_address {t : unitInterval} (h₀ : 0 < t) (h₁ : t < 1) (hd : (t : ℝ) ∈ dyad) :
    ∃ x, project x = t ∧ LeftAddress x := by
  obtain ⟨x, rfl⟩ := project_onto t
  have l : 0 < value x := h₀
  have r : value x < 1 := h₁
  rcases (dyadic_iff x).mp hd with h | h | ⟨y, hn, he⟩
  · rw [h, value_low] at l
    exact (lt_irrefl _ l).elim
  · rw [h, value_high] at r
    exact (lt_irrefl _ r).elim
  rcases earlier_total hn with h | h
  · exact ⟨x, rfl, y, h, he⟩
  · exact ⟨y, project_eq.mpr he.symm, x, h, he.symm⟩
abbrev UnitIso := unitInterval ≃o unitInterval
def Keeps (e : UnitIso) : Prop := ∀ t, (e t : ℝ) ∈ dyad ↔ (t : ℝ) ∈ dyad
variable {e : UnitIso}
theorem Keeps.symm (h : Keeps e) : Keeps e.symm := by
  intro t
  simpa only [e.apply_symm_apply] using (h (e.symm t)).symm
theorem lift_exists (h : Keeps e) (x : X) :
    ∃ y, project y = e (project x) ∧ (LeftAddress y ↔ LeftAddress x) := by
  by_cases left : LeftAddress x
  · obtain ⟨z, hz, he⟩ := left
    have dl := (earlier_bounds hz).2.2
    have dr := (earlier_bounds hz).2.1
    have he₀ : e 0 = 0 := e.map_bot
    have he₁ : e 1 = 1 := e.map_top
    have l : 0 < e (project x) := by
      rw [← he₀]
      exact e.strictMono (show 0 < value x by linarith)
    have r : e (project x) < 1 := by
      rw [← he₁]
      exact e.strictMono dr
    obtain ⟨y, hy, tag⟩ := left_address l r ((h _).mpr (pair_dyadic hz he))
    exact ⟨y, hy, iff_of_true tag ⟨z, hz, he⟩⟩
  · obtain ⟨y, hy, tag⟩ := right_address (e (project x))
    exact ⟨y, hy, iff_of_false tag left⟩
def liftPoint (h : Keeps e) (x : X) : X := Classical.choose (lift_exists h x)
@[simp] theorem project_liftPoint (h : Keeps e) (x : X) :
    project (liftPoint h x) = e (project x) := (Classical.choose_spec (lift_exists h x)).1
@[simp] theorem tag_liftPoint (h : Keeps e) (x : X) :
    LeftAddress (liftPoint h x) ↔ LeftAddress x := (Classical.choose_spec (lift_exists h x)).2
theorem liftPoint_inc (h : Keeps e) (x y : X) (he : Earlier x y) :
    Earlier (liftPoint h x) (liftPoint h y) := by
  rw [earlier_iff] at he ⊢
  simpa only [project_liftPoint, tag_liftPoint, e.lt_iff_lt, e.apply_eq_iff_eq] using he
theorem liftPoint_undo (h : Keeps e) (x : X) : liftPoint h.symm (liftPoint h x) = x :=
  address_ext (by simp) (by simp)
def lift (h : Keeps e) : Pair
  | false => liftPoint h
  | true => liftPoint h.symm
theorem lift_valid (h : Keeps e) : Valid (lift h) := by
  apply valid_of_order
  · rintro (_ | _) x
    · exact liftPoint_undo h x
    · exact liftPoint_undo h.symm x
  · rintro (_ | _)
    · exact liftPoint_inc h
    · exact liftPoint_inc h.symm
@[simp] theorem descend_lift (h : Keeps e) : descend (lift_valid h) = e := by
  apply OrderIso.ext
  funext t
  obtain ⟨x, rfl⟩ := project_onto t
  rw [descend_project]
  exact project_liftPoint h x
@[simp] theorem lift_descend (hf : Valid f) : lift (e := descend hf) (descend_preserves hf) = f :=
  descend_injective (lift_valid _) hf (descend_lift _)
end
end K2179.Split
end

-- K2179.UnitAction
section
namespace K2179.Split
open K2179.Insert K2179.Charts
noncomputable section
def orderPerm : Subgroup (Equiv.Perm X) where
  carrier := {p | ∀ x y, Earlier x y → Earlier (p x) (p y)}
  one_mem' := fun _ _ h => h
  mul_mem' := fun hp hq x y h => hp _ _ (hq x y h)
  inv_mem' := by
    intro p hp x y h
    have hn : p.symm x ≠ p.symm y := by
      intro e
      have e' := p.symm.injective e
      exact (earlier_of_ne_aux h e')
    rcases earlier_total hn with k | k
    · exact k
    · have hk := hp _ _ k
      rw [p.apply_symm_apply, p.apply_symm_apply] at hk
      exact (earlier_asymm h hk).elim
where
  earlier_of_ne_aux {x y : X} (h : Earlier x y) (he : x = y) : False := by
    subst y
    exact earlier_asymm h h
def fromPerm (p : orderPerm) : Pair
  | false => p.val
  | true => p.val.symm
theorem fromPerm_valid (p : orderPerm) : Valid (fromPerm p) := by
  apply valid_of_order
  · rintro (_ | _) x
    · exact p.val.symm_apply_apply x
    · exact p.val.apply_symm_apply x
  · rintro (_ | _)
    · exact p.property
    · exact (p⁻¹ : orderPerm).property
def asPerm {f : Pair} (hf : Valid f) : orderPerm := ⟨perm hf, hf.inc false⟩
def toUnit : orderPerm →* UnitIso where
  toFun p := descend (fromPerm_valid p)
  map_one' := by
    apply OrderIso.ext
    funext t
    obtain ⟨x, rfl⟩ := project_onto t
    rw [descend_project]
    rfl
  map_mul' p q := by
    apply OrderIso.ext
    funext t
    obtain ⟨x, rfl⟩ := project_onto t
    change descend (fromPerm_valid (p * q)) (project x) =
      descend (fromPerm_valid p) (descend (fromPerm_valid q) (project x))
    rw [descend_project, descend_project, descend_project]
    rfl
@[simp] theorem toUnit_project (p : orderPerm) (x : X) :
    toUnit p (project x) = project (p.val x) :=
  descend_project (fromPerm_valid p) x
theorem toUnit_preserves (p : orderPerm) : Keeps (toUnit p) :=
  descend_preserves (fromPerm_valid p)
theorem toUnit_injective : Function.Injective toUnit := by
  intro p q h
  have e := descend_injective (fromPerm_valid p) (fromPerm_valid q) h
  apply Subtype.ext
  apply Equiv.ext
  intro x
  exact congrFun (congrFun e false) x
@[simp] theorem toUnit_asPerm {f : Pair} (hf : Valid f) : toUnit (asPerm hf) = descend hf := by
  apply OrderIso.ext
  funext t
  obtain ⟨x, rfl⟩ := project_onto t
  rw [toUnit_project, descend_project]
  rfl
def dyadicUnit : Subgroup UnitIso where
  carrier := {e | Keeps e}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := by
    intro p q hp hq t
    exact (hp (q t)).trans (hq t)
  inv_mem' := fun hp => Keeps.symm hp
def splitEquiv : orderPerm ≃* dyadicUnit where
  toFun p := ⟨toUnit p, toUnit_preserves p⟩
  invFun e := asPerm (lift_valid (show Keeps e.val from e.property))
  left_inv p := by
    apply toUnit_injective
    exact (toUnit_asPerm _).trans (descend_lift _)
  right_inv e := by
    apply Subtype.ext
    exact (toUnit_asPerm _).trans (descend_lift _)
  map_mul' p q := Subtype.ext (map_mul toUnit p q)
def extended (e : UnitIso) (x : ℝ) : ℝ :=
  if hx : x ∈ unitInterval then (e ⟨x, hx⟩ : ℝ) else x
theorem extended_in (e : UnitIso) (t : unitInterval) : extended e t = e t :=
  dif_pos t.property
theorem extended_out (e : UnitIso) {x : ℝ} (hx : x ∉ unitInterval) : extended e x = x :=
  dif_neg hx
theorem extended_inverse (e : UnitIso) (x : ℝ) : extended e.symm (extended e x) = x := by
  by_cases hx : x ∈ unitInterval
  · have h (t : unitInterval) : extended e.symm (extended e t) = (t : ℝ) := by
      rw [extended_in, extended_in, e.symm_apply_apply]
    exact h ⟨x, hx⟩
  · rw [extended_out e hx, extended_out _ hx]
theorem extended_mono (e : UnitIso) : Monotone (extended e) := by
  intro x y hxy
  by_cases hx : x ∈ unitInterval
  · have ex : extended e x = (e ⟨x, hx⟩ : ℝ) := extended_in e ⟨x, hx⟩
    rw [ex]
    by_cases hy : y ∈ unitInterval
    · have ey : extended e y = (e ⟨y, hy⟩ : ℝ) := extended_in e ⟨y, hy⟩
      rw [ey]
      exact e.monotone (show (⟨x, hx⟩ : unitInterval) ≤ ⟨y, hy⟩ from hxy)
    · rw [extended_out e hy]
      have h : 1 < y := lt_of_not_ge (fun h => hy ⟨hx.1.trans hxy, h⟩)
      exact (e ⟨x, hx⟩).property.2.trans h.le
  · rw [extended_out e hx]
    by_cases hy : y ∈ unitInterval
    · have ey : extended e y = (e ⟨y, hy⟩ : ℝ) := extended_in e ⟨y, hy⟩
      rw [ey]
      have h : x < 0 := lt_of_not_ge (fun h => hx ⟨h, hxy.trans hy.2⟩)
      exact h.le.trans (e ⟨y, hy⟩).property.1
    · rwa [extended_out e hy]
def extend (e : UnitIso) : Line where
  toFun := extended e
  invFun := extended e.symm
  left_inv := extended_inverse e
  right_inv := extended_inverse e.symm
  map_rel_iff' := by
    intro x y
    change extended e x ≤ extended e y ↔ x ≤ y
    refine ⟨fun h => ?_, fun h => extended_mono e h⟩
    have he := extended_mono e.symm h
    rwa [extended_inverse, extended_inverse] at he
theorem extend_in (e : UnitIso) (t : unitInterval) : extend e t = (e t : ℝ) := extended_in e t
theorem extend_out (e : UnitIso) {x : ℝ} (hx : x ∉ unitInterval) : extend e x = x :=
  extended_out e hx
def unitAction : UnitIso →* Line where
  toFun := extend
  map_one' := by
    apply OrderIso.ext
    funext x
    by_cases hx : x ∈ unitInterval
    · exact extend_in 1 ⟨x, hx⟩
    · exact extend_out 1 hx
  map_mul' e f := by
    apply OrderIso.ext
    funext x
    change extend (e * f) x = extend e (extend f x)
    by_cases hx : x ∈ unitInterval
    · have h (t : unitInterval) : extend (e * f) t = extend e (extend f t) := by
        rw [extend_in, extend_in, extend_in]
        rfl
      exact h ⟨x, hx⟩
    · rw [extend_out _ hx, extend_out f hx, extend_out _ hx]
theorem unitAction_injective : Function.Injective unitAction := by
  intro e f h
  apply OrderIso.ext
  funext t
  apply Subtype.ext
  have eq : extend e t = extend f t := congrArg (fun g : Line => g t) h
  rwa [extend_in, extend_in] at eq
theorem unitAction_preserves {e : UnitIso} (he : Keeps e) (x : ℝ) :
    unitAction e x ∈ dyad ↔ x ∈ dyad := by
  change extend e x ∈ dyad ↔ x ∈ dyad
  by_cases hx : x ∈ unitInterval
  · have h (t : unitInterval) : extend e t ∈ dyad ↔ (t : ℝ) ∈ dyad := by
      rw [extend_in]
      exact he t
    exact h ⟨x, hx⟩
  · rw [extend_out _ hx]
def toLine : orderPerm →* Line := unitAction.comp toUnit
theorem toLine_injective : Function.Injective toLine :=
  unitAction_injective.comp toUnit_injective
theorem toLine_preserves (p : orderPerm) (x : ℝ) : toLine p x ∈ dyad ↔ x ∈ dyad :=
  unitAction_preserves (toUnit_preserves p) x
theorem toLine_value (p : orderPerm) (x : X) :
    toLine p (value x) = value (p.val x) := by
  change extend (toUnit p) (project x) = _
  rw [extend_in, toUnit_project]
  rfl
theorem toLine_out (p : orderPerm) {x : ℝ} (hx : x ∉ unitInterval) : toLine p x = x :=
  extend_out _ hx
def onChart (j : Line) : orderPerm →* Line := (MulAut.conj j).toMonoidHom.comp toLine
theorem onChart_apply (j : Line) (p : orderPerm) (x : ℝ) :
    onChart j p x = j (toLine p (j.symm x)) := rfl
theorem onChart_value (j : Line) (p : orderPerm) (x : X) :
    onChart j p (j (value x)) = j (value (p.val x)) := by
  rw [onChart_apply, j.symm_apply_apply, toLine_value]
theorem onChart_injective (j : Line) : Function.Injective (onChart j) :=
  (MulAut.conj j).injective.comp toLine_injective
theorem onChart_preserves {j : Line} (hj : ∀ y, j y ∈ dyad ↔ y ∈ dyad)
    (p : orderPerm) (x : ℝ) : onChart j p x ∈ dyad ↔ x ∈ dyad := by
  rw [onChart_apply, hj, toLine_preserves, ← hj (j.symm x), j.apply_symm_apply]
theorem onChart_out (j : Line) (p : orderPerm) {x : ℝ} (h : x ∉ Set.Icc (j 0) (j 1)) :
    onChart j p x = x := by
  have hx : j.symm x ∉ unitInterval := by
    intro e
    apply h
    have h₁ := j.monotone e.1
    have h₂ := j.monotone e.2
    rw [j.apply_symm_apply] at h₁ h₂
    exact ⟨h₁, h₂⟩
  rw [onChart_apply, toLine_out _ hx, j.apply_symm_apply]
theorem onChart_lo (j : Line) (p : orderPerm) : onChart j p (j 0) = j 0 := by
  have he : p.val low = low := low_fixed (fromPerm_valid p) false
  simpa only [he, value_low] using onChart_value j p low
theorem onChart_hi (j : Line) (p : orderPerm) : onChart j p (j 1) = j 1 := by
  have he : p.val high = high := high_fixed (fromPerm_valid p) false
  simpa only [he, value_high] using onChart_value j p high
theorem chart_action {a b : ℝ} (ha : a ∈ dyad) (hb : b ∈ dyad) (hab : a < b) :
    ∃ (j : Line) (ρ : orderPerm →* Line), TwoPieces j ∧ j 0 = a ∧ j 1 = b ∧
      Function.Injective ρ ∧ (∀ p x, ρ p (j (value x)) = j (value (p.val x))) ∧
      (∀ p x, ρ p x ∈ dyad ↔ x ∈ dyad) ∧ (∀ p x, x ∉ Set.Ioo a b → ρ p x = x) := by
  obtain ⟨j, hj, hl, hr⟩ := interpolate dyad.zero_mem dyad.one_mem ha hb zero_lt_one hab
  refine ⟨j, onChart j, hj, hl, hr, onChart_injective j, onChart_value j,
    onChart_preserves hj.preserves, ?_⟩
  intro p x hx
  subst a b
  by_cases he : x ∈ Set.Icc (j 0) (j 1)
  · rcases he.1.eq_or_lt with e | e
    · rw [← e, onChart_lo]
    rcases he.2.eq_or_lt with h | h
    · rw [h, onChart_hi]
    · exact (hx ⟨e, h⟩).elim
  · exact onChart_out _ _ he
def mirror (x : X) : X := fun i => !(x i)
@[simp] theorem mirror_mirror (x : X) : mirror (mirror x) = x := by
  funext i
  exact Bool.not_not _
theorem mirror_put (u : Word) (x : X) :
    mirror (put u x) = put (u.map Bool.not) (mirror x) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.map_cons, put, put, ← ih]
    funext i
    cases i <;> rfl
theorem mirror_earlier {x y : X} (h : Earlier x y) : Earlier (mirror y) (mirror x) := by
  obtain ⟨i, hi, hx, hy⟩ := h
  exact ⟨i, fun j hj => congrArg Bool.not (hi j hj).symm,
    congrArg Bool.not hy, congrArg Bool.not hx⟩
theorem value_mirror (x : X) : value (mirror x) = 1 - value x := by
  apply eq_sub_of_add_eq
  rw [← value_high]
  let d (z : X) := fun n => finTwoEquiv.symm (z n)
  change Real.ofDigits (d (mirror x)) + Real.ofDigits (d x) = Real.ofDigits (d high)
  unfold Real.ofDigits
  rw [← Summable.tsum_add Real.summable_ofDigitsTerm Real.summable_ofDigitsTerm]
  apply tsum_congr
  intro i
  simp only [Real.ofDigitsTerm, d, mirror, high]
  cases hx : x i <;> norm_num [finTwoEquiv]
theorem project_mirror (x : X) : project (mirror x) = unitInterval.symm (project x) :=
  Subtype.ext (value_mirror x)
def reversePair (f : Pair) : Pair := fun b x => mirror (f b (mirror x))
theorem reversePair_valid {f : Pair} (hf : Valid f) : Valid (reversePair f) := by
  apply valid_of_order
  · intro b x
    simp only [reversePair, mirror_mirror, hf.undo]
  · intro b x y h
    exact mirror_earlier (hf.inc b _ _ (mirror_earlier h))
theorem descend_reverse {f : Pair} (hf : Valid f) (t : unitInterval) :
    descend (reversePair_valid hf) t =
      unitInterval.symm (descend hf (unitInterval.symm t)) := by
  obtain ⟨x, rfl⟩ := project_onto t
  rw [descend_project, ← project_mirror, descend_project, ← project_mirror]
  rfl
end
end K2179.Split
end

-- K2179.Localized
section
namespace K2179.Localized
open Set
open scoped commutatorElement
noncomputable section
abbrev Line := ℝ ≃o ℝ
abbrev Site := ℤ × Bool
def chart (p : Site) (t : ℝ) : ℝ :=
  (p.1 : ℝ) + if p.2 then t else -t
def shift (k : ℤ) (p : Site) : Site :=
  (p.1 + if p.2 then k else -k, p.2)
def J : Set ℝ := Ioo (1 / 4) (3 / 8)
def I₀ : Set ℝ := Ioo (-2) 2
def translate (k : ℤ) (g : Line) : Line where
  toFun t := g (t + k) - k
  invFun t := g.symm (t + k) - k
  left_inv t := by simp
  right_inv t := by simp
  map_rel_iff' := by
    intro a b
    change g (a + k) - k ≤ g (b + k) - k ↔ a ≤ b
    simp
theorem chart_shift (p : Site) (k : ℤ) (t : ℝ) :
    chart (shift k p) (t - k) = chart p t := by
  rcases p with ⟨n, b⟩
  cases b <;> simp [chart, shift]
  ring
theorem shift_cancel (p : Site) (k : ℤ) : shift k (shift (-k) p) = p := by
  rcases p with ⟨n, b⟩
  cases b <;> simp [shift]
theorem J_sub (k : ℤ) (h₁ : -1 ≤ k) (h₂ : k ≤ 1) {t : ℝ} (ht : t ∈ J) :
    t - (k : ℝ) ∈ I₀ := by
  have hl : (-1 : ℝ) ≤ k := by exact_mod_cast h₁
  have hu : (k : ℝ) ≤ 1 := by exact_mod_cast h₂
  change 1 / 4 < t ∧ t < 3 / 8 at ht
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
theorem J_subset : J ⊆ I₀ := by
  intro t ht
  simpa using J_sub 0 (by decide) (by decide) ht
theorem chart_unique {p q : Site} {t u : ℝ} (ht : t ∈ J) (hu : u ∈ J)
    (e : chart p t = chart q u) : p = q := by
  rcases p with ⟨n, b⟩
  rcases q with ⟨m, c⟩
  change 1 / 4 < t ∧ t < 3 / 8 at ht
  change 1 / 4 < u ∧ u < 3 / 8 at hu
  have hnm : n = m := by
    rcases lt_trichotomy n m with h | h | h
    · have h' : (n : ℝ) + 1 ≤ m := by exact_mod_cast (show n + 1 ≤ m by omega)
      cases b <;> cases c <;> simp only [chart, Bool.false_eq_true, ite_false, ite_true] at e <;>
        linarith [ht.1, ht.2, hu.1, hu.2]
    · exact h
    · have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
      cases b <;> cases c <;> simp only [chart, Bool.false_eq_true, ite_false, ite_true] at e <;>
        linarith [ht.1, ht.2, hu.1, hu.2]
  subst m
  cases b <;> cases c <;> first | rfl | (simp [chart] at e; linarith [ht.1, hu.1])
def region (C : Set Site) (I : Set ℝ) : Set ℝ :=
  {x | ∃ p ∈ C, ∃ t ∈ I, chart p t = x}
def Supported (I : Set ℝ) (f : Line) : Prop :=
  ∀ x ∉ I, f x = x
def Induces (I : Set ℝ) (p : Site) (f F : Line) : Prop :=
  ∀ t ∈ I, F (chart p t) = chart p (f t)
structure Placed (C : Set Site) (I : Set ℝ) (f F : Line) : Prop where
  supp : Supported I f
  inside : ∀ p ∈ C, Induces I p f F
  outside : Supported (region C I) F
variable {I K : Set ℝ} {C D : Set Site} {p : Site} {f g F G : Line} {k : ℤ}
theorem Supported.one (I : Set ℝ) : Supported I 1 := fun _ _ => rfl
theorem Supported.maps (h : Supported I f) {t : ℝ} (ht : t ∈ I) : f t ∈ I := by
  by_contra hn
  exact hn ((f.injective (h (f t) hn)).symm ▸ ht)
theorem Supported.mul (h : Supported I f) (k : Supported I g) : Supported I (f * g) := by
  intro t ht
  change f (g t) = t
  rw [k t ht, h t ht]
theorem Supported.inv (h : Supported I f) : Supported I f⁻¹ := by
  intro t ht
  apply f.injective
  exact (f.apply_symm_apply t).trans (h t ht).symm
theorem Supported.comm (h : Supported I f) (k : Supported I g) : Supported I ⁅f, g⁆ := by
  rw [commutatorElement_def]
  exact ((h.mul k).mul h.inv).mul k.inv
theorem Induces.mul (hf : Induces I p f F) (hg : Induces I p g G) (sg : Supported I g) :
    Induces I p (f * g) (F * G) := by
  intro t ht
  change F (G (chart p t)) = chart p (f (g t))
  rw [hg _ ht, hf _ (sg.maps ht)]
theorem Induces.inv (hf : Induces I p f F) (sf : Supported I f) :
    Induces I p f⁻¹ F⁻¹ := by
  intro t ht
  apply F.injective
  rw [hf _ (sf.inv.maps ht)]
  change F (F.symm (chart p t)) = chart p (f (f.symm t))
  rw [F.apply_symm_apply, f.apply_symm_apply]
theorem Induces.comm (hf : Induces I p f F) (hg : Induces I p g G)
    (sf : Supported I f) (sg : Supported I g) : Induces I p ⁅f, g⁆ ⁅F, G⁆ := by
  rw [commutatorElement_def, commutatorElement_def]
  exact ((hf.mul hg sg).mul (hf.inv sf) sf.inv).mul (hg.inv sg) sg.inv
theorem Placed.one (C : Set Site) (I : Set ℝ) : Placed C I 1 1 :=
  ⟨Supported.one _, fun _ _ _ _ => rfl, Supported.one _⟩
theorem Placed.mul (h : Placed C I f F) (l : Placed C I g G) : Placed C I (f*g) (F*G) :=
  ⟨h.supp.mul l.supp, fun p hp => (h.inside p hp).mul (l.inside p hp) l.supp,
    h.outside.mul l.outside⟩
theorem Placed.inv (h : Placed C I f F) : Placed C I f⁻¹ F⁻¹ :=
  ⟨h.supp.inv, fun p hp => (h.inside p hp).inv h.supp, h.outside.inv⟩
theorem Placed.shrink (h : Placed C I f F) (sub : K ⊆ I) (sf : Supported K f) :
    Placed C K f F := by
  refine ⟨sf, fun p hp t ht => h.inside p hp t (sub ht), ?_⟩
  intro x hx
  by_cases hi : x ∈ region C I
  · obtain ⟨p, hp, t, ht, rfl⟩ := hi
    rw [h.inside p hp t ht, sf t (fun h' => hx ⟨p, hp, t, h', rfl⟩)]
  · exact h.outside x hi
theorem Placed.shifted (h : Placed D I (translate k g) G)
    (sub : ∀ t ∈ K, t - (k : ℝ) ∈ I) (sg : Supported K g) :
    Placed (shift k ⁻¹' D) K g G := by
  refine ⟨sg, ?_, ?_⟩
  · intro p hp t ht
    calc
      G (chart p t) = G (chart (shift k p) (t - k)) := by rw [chart_shift]
      _ = chart (shift k p) (translate k g (t - k)) :=
        h.inside _ hp _ (sub _ ht)
      _ = chart p (g t) := by
        change chart (shift k p) (g (t - k + k) - k) = _
        rw [sub_add_cancel, chart_shift]
  · intro x hx
    by_cases hi : x ∈ region D I
    · obtain ⟨p, hp, t, ht, rfl⟩ := hi
      have hu : t + k ∉ K := by
        intro hu
        apply hx
        exact ⟨shift (-k) p, show shift k (shift (-k) p) ∈ D by rwa [shift_cancel],
          t + k, hu, by simpa using chart_shift p (-k) t⟩
      rw [h.inside p hp _ ht]
      change chart p (g (t + k) - k) = chart p t
      rw [sg _ hu, add_sub_cancel_right]
    · exact h.outside _ hi
theorem Placed.missing (h : Placed C J f F) (hp : p ∉ C) : Induces J p 1 F := by
  intro t ht
  apply h.outside
  rintro ⟨q, hq, u, hu, e⟩
  exact hp (chart_unique hu ht e ▸ hq)
theorem Placed.inter (h : Placed C J f F) (l : Placed D J g G) :
    Placed (C ∩ D) J ⁅f, g⁆ ⁅F, G⁆ := by
  refine ⟨h.supp.comm l.supp, fun p hp =>
    (h.inside p hp.1).comm (l.inside p hp.2) h.supp l.supp, ?_⟩
  intro x hx
  by_cases hc : x ∈ region C J
  · obtain ⟨p, hp, t, ht, rfl⟩ := hc
    have hn : p ∉ D := fun hd => hx ⟨p, ⟨hp, hd⟩, t, ht, rfl⟩
    have he := (h.inside p hp).comm (l.missing hn) h.supp (Supported.one J)
    rw [commutatorElement_one_right] at he
    exact he t ht
  by_cases hd : x ∈ region D J
  · obtain ⟨p, hp, t, ht, rfl⟩ := hd
    have hn : p ∉ C := fun hc => hx ⟨p, ⟨hc, hp⟩, t, ht, rfl⟩
    have he := (h.missing hn).comm (l.inside p hp) (Supported.one J) l.supp
    rw [commutatorElement_one_left] at he
    exact he t ht
  rw [commutatorElement_def]
  change F (G (F⁻¹ (G⁻¹ x))) = x
  rw [l.outside.inv x hd, h.outside.inv x hc, l.outside x hd, h.outside x hc]
def realized (Γ : Subgroup Line) (C : Set Site) (I : Set ℝ) : Subgroup Line where
  carrier := {f | ∃ F ∈ Γ, Placed C I f F}
  one_mem' := ⟨1, Γ.one_mem, Placed.one _ _⟩
  mul_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨F*G, Γ.mul_mem hF hG, hf.mul hg⟩
  inv_mem' := by
    rintro f ⟨F, hF, hf⟩
    exact ⟨F⁻¹, Γ.inv_mem hF, hf.inv⟩
variable {Γ : Subgroup Line}
theorem mem_realized : f ∈ realized Γ C I ↔ ∃ F ∈ Γ, Placed C I f F := Iff.rfl
theorem localize (h₁ : -1 ≤ k) (h₂ : k ≤ 1)
    (sf : Supported J f) (sg : Supported J g)
    (hf : f ∈ realized Γ C I₀) (hg : translate k g ∈ realized Γ D I₀) :
    ⁅f, g⁆ ∈ realized Γ (C ∩ shift k ⁻¹' D) J := by
  obtain ⟨F, hF, h⟩ := mem_realized.mp hf
  obtain ⟨G, hG, l⟩ := mem_realized.mp hg
  have hFG : ⁅F, G⁆ ∈ Γ := by
    rw [commutatorElement_def]
    exact Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hF hG) (Γ.inv_mem hF)) (Γ.inv_mem hG)
  exact ⟨⁅F,G⁆, hFG, (h.shrink J_subset sf).inter
    (l.shifted (fun _ ht => J_sub k h₁ h₂ ht) sg)⟩
theorem perfect_inter {H : Subgroup Line} [Group.IsPerfect H]
    (h₁ : -1 ≤ k) (h₂ : k ≤ 1) (hs : ∀ f ∈ H, Supported J f)
    (hc : H ≤ realized Γ C I₀) (hd : ∀ g ∈ H, translate k g ∈ realized Γ D I₀) :
    H ≤ realized Γ (C ∩ shift k ⁻¹' D) J := by
  have sub : ⁅H, H⁆ ≤ realized Γ (C ∩ shift k ⁻¹' D) J :=
    Subgroup.commutator_le.mpr fun f hf g hg =>
      localize h₁ h₂ (hs f hf) (hs g hg) (hc hf) (hd g hg)
  rwa [Subgroup.commutator_eq_self] at sub
def Separated (C : Set Site) (I : Set ℝ) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, ∀ t ∈ I, ∀ u ∈ I, chart p t = chart q u → p = q
theorem Separated.mono (h : Separated C I) (sub : D ⊆ C) : Separated D I :=
  fun p hp q hq => h p (sub hp) q (sub hq)
theorem separated_I₀ (dist : ∀ p ∈ C, ∀ q ∈ C, p ≠ q →
    p.1 + 4 ≤ q.1 ∨ q.1 + 4 ≤ p.1) : Separated C I₀ := by
  have bounds (p : Site) (t : ℝ) (ht : t ∈ I₀) :
      (p.1 : ℝ) - 2 < chart p t ∧ chart p t < (p.1 : ℝ) + 2 := by
    change -2 < t ∧ t < 2 at ht
    unfold chart
    split <;> constructor <;> linarith [ht.1, ht.2]
  intro p hp q hq t ht u hu e
  by_contra hne
  obtain ⟨pt, tp⟩ := bounds p t ht
  obtain ⟨qu, uq⟩ := bounds q u hu
  rcases dist p hp q hq hne with h | h
  · have : (p.1 : ℝ) + 4 ≤ q.1 := by exact_mod_cast h
    linarith
  · have : (q.1 : ℝ) + 4 ≤ p.1 := by exact_mod_cast h
    linarith
theorem chart_injective (p : Site) : Function.Injective (chart p) := by
  intro x y e
  rcases p with ⟨n, b⟩
  cases b <;> simpa [chart] using e
theorem Placed.enlarge (h : Placed C K f F) (sub : K ⊆ I) (sep : Separated C I) :
    Placed C I f F := by
  refine ⟨fun x hx => h.supp x (fun h' => hx (sub h')), ?_, ?_⟩
  · intro p hp t ht
    by_cases hk : t ∈ K
    · exact h.inside p hp t hk
    rw [h.supp _ hk]
    apply h.outside
    rintro ⟨q, hq, u, hu, e⟩
    obtain rfl := sep q hq p hp u (sub hu) t ht e
    exact hk (chart_injective _ e ▸ hu)
  · intro x hx
    apply h.outside
    rintro ⟨p, hp, t, ht, rfl⟩
    exact hx ⟨p, hp, t, sub ht, rfl⟩
theorem Placed.conj_sub (h : Placed C I f F) (l : Placed D I g G) (sub : D ⊆ C) :
    Placed D I (f⁻¹ * g * f) (F⁻¹ * G * F) := by
  refine ⟨(h.supp.inv.mul l.supp).mul h.supp, ?_, ?_⟩
  · intro p hp
    exact ((h.inv.inside p (sub hp)).mul (l.inside p hp) l.supp).mul
      (h.inside p (sub hp)) h.supp
  · intro x hx
    have hn : F x ∉ region D I := by
      rintro ⟨p, hp, t, ht, e⟩
      apply hx
      refine ⟨p, hp, f⁻¹ t, h.supp.inv.maps ht, ?_⟩
      rw [← h.inv.inside p (sub hp) t ht, e]
      exact F.symm_apply_apply x
    change F.symm (G (F x)) = x
    rw [l.outside _ hn, F.symm_apply_apply]
theorem selector_inter {H K : Subgroup Line} [Group.IsPerfect K]
    (h₁ : -1 ≤ k) (h₂ : k ≤ 1) (sep : Separated C I₀)
    (small : K ≤ H) (supp : ∀ f ∈ K, Supported J f)
    (moves : ∀ g ∈ K, translate k g ∈ H)
    (compress : ∀ f ∈ H, ∃ a ∈ H, a * f * a⁻¹ ∈ K)
    (hc : H ≤ realized Γ C I₀) (hd : H ≤ realized Γ D I₀) :
    H ≤ realized Γ (C ∩ shift k ⁻¹' D) I₀ := by
  have sub : C ∩ shift k ⁻¹' D ⊆ C := inter_subset_left
  have localK : K ≤ realized Γ (C ∩ shift k ⁻¹' D) J :=
    perfect_inter h₁ h₂ supp (small.trans hc) (fun g hg => hd (moves g hg))
  intro f hf
  obtain ⟨a, ha, hmem⟩ := compress f hf
  obtain ⟨A, hA, pa⟩ := mem_realized.mp (hc ha)
  obtain ⟨F, hF, pf⟩ := mem_realized.mp (localK hmem)
  have pulled := pa.conj_sub (pf.enlarge J_subset (sep.mono sub)) sub
  have ea : a⁻¹ * (a * f * a⁻¹) * a = f := by group
  rw [ea] at pulled
  exact ⟨A⁻¹ * F * A, Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hA) hF) hA, pulled⟩
end
end K2179.Localized
end

-- K2179.Recurrence
section
namespace K2179.Recurrence
abbrev Labels := ℤ → Bool
def Syndetic (P : ℤ → Prop) : Prop :=
  ∃ B : ℤ, 0 < B ∧ ∀ a : ℤ, ∃ b : ℤ, a ≤ b ∧ b < a + B ∧ P b
def Straight (ρ : Labels) (r : ℕ) (x y : ℤ) : Prop :=
  x % 2 = y % 2 ∧ ∀ i : ℤ, i.natAbs ≤ r → ρ (x + i) = ρ (y + i)
def Reversed (ρ : Labels) (r : ℕ) (x y : ℤ) : Prop :=
  x % 2 = y % 2 ∧ ∀ i : ℤ, i.natAbs ≤ r → ρ (x + i) = !(ρ (y - i))
def Same (ρ : Labels) (r : ℕ) (x y : ℤ) : Prop :=
  Straight ρ r x y ∨ Reversed ρ r x y
structure QuasiPeriodic (ρ : Labels) : Prop where
  copies : ∀ (r : ℕ) (x : ℤ), Syndetic (Straight ρ r x)
  mirrors : ∀ (r : ℕ) (x : ℤ), Syndetic (Reversed ρ r x)
def Recognizes (ρ : Labels) (r : ℕ) (P : ℤ → Prop) : Prop :=
  ∀ x y : ℤ, Same ρ r x y → (P x ↔ P y)
variable {ρ : Labels} {r s : ℕ} {x y z : ℤ} {P Q : ℤ → Prop}
theorem Syndetic.mono (h : Syndetic P) (hp : ∀ t, P t → Q t) : Syndetic Q := by
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun a => ?_⟩
  obtain ⟨b, ha, hb, hpb⟩ := h a
  exact ⟨b, ha, hb, hp b hpb⟩
theorem Syndetic.exists_site (h : Syndetic P) : ∃ t, P t := by
  obtain ⟨_, _, hs⟩ := h
  obtain ⟨t, _, _, ht⟩ := hs 0
  exact ⟨t, ht⟩
theorem syndetic_of_progression (a d : ℤ) (hd : 0 < d)
    (h : ∀ k : ℤ, P (a + d * k)) : Syndetic P := by
  refine ⟨d, hd, fun t => ?_⟩
  have hn := Int.emod_nonneg (a - t) (ne_of_gt hd)
  have hl := Int.emod_lt_of_pos (a - t) hd
  refine ⟨t + (a - t) % d, by omega, by omega, ?_⟩
  have he : t + (a - t) % d = a + d * (-((a - t) / d)) := by
    rw [mul_neg]
    have := Int.emod_add_mul_ediv (a - t) d
    omega
  rw [he]
  exact h _
section Example
def digit (t : ℤ) : Bool :=
  if _h : t = 0 then false
  else if _k : t % 3 = 0 then digit (t / 3)
  else decide (t % 3 = 1)
termination_by t.natAbs
decreasing_by omega
private theorem digit_three (t : ℤ) : digit (3 * t) = digit t := by
  by_cases ht : t = 0
  · rw [ht, mul_zero]
  have hne : 3 * t ≠ 0 := by omega
  have hm : (3 * t) % 3 = 0 := by omega
  have hd : (3 * t) / 3 = t := by omega
  conv_lhs => rw [digit]
  simp [hne, hm, hd]
private theorem digit_one {t : ℤ} (ht : t % 3 = 1) : digit t = true := by
  have hne : t ≠ 0 := by omega
  rw [digit]
  simp [hne, ht]
private theorem digit_two {t : ℤ} (ht : t % 3 = 2) : digit t = false := by
  have hne : t ≠ 0 := by omega
  rw [digit]
  simp [hne, ht]
theorem digit_period (n : ℕ) :
    ∃ p : ℤ, 0 < p ∧ p % 2 = 1 ∧
      ∀ t : ℤ, t ≠ 0 → t.natAbs ≤ n → ∀ k : ℤ,
        digit (t + p * k) = digit t ∧ digit (-t + p * k) = !(digit t) := by
  induction n with
  | zero =>
    refine ⟨1, by omega, by omega, ?_⟩
    intro t ht hn
    omega
  | succ n ih =>
    obtain ⟨p, hp, hpodd, hs⟩ := ih
    refine ⟨3 * p, by omega, by omega, ?_⟩
    intro t ht hn k
    rw [mul_assoc (3 : ℤ) p k]
    have hc : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hc with h | h | h
    · have he : t = 3 * (t / 3) := by omega
      have ha : t + 3 * (p * k) = 3 * (t / 3 + p * k) := by omega
      have hb : -t + 3 * (p * k) = 3 * (-(t / 3) + p * k) := by omega
      have ht' : digit t = digit (t / 3) :=
        (congrArg digit he).trans (digit_three _)
      rw [ha, hb, digit_three, digit_three, ht']
      exact hs (t / 3) (by omega) (by omega) k
    · have ha : (t + 3 * (p * k)) % 3 = 1 := by omega
      have hb : (-t + 3 * (p * k)) % 3 = 2 := by omega
      rw [digit_one ha, digit_two hb, digit_one h]
      exact ⟨rfl, rfl⟩
    · have ha : (t + 3 * (p * k)) % 3 = 2 := by omega
      have hb : (-t + 3 * (p * k)) % 3 = 1 := by omega
      rw [digit_two ha, digit_one hb, digit_two h]
      exact ⟨rfl, rfl⟩
def ternary : Labels := fun x => digit (2 * x + 1)
theorem ternary_quasiPeriodic : QuasiPeriodic ternary := by
  constructor
  · intro r x
    obtain ⟨p, hp, _, hs⟩ := digit_period (2 * x.natAbs + 2 * r + 1)
    apply syndetic_of_progression x (2 * p) (by omega)
    intro k
    refine ⟨?_, ?_⟩
    · rw [mul_assoc (2 : ℤ) p k]
      omega
    intro i hi
    change digit (2 * (x + i) + 1) = digit (2 * (x + 2 * p * k + i) + 1)
    rw [show 2 * (x + 2 * p * k + i) + 1 =
        2 * (x + i) + 1 + p * (4 * k) by ring]
    exact (hs (2 * (x + i) + 1) (by omega) (by omega) (4 * k)).1.symm
  · intro r x
    obtain ⟨p, hp, hodd, hs⟩ := digit_period (2 * x.natAbs + 2 * r + 1)
    apply syndetic_of_progression (-x - 1 + p) (2 * p) (by omega)
    intro k
    refine ⟨?_, ?_⟩
    · rw [mul_assoc (2 : ℤ) p k]
      omega
    intro i hi
    change digit (2 * (x + i) + 1) = !(digit (2 * (-x - 1 + p + 2 * p * k - i) + 1))
    rw [show 2 * (-x - 1 + p + 2 * p * k - i) + 1 =
        -(2 * (x + i) + 1) + p * (2 + 4 * k) by ring]
    rw [(hs (2 * (x + i) + 1) (by omega) (by omega) (2 + 4 * k)).2, Bool.not_not]
theorem exists_quasiPeriodic : ∃ ρ : Labels, QuasiPeriodic ρ :=
  ⟨ternary, ternary_quasiPeriodic⟩
end Example
section Comparisons
theorem Same.parity (h : Same ρ r x y) : x % 2 = y % 2 :=
  h.elim (fun he => he.1) (fun he => he.1)
theorem Same.refl (ρ : Labels) (r : ℕ) (x : ℤ) : Same ρ r x x :=
  Or.inl ⟨rfl, fun _ _ => rfl⟩
theorem Same.shrink (h : Same ρ r x y) (hs : s ≤ r) : Same ρ s x y := by
  rcases h with h | h
  · exact Or.inl ⟨h.1, fun i hi => h.2 i (hi.trans hs)⟩
  · exact Or.inr ⟨h.1, fun i hi => h.2 i (hi.trans hs)⟩
theorem Same.symm (h : Same ρ r x y) : Same ρ r y x := by
  rcases h with h | h
  · exact Or.inl ⟨h.1.symm, fun i hi => (h.2 i hi).symm⟩
  · refine Or.inr ⟨h.1.symm, ?_⟩
    intro i hi
    have he := h.2 (-i) (by omega)
    rw [show x + -i = x - i by omega, show y - -i = y + i by omega] at he
    rw [he, Bool.not_not]
theorem Same.trans (h : Same ρ r x y) (k : Same ρ r y z) : Same ρ r x z := by
  have hp := h.parity.trans k.parity
  rcases h with h | h <;> rcases k with k | k
  · exact Or.inl ⟨hp, fun i hi => (h.2 i hi).trans (k.2 i hi)⟩
  · exact Or.inr ⟨hp, fun i hi => (h.2 i hi).trans (k.2 i hi)⟩
  · refine Or.inr ⟨hp, ?_⟩
    intro i hi
    have he := k.2 (-i) (by omega)
    rw [show y + -i = y - i by omega, show z + -i = z - i by omega] at he
    rw [h.2 i hi, he]
  · refine Or.inl ⟨hp, ?_⟩
    intro i hi
    have he := k.2 (-i) (by omega)
    rw [show y + -i = y - i by omega, show z - -i = z + i by omega] at he
    rw [h.2 i hi, he, Bool.not_not]
theorem recognizes_window (ρ : Labels) (r : ℕ) (x : ℤ) :
    Recognizes ρ r (Same ρ r x) :=
  fun _ _ h => ⟨fun hx => hx.trans h, fun hy => hy.trans h.symm⟩
private theorem sign_ne_complement (b : Bool) : b ≠ !b := by
  cases b <;> simp
theorem no_near_reversal (hd : (y - x).natAbs ≤ r) : ¬ Reversed ρ r x y := by
  rintro ⟨hp, hw⟩
  let i : ℤ := (y - x) / 2
  have hi : i.natAbs ≤ r := by dsimp [i]; omega
  have he : x + i = y - i := by dsimp [i]; omega
  have h := hw i hi
  rw [he] at h
  exact sign_ne_complement _ h
theorem Reversed.center (h : Reversed ρ r x y) : ρ x = !(ρ y) := by
  simpa using h.2 0 (by simp)
theorem Straight.center (h : Straight ρ r x y) : ρ x = ρ y := by
  simpa using h.2 0 (by simp)
end Comparisons
section UniformSeparation
theorem QuasiPeriodic.no_period (hρ : QuasiPeriodic ρ) {d : ℤ} (hd : d ≠ 0) :
    ¬ Function.Periodic ρ d := by
  intro hp
  obtain ⟨c, hc⟩ := (hρ.mirrors d.natAbs 0).exists_site
  let i := (c / 2) % d
  have hn : 0 ≤ i := Int.emod_nonneg _ hd
  have hl : i < (d.natAbs : ℤ) := by
    rw [← Int.abs_eq_natAbs]
    exact Int.emod_lt_abs _ hd
  have hm := hc.2 i (by omega)
  have hc2 : 0 % 2 = c % 2 := hc.1
  have he : i + d * (c / 2 / d) = c / 2 := Int.emod_add_mul_ediv _ _
  have hi : c - i = i + 2 * (c / 2 / d) * d := by
    calc
      c - i = 2 * (i + d * (c / 2 / d)) - i := by omega
      _ = i + 2 * (c / 2 / d) * d := by ring
  have hper : ρ (i + 2 * (c / 2 / d) * d) = ρ i := by
    simpa using hp.int_mul (2 * (c / 2 / d)) i
  rw [zero_add, hi, hper] at hm
  exact sign_ne_complement _ hm
theorem QuasiPeriodic.mismatches (hρ : QuasiPeriodic ρ) {d : ℤ} (hd : d ≠ 0) :
    Syndetic (fun t => ρ t ≠ ρ (t + d)) := by
  have hw : ∃ x : ℤ, ρ x ≠ ρ (x + d) := by
    by_contra! h
    exact hρ.no_period hd (fun t => (h t).symm)
  obtain ⟨t, ht⟩ := hw
  refine (hρ.copies d.natAbs t).mono ?_
  intro y hy
  have h0 := hy.center
  have h1 := hy.2 d le_rfl
  exact fun e => ht (h0.trans (e.trans h1.symm))
theorem QuasiPeriodic.uniform_separation (hρ : QuasiPeriodic ρ) (L : ℕ) :
    ∃ r : ℕ, L ≤ r ∧
      ∀ x y : ℤ, x < y → y ≤ x + L → ¬ Same ρ r x y := by
  induction L with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intro x y hxy hy
    omega
  | succ L ih =>
    obtain ⟨r, _, hr⟩ := ih
    obtain ⟨B, hB, hdiff⟩ :=
      hρ.mismatches (d := (L : ℤ) + 1) (by omega)
    let R := r + (L + 1) + B.toNat
    have hR : L + 1 ≤ R := by dsimp [R]; omega
    have hB' : B ≤ (R : ℤ) := by dsimp [R]; omega
    have hr' : r ≤ R := by dsimp [R]; omega
    refine ⟨R, hR, ?_⟩
    intro x y hxy hy he
    by_cases hsmall : y ≤ x + L
    · exact hr x y hxy hsmall (he.shrink hr')
    rcases he with he | he
    · obtain ⟨t, ht, ht', hne⟩ := hdiff x
      have hm := he.2 (t - x) (by omega)
      rw [show x + (t - x) = t by omega,
          show y + (t - x) = t + ((L : ℤ) + 1) by omega] at hm
      exact hne hm
    · exact no_near_reversal (by omega) he
theorem QuasiPeriodic.finite_separation (hρ : QuasiPeriodic ρ) (S : Finset ℤ) :
    ∃ r : ℕ, ∀ x ∈ S, ∀ y ∈ S, Same ρ r x y → x = y := by
  let K := S.sup Int.natAbs
  obtain ⟨r, _, hr⟩ := hρ.uniform_separation (K + K)
  refine ⟨r, ?_⟩
  intro x hx y hy he
  have hx' : x.natAbs ≤ K := Finset.le_sup (f := Int.natAbs) hx
  have hy' : y.natAbs ≤ K := Finset.le_sup (f := Int.natAbs) hy
  rcases lt_trichotomy x y with h | h | h
  · exact (hr x y h (by omega) he).elim
  · exact h
  · exact (hr y x h (by omega) he.symm).elim
end UniformSeparation
section Cuts
def Next (P : ℤ → Prop) (x y : ℤ) : Prop :=
  P x ∧ P y ∧ x < y ∧ ∀ t : ℤ, x < t → t < y → ¬ P t
theorem Syndetic.has_next (h : Syndetic P) (hx : P x) : ∃ y, Next P x y := by
  classical
  obtain ⟨_, _, hs⟩ := h
  obtain ⟨y, hy, _, hpy⟩ := hs (x + 1)
  let S := (Finset.Ioc x y).filter P
  have hS : S.Nonempty :=
    ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩, hpy⟩⟩
  have hm : S.min' hS ∈ Finset.Ioc x y ∧ P (S.min' hS) :=
    Finset.mem_filter.mp (S.min'_mem hS)
  have hi := Finset.mem_Ioc.mp hm.1
  refine ⟨S.min' hS, hx, hm.2, hi.1, ?_⟩
  intro t h1 h2 ht
  have ht' : t ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, h2.le.trans hi.2⟩, ht⟩
  exact (not_lt_of_ge (S.min'_le t ht')) h2
theorem Syndetic.has_prev (h : Syndetic P) (hx : P x) : ∃ y, Next P y x := by
  classical
  obtain ⟨B, _, hs⟩ := h
  obtain ⟨y, _, hy, hpy⟩ := hs (x - B)
  let S := (Finset.Ico y x).filter P
  have hS : S.Nonempty :=
    ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hpy⟩⟩
  have hm : S.max' hS ∈ Finset.Ico y x ∧ P (S.max' hS) :=
    Finset.mem_filter.mp (S.max'_mem hS)
  have hi := Finset.mem_Ico.mp hm.1
  refine ⟨S.max' hS, hm.2, hx, hi.2, ?_⟩
  intro t h1 h2 ht
  have ht' : t ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi.1.trans h1.le, h2⟩, ht⟩
  exact (not_lt_of_ge (S.le_max' t ht')) h1
theorem Syndetic.bounded_gaps (h : Syndetic P) :
    ∃ B : ℤ, 0 < B ∧ ∀ x y, Next P x y → y ≤ x + B := by
  obtain ⟨B, hB, hs⟩ := h
  refine ⟨B, hB, ?_⟩
  intro x y hn
  obtain ⟨t, ht, ht', hpt⟩ := hs (x + 1)
  by_contra! h
  exact hn.2.2.2 t (by omega) (by omega) hpt
structure Cuts (ρ : Labels) (P : ℤ → Prop) (r : ℕ) : Prop where
  even : ∀ x, P x → x % 2 = 0
  rule : Recognizes ρ r P
  frequent : Syndetic P
theorem initial_cuts (ρ : Labels) : Cuts ρ (fun t => t % 2 = 0) 0 := by
  refine ⟨fun _ h => h, ?_, ?_⟩
  · intro x y he
    exact ⟨fun hx => he.parity.symm.trans hx, fun hy => he.parity.trans hy⟩
  · apply syndetic_of_progression 0 2 (by omega)
    intro k
    omega
theorem Cuts.both_signs (h : Cuts ρ P r) (hρ : QuasiPeriodic ρ) (hx : P x) :
    Syndetic (fun y => P y ∧ ρ y = ρ x) ∧ Syndetic (fun y => P y ∧ ρ y = !(ρ x)) := by
  constructor
  · refine (hρ.copies r x).mono ?_
    intro y hy
    exact ⟨(h.rule x y (Or.inl hy)).mp hx, hy.center.symm⟩
  · refine (hρ.mirrors r x).mono ?_
    intro y hy
    exact ⟨(h.rule x y (Or.inr hy)).mp hx, by rw [hy.center, Bool.not_not]⟩
theorem Cuts.rare_marks (h : Cuts ρ P r) (hρ : QuasiPeriodic ρ) (hx : P x) (L : ℕ) :
    ∃ s : ℕ, r ≤ s ∧ Cuts ρ (Same ρ s x) s ∧
      Same ρ s x x ∧
      (∀ y, Same ρ s x y → P y) ∧
      (∀ y z, Same ρ s x y → Same ρ s x z → y < z → y + L < z) ∧
      ∃ B : ℤ, 0 < B ∧ ∀ y z, Next (Same ρ s x) y z → z ≤ y + B := by
  obtain ⟨u, _, hu⟩ := hρ.uniform_separation L
  let s := max r u
  have hr : r ≤ s := le_max_left _ _
  have hu' : u ≤ s := le_max_right _ _
  have inherits : ∀ y, Same ρ s x y → P y :=
    fun y he => (h.rule x y (he.shrink hr)).mp hx
  have hs : Syndetic (Same ρ s x) :=
    (hρ.copies s x).mono (fun _ he => Or.inl he)
  have hc : Cuts ρ (Same ρ s x) s :=
    ⟨fun y hy => h.even y (inherits y hy), recognizes_window ρ s x, hs⟩
  refine ⟨s, hr, hc, Same.refl ρ s x, inherits, ?_, hs.bounded_gaps⟩
  intro y z hy hz hyz
  by_contra! hle
  exact hu y z hyz hle ((hy.symm.trans hz).shrink hu')
theorem Cuts.coarsen (h : Cuts ρ P r) (hρ : QuasiPeriodic ρ) (L : ℕ) :
    ∃ Q : ℤ → Prop, ∃ s : ℕ, Cuts ρ Q s ∧ (∀ y, Q y → P y) ∧
      ∃ B : ℤ, 0 < B ∧ ∀ y z, Next Q y z → y + L < z ∧ z ≤ y + B := by
  obtain ⟨x, hx⟩ := h.frequent.exists_site
  obtain ⟨s, _, hc, _, sub, sep, B, hb, bound⟩ := h.rare_marks hρ hx L
  refine ⟨Same ρ s x, s, hc, sub, B, hb, ?_⟩
  intro y z hyz
  exact ⟨sep y z hyz.1 hyz.2.1 hyz.2.2.1, bound y z hyz⟩
end Cuts
section LocalTypes
abbrev Offset (r : ℕ) := ↥(Finset.Icc (-(r : ℤ)) (r : ℤ))
abbrev Window (r : ℕ) := Fin 2 × (Offset r → Bool)
def frontWord (ρ : Labels) (r : ℕ) (x : ℤ) : Window r :=
  (⟨(x % 2).toNat, by omega⟩, fun i => ρ (x + i.val))
def backWord (ρ : Labels) (r : ℕ) (x : ℤ) : Window r :=
  (⟨(x % 2).toNat, by omega⟩, fun i => !(ρ (x - i.val)))
def tag (ρ : Labels) (r : ℕ) (x : ℤ) : Set (Window r) :=
  {frontWord ρ r x, backWord ρ r x}
theorem finite_tags (r : ℕ) : Finite (Set (Window r)) := by
  classical
  infer_instance
private theorem offset_le (i : Offset r) : i.val.natAbs ≤ r := by
  have h := Finset.mem_Icc.mp i.property
  omega
theorem straight_iff_frontWord : Straight ρ r x y ↔ frontWord ρ r x = frontWord ρ r y := by
  constructor
  · intro h
    refine Prod.ext (Fin.ext (congrArg Int.toNat h.1)) ?_
    funext i
    exact h.2 i.val (offset_le i)
  · intro h
    have hp : (x % 2).toNat = (y % 2).toNat :=
      congrArg (fun w : Window r => w.1.val) h
    refine ⟨by omega, ?_⟩
    intro i hi
    let t : Offset r := ⟨i, Finset.mem_Icc.mpr (by omega)⟩
    exact congrArg (fun w : Window r => w.2 t) h
theorem reversed_iff_backWord : Reversed ρ r x y ↔ frontWord ρ r x = backWord ρ r y := by
  constructor
  · intro h
    refine Prod.ext (Fin.ext (congrArg Int.toNat h.1)) ?_
    funext i
    exact h.2 i.val (offset_le i)
  · intro h
    have hp : (x % 2).toNat = (y % 2).toNat :=
      congrArg (fun w : Window r => w.1.val) h
    refine ⟨by omega, ?_⟩
    intro i hi
    let t : Offset r := ⟨i, Finset.mem_Icc.mpr (by omega)⟩
    exact congrArg (fun w : Window r => w.2 t) h
theorem tag_eq_iff : tag ρ r x = tag ρ r y ↔ Same ρ r x y := by
  constructor
  · intro h
    have hx : frontWord ρ r x ∈ tag ρ r x := by simp [tag]
    rw [h] at hx
    simpa only [tag, Set.mem_insert_iff, Set.mem_singleton_iff, Same,
      straight_iff_frontWord, reversed_iff_backWord] using hx
  · intro h
    unfold tag
    rcases h with h | h
    · have hb : backWord ρ r x = backWord ρ r y := by
        refine Prod.ext (Fin.ext (congrArg Int.toNat h.1)) ?_
        funext i
        have hi := offset_le i
        have he := h.2 (-i.val) (by omega)
        rw [show x + -i.val = x - i.val by omega,
            show y + -i.val = y - i.val by omega] at he
        exact congrArg Bool.not he
      rw [straight_iff_frontWord.mp h, hb]
    · have hs : Reversed ρ r y x := by
        refine ⟨h.1.symm, ?_⟩
        intro i hi
        have he := h.2 (-i) (by omega)
        rw [show x + -i = x - i by omega, show y - -i = y + i by omega] at he
        rw [he, Bool.not_not]
      rw [reversed_iff_backWord.mp h, ← reversed_iff_backWord.mp hs]
      exact Set.pair_comm _ _
theorem QuasiPeriodic.separated_types (hρ : QuasiPeriodic ρ) (r L : ℕ) :
    ∃ s : ℕ, r ≤ s ∧ Finite (Set (Window s)) ∧
      (∀ x y, tag ρ s x = tag ρ s y → tag ρ r x = tag ρ r y) ∧
      (∀ x y, tag ρ s x = tag ρ s y → x < y → x + L < y) := by
  obtain ⟨u, _, hu⟩ := hρ.uniform_separation L
  let s := max r u
  refine ⟨s, le_max_left _ _, finite_tags s, ?_, ?_⟩
  · intro x y he
    exact tag_eq_iff.mpr ((tag_eq_iff.mp he).shrink (le_max_left _ _))
  · intro x y he hxy
    by_contra! hle
    exact hu x y hxy hle ((tag_eq_iff.mp he).shrink (le_max_right _ _))
end LocalTypes
section Midpoints
def Midpoint (P : ℤ → Prop) (m : ℤ) : Prop :=
  ∃ d : ℤ, Next P (m - d) (m + d)
theorem Cuts.exists_midpoint (h : Cuts ρ P r) : ∃ m, Midpoint P m := by
  obtain ⟨a, ha⟩ := h.frequent.exists_site
  obtain ⟨b, hab⟩ := h.frequent.has_next ha
  have he := h.even a ha
  have hf := h.even b hab.2.1
  refine ⟨(a + b) / 2, (b - a) / 2, ?_⟩
  rw [show (a + b) / 2 - (b - a) / 2 = a by omega,
      show (a + b) / 2 + (b - a) / 2 = b by omega]
  exact hab
theorem Syndetic.radius_bound (h : Syndetic P) :
    ∃ k : ℕ, ∀ m d : ℤ, Next P (m - d) (m + d) → d.natAbs ≤ k := by
  obtain ⟨B, _, hb⟩ := h.bounded_gaps
  refine ⟨B.toNat, ?_⟩
  intro m d hmd
  have h₁ := hb _ _ hmd
  have h₂ := hmd.2.2.1
  omega
theorem Recognizes.offsets {k : ℕ} (hP : Recognizes ρ r P) (he : Same ρ (r + k) x y) :
    (∀ i : ℤ, i.natAbs ≤ k → (P (x + i) ↔ P (y + i))) ∨
    (∀ i : ℤ, i.natAbs ≤ k → (P (x + i) ↔ P (y - i))) := by
  have hp := he.parity
  rcases he with hs | hs
  · left
    intro i hi
    refine hP _ _ (Or.inl ⟨by omega, ?_⟩)
    intro j hj
    rw [add_assoc, add_assoc]
    exact hs.2 (i + j) (by omega)
  · right
    intro i hi
    refine hP _ _ (Or.inr ⟨by omega, ?_⟩)
    intro j hj
    rw [add_assoc, show y - i - j = y - (i + j) by omega]
    exact hs.2 (i + j) (by omega)
theorem Recognizes.transfer_tile {k : ℕ} {d : ℤ} (hP : Recognizes ρ r P)
    (he : Same ρ (r + k) x y) (hn : Next P (x - d) (x + d)) (hd : d.natAbs ≤ k) :
    Next P (y - d) (y + d) := by
  obtain ⟨hl, hr, hpos, hgap⟩ := hn
  rcases hP.offsets he with h | h
  · have ha := h (-d) (by omega)
    rw [show x + -d = x - d by omega, show y + -d = y - d by omega] at ha
    refine ⟨ha.mp hl, (h d hd).mp hr, by omega, ?_⟩
    intro t h₁ h₂ ht
    have hh := h (t - y) (by omega)
    rw [show y + (t - y) = t by omega] at hh
    exact hgap (x + (t - y)) (by omega) (by omega) (hh.mpr ht)
  · have ha := h (-d) (by omega)
    rw [show x + -d = x - d by omega, show y - -d = y + d by omega] at ha
    refine ⟨(h d hd).mp hr, ha.mp hl, by omega, ?_⟩
    intro t h₁ h₂ ht
    have hh := h (y - t) (by omega)
    rw [show y - (y - t) = t by omega] at hh
    exact hgap (x + (y - t)) (by omega) (by omega) (hh.mpr ht)
theorem Cuts.midpoint_rule (h : Cuts ρ P r) : ∃ k, Recognizes ρ k (Midpoint P) := by
  obtain ⟨k, hk⟩ := h.frequent.radius_bound
  refine ⟨r + k, ?_⟩
  intro x y he
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, h.rule.transfer_tile he hd (hk x d hd)⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, h.rule.transfer_tile he.symm hd (hk y d hd)⟩
theorem Cuts.oriented_midpoints (h : Cuts ρ P r) (hρ : QuasiPeriodic ρ) (b : Bool) :
    Syndetic (fun m => Midpoint P m ∧ ρ m = b) := by
  obtain ⟨k, hk⟩ := h.midpoint_rule
  obtain ⟨m, hm⟩ := h.exists_midpoint
  by_cases hb : ρ m = b
  · refine (hρ.copies k m).mono ?_
    intro t ht
    exact ⟨(hk m t (Or.inl ht)).mp hm, ht.center.symm.trans hb⟩
  · have hflip : ∀ a c : Bool, a ≠ c → (!a) = c := by
      intro a c
      cases a <;> cases c <;> simp
    refine (hρ.mirrors k m).mono ?_
    intro t ht
    refine ⟨(hk m t (Or.inr ht)).mp hm, ?_⟩
    rw [← hflip _ _ hb, ht.center, Bool.not_not]
def AlignedPair (ρ : Labels) (P : ℤ → Prop) (b : Bool) (D x y : ℤ) : Prop :=
  ∃ u d v e : ℤ, Next P (u - d) (u + d) ∧ Next P (v - e) (v + e) ∧
    ρ u = b ∧ ρ v = b ∧ x + D < u - d ∧ u + d + D < v - e ∧ v + e + D < y
theorem Cuts.aligned_pair (h : Cuts ρ P r) (hρ : QuasiPeriodic ρ) (D : ℤ) (hD : 0 ≤ D) :
    ∃ L : ℤ, 0 < L ∧ ∀ b x y, x + L ≤ y → AlignedPair ρ P b D x y := by
  obtain ⟨k, hk⟩ := h.frequent.radius_bound
  obtain ⟨B, hB, hf⟩ := h.oriented_midpoints hρ false
  obtain ⟨C, hC, ht⟩ := h.oriented_midpoints hρ true
  have hs : ∀ (b : Bool) (a : ℤ), ∃ t : ℤ,
      a ≤ t ∧ t < a + (B + C) ∧ Midpoint P t ∧ ρ t = b := by
    intro b a
    cases b with
    | false =>
      obtain ⟨t, h₁, h₂, hh⟩ := hf a
      exact ⟨t, h₁, by omega, hh⟩
    | true =>
      obtain ⟨t, h₁, h₂, hh⟩ := ht a
      exact ⟨t, h₁, by omega, hh⟩
  refine ⟨2 * (B + C) + 3 * D + 4 * (k : ℤ) + 4, by omega, ?_⟩
  intro b x y hxy
  obtain ⟨u, h₁, h₂, ⟨d, hud⟩, hu⟩ := hs b (x + D + (k : ℤ) + 1)
  obtain ⟨v, h₃, h₄, ⟨e, hve⟩, hv⟩ := hs b (u + D + 2 * (k : ℤ) + 1)
  have hd := hk u d hud
  have he := hk v e hve
  exact ⟨u, d, v, e, hud, hve, hu, hv, by omega, by omega, by omega⟩
theorem Cuts.coarsen_aligned (h : Cuts ρ P r) (hρ : QuasiPeriodic ρ) (D : ℤ) (hD : 0 ≤ D) :
    ∃ Q : ℤ → Prop, ∃ s : ℕ, Cuts ρ Q s ∧ (∀ t, Q t → P t) ∧
      ∀ x y, Next Q x y → AlignedPair ρ P (ρ ((x + y) / 2)) D x y := by
  obtain ⟨L, _, hl⟩ := h.aligned_pair hρ D hD
  obtain ⟨Q, s, hc, sub, _, _, hbound⟩ := h.coarsen hρ L.toNat
  refine ⟨Q, s, hc, sub, ?_⟩
  intro x y hxy
  have ht := (hbound x y hxy).1
  exact hl _ x y (by omega)
end Midpoints
section RealOccurrences
theorem Syndetic.real_occurrences (h : Syndetic P) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℝ, ∃ i : ℤ, P i ∧ a ≤ (i : ℝ) / 2 ∧
      (i : ℝ) / 2 ≤ a + B := by
  obtain ⟨M, hM, hs⟩ := h
  refine ⟨((M : ℝ) + 1) / 2, by positivity, ?_⟩
  intro a
  obtain ⟨i, hi, hi', hpi⟩ := hs ⌈2 * a⌉
  have hm : (⌈2 * a⌉ : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hn : (i : ℝ) < (⌈2 * a⌉ : ℝ) + (M : ℝ) := by exact_mod_cast hi'
  exact ⟨i, hpi, by linarith [Int.le_ceil (2 * a)],
    by linarith [Int.ceil_lt_add_one (2 * a)]⟩
theorem QuasiPeriodic.real_copies (hρ : QuasiPeriodic ρ) (r : ℕ) (v : ℝ)
    (T C : ℝ → Prop)
    (ht : ∀ i : ℤ, Straight ρ r 0 i → T ((i : ℝ) / 2))
    (hc : ∀ i : ℤ, Reversed ρ r 0 i → C ((i : ℝ) / 2)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ a : ℝ, ∃ t c : ℝ,
      v + t ∈ Set.Icc a (a + R) ∧ c - v ∈ Set.Icc a (a + R) ∧ T t ∧ C c := by
  obtain ⟨B, hB, hstraight⟩ := (hρ.copies r 0).real_occurrences
  obtain ⟨D, hD, hreverse⟩ := (hρ.mirrors r 0).real_occurrences
  refine ⟨B + D, add_nonneg hB hD, ?_⟩
  intro a
  obtain ⟨i, hi, hi₁, hi₂⟩ := hstraight (a - v)
  obtain ⟨j, hj, hj₁, hj₂⟩ := hreverse (a + v)
  exact ⟨(i : ℝ) / 2, (j : ℝ) / 2, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ht i hi, hc j hj⟩
end RealOccurrences
end K2179.Recurrence
end

-- K2179.Selectors
section
namespace K2179.Selectors
open K2179.Recurrence
structure Occ where
  site : ℤ
  pos : Bool
  deriving DecidableEq
def Occ.atOffset (p : Occ) (i : ℤ) : ℤ :=
  if p.pos then p.site + i else p.site - i
def Occ.move (p : Occ) (k : ℤ) : Occ :=
  ⟨p.atOffset (2 * k), p.pos⟩
def sign (ρ : Labels) (p : Occ) (i : ℤ) : Bool :=
  if p.pos then ρ (p.site + i) else !(ρ (p.site - i))
def word (ρ : Labels) (r : ℕ) (p : Occ) : Window r :=
  (⟨(p.site % 2).toNat, by omega⟩, fun i => sign ρ p i.val)
variable {ρ σ : Labels} {p q : Occ} {r s n : ℕ} {i k : ℤ}
@[simp] theorem Occ.move_zero (p : Occ) : p.move 0 = p := by
  rcases p with ⟨x, b⟩
  cases b <;> simp [move, atOffset]
theorem Occ.move_add (p : Occ) (i j : ℤ) :
    (p.move i).move j = p.move (i + j) := by
  rcases p with ⟨x, b⟩
  cases b <;> simp [move, atOffset] <;> omega
theorem Occ.move_parity (p : Occ) (k : ℤ) : (p.move k).site % 2 = p.site % 2 := by
  rcases p with ⟨x, b⟩
  cases b <;> simp [move, atOffset]
theorem sign_move (ρ : Labels) (p : Occ) (k i : ℤ) :
    sign ρ (p.move k) i = sign ρ p (2 * k + i) := by
  rcases p with ⟨x, b⟩
  cases b <;> simp [sign, Occ.move, Occ.atOffset, add_assoc, sub_sub]
private theorem offset_bound (i : Offset r) : i.val.natAbs ≤ r := by
  have h := Finset.mem_Icc.mp i.property
  omega
theorem word_eq :
    word ρ r p = word σ r q ↔
      p.site % 2 = q.site % 2 ∧
      ∀ i : ℤ, i.natAbs ≤ r → sign ρ p i = sign σ q i := by
  constructor
  · intro h
    have hp : (p.site % 2).toNat = (q.site % 2).toNat :=
      congrArg (fun w : Window r => w.1.val) h
    refine ⟨by omega, ?_⟩
    intro i hi
    let t : Offset r := ⟨i, Finset.mem_Icc.mpr (by omega)⟩
    exact congrArg (fun w : Window r => w.2 t) h
  · rintro ⟨hp, hs⟩
    refine Prod.ext (Fin.ext (congrArg Int.toNat hp)) ?_
    funext i
    exact hs i.val (offset_bound i)
theorem word_shrink (h : word ρ r p = word σ r q) (hs : s ≤ r) :
    word ρ s p = word σ s q := by
  obtain ⟨hp, hh⟩ := word_eq.mp h
  exact word_eq.mpr ⟨hp, fun i hi => hh i (hi.trans hs)⟩
theorem word_move (h : word ρ r p = word σ r q) (hk : 2 * k.natAbs + s ≤ r) :
    word ρ s (p.move k) = word σ s (q.move k) := by
  obtain ⟨hp, hh⟩ := word_eq.mp h
  refine word_eq.mpr ⟨by rw [Occ.move_parity, Occ.move_parity, hp], ?_⟩
  intro i hi
  rw [sign_move, sign_move]
  exact hh _ (by omega)
theorem word_same (h : word ρ r p = word ρ r q) : Same ρ r p.site q.site := by
  rcases p with ⟨x, b⟩
  rcases q with ⟨y, c⟩
  cases b <;> cases c
  · obtain ⟨hp, hw⟩ := word_eq.mp h
    refine Or.inl ⟨hp, ?_⟩
    intro i hi
    simpa [sign, sub_neg_eq_add] using hw (-i) (by omega)
  · exact Same.symm (Or.inr (reversed_iff_backWord.mpr h.symm))
  · exact Or.inr (reversed_iff_backWord.mpr h)
  · exact Or.inl (straight_iff_frontWord.mpr h)
theorem word_unique_at_site (h : word ρ r p = word ρ r q) (hs : p.site = q.site) :
    p = q := by
  rcases p with ⟨x, b⟩
  rcases q with ⟨y, c⟩
  change x = y at hs
  subst y
  have h0 := (word_eq.mp h).2 0 (by simp)
  cases b <;> cases c <;> cases hv : ρ x <;> simp [sign, hv] at h0 ⊢
def Spaced (ρ : Labels) (r L : ℕ) : Prop :=
  ∀ p q, word ρ r p = word ρ r q → (p.site - q.site).natAbs ≤ L → p = q
theorem basic_partition (hρ : QuasiPeriodic ρ) (L : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧ Finite (Window r) ∧ Spaced ρ r L := by
  obtain ⟨r, hr, hs⟩ := hρ.uniform_separation (L + 1)
  refine ⟨r, by omega, by classical exact inferInstance, ?_⟩
  intro p q h hd
  have hw := word_same h
  apply word_unique_at_site h
  rcases lt_trichotomy p.site q.site with hlt | he | hgt
  · exact (hs _ _ hlt (by omega) hw).elim
  · exact he
  · exact (hs _ _ hgt (by omega) hw.symm).elim
section Symmetry
def translate (a : ℤ) (ρ : Labels) : Labels := fun t => ρ (t - 2 * a)
def reflect (a : ℤ) (ρ : Labels) : Labels := fun t => !(ρ (2 * a - t))
def Occ.translated (p : Occ) (a : ℤ) : Occ := ⟨p.site + 2 * a, p.pos⟩
def Occ.reflected (p : Occ) (a : ℤ) : Occ := ⟨2 * a - p.site, !p.pos⟩
theorem move_translate (p : Occ) (a k : ℤ) :
    (p.translated a).move k = (p.move k).translated a := by
  rcases p with ⟨x, b⟩
  cases b <;> simp [Occ.translated, Occ.move, Occ.atOffset] <;> omega
theorem move_reflect (p : Occ) (a k : ℤ) :
    (p.reflected a).move k = (p.move k).reflected a := by
  rcases p with ⟨x, b⟩
  cases b <;> simp [Occ.reflected, Occ.move, Occ.atOffset] <;> omega
theorem word_translate (ρ : Labels) (p : Occ) (a : ℤ) (r : ℕ) :
    word (translate a ρ) r (p.translated a) = word ρ r p := by
  refine word_eq.mpr ⟨by simp [Occ.translated], ?_⟩
  intro i _
  rcases p with ⟨x, b⟩
  cases b <;> simp only [sign, Occ.translated, translate, Bool.false_eq_true,
    ↓reduceIte] <;> congr 2 <;> omega
theorem word_reflect (ρ : Labels) (p : Occ) (a : ℤ) (r : ℕ) :
    word (reflect a ρ) r (p.reflected a) = word ρ r p := by
  refine word_eq.mpr ⟨?_, ?_⟩
  · change (2 * a - p.site) % 2 = p.site % 2
    omega
  intro i _
  rcases p with ⟨x, b⟩
  cases b <;> simp [sign, Occ.reflected, reflect] <;> congr 1 <;> omega
end Symmetry
abbrev Rule := Labels → Occ → Prop
def Depends (s : ℕ) (P : Rule) : Prop :=
  ∀ ρ σ p q, word ρ s p = word σ s q → (P ρ p ↔ P σ q)
inductive Derivable (r : ℕ) : Window r → Rule → Prop
  | atom (a : Window r) : Derivable r a (fun ρ p => word ρ r p = a)
  | empty (a : Window r) : Derivable r a (fun _ _ => False)
  | meet {a b : Window r} {P Q : Rule} (k : ℤ) (hk : k.natAbs ≤ 1)
      (hP : Derivable r a P) (hQ : Derivable r b Q) :
      Derivable r a (fun ρ p => P ρ p ∧ Q ρ (p.move k))
  | unite {a : Window r} {P Q : Rule} (hP : Derivable r a P) (hQ : Derivable r a Q)
      (hd : ∀ ρ p, P ρ p → Q ρ p → False) :
      Derivable r a (fun ρ p => P ρ p ∨ Q ρ p)
variable {a b : Window r} {P Q : Rule}
theorem Derivable.congr (hP : Derivable r a P) (he : ∀ ρ p, P ρ p ↔ Q ρ p) :
    Derivable r a Q := by
  have e : P = Q := funext fun ρ => funext fun p => propext (he ρ p)
  rw [← e]
  exact hP
theorem Derivable.subset (h : Derivable r a P) : ∀ ρ p, P ρ p → word ρ r p = a := by
  induction h with
  | atom => exact fun _ _ h => h
  | empty => exact fun _ _ h => h.elim
  | meet _ _ _ _ ih _ => exact fun ρ p h => ih ρ p h.1
  | unite _ _ _ ih ik => exact fun ρ p h => Or.elim h (ih ρ p) (ik ρ p)
theorem Derivable.depends (h : Derivable r a P) : ∃ s, Depends s P := by
  induction h with
  | atom a =>
    refine ⟨r, ?_⟩
    intro ρ σ p q hw
    exact ⟨fun he => hw.symm.trans he, fun he => hw.trans he⟩
  | empty => exact ⟨0, fun _ _ _ _ _ => Iff.rfl⟩
  | meet k hk _ _ ih ik =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := ik
    refine ⟨u + v + 2, ?_⟩
    intro ρ σ p q hw
    exact and_congr (hu _ _ _ _ (word_shrink hw (by omega)))
      (hv _ _ _ _ (word_move (k := k) hw (by omega)))
  | unite _ _ _ ih ik =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := ik
    refine ⟨u + v, ?_⟩
    intro ρ σ p q hw
    exact or_congr (hu _ _ _ _ (word_shrink hw (by omega)))
      (hv _ _ _ _ (word_shrink hw (by omega)))
theorem Derivable.equivariant (h : Derivable r a P) (ρ : Labels) (p : Occ) (c : ℤ) :
    (P (translate c ρ) (p.translated c) ↔ P ρ p) ∧
    (P (reflect c ρ) (p.reflected c) ↔ P ρ p) := by
  obtain ⟨s, hs⟩ := h.depends
  exact ⟨hs _ _ _ _ (word_translate ρ p c s), hs _ _ _ _ (word_reflect ρ p c s)⟩
theorem Derivable.finite_union {ι : Type} [Fintype ι]
    (F : ι → Rule) (hf : ∀ i, Derivable r a (F i))
    (hd : ∀ i j ρ p, F i ρ p → F j ρ p → i = j) :
    Derivable r a (fun ρ p => ∃ i, F i ρ p) := by
  classical
  suffices hs : ∀ s : Finset ι, Derivable r a (fun ρ p => ∃ i ∈ s, F i ρ p) by
    exact (hs Finset.univ).congr (by intros; simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact (Derivable.empty a).congr (by intros; simp)
  | @insert i s hi ih =>
    have hjoin := Derivable.unite (hf i) ih (by
      intro ρ p hp
      rintro ⟨j, hj, hq⟩
      exact hi ((hd j i ρ p hq hp) ▸ hj))
    exact hjoin.congr (fun ρ p => (Finset.exists_mem_insert i s (fun j => F j ρ p)).symm)
def Available (r : ℕ) (P : Rule) : Prop :=
  ∀ a : Window r, Derivable r a (fun ρ p => word ρ r p = a ∧ P ρ p)
theorem Available.congr (hP : Available r P) (he : ∀ ρ p, P ρ p ↔ Q ρ p) :
    Available r Q :=
  fun a => (hP a).congr (fun ρ p => and_congr Iff.rfl (he ρ p))
theorem available_atom (r : ℕ) (A : Window r → Prop) :
    Available r (fun ρ p => A (word ρ r p)) := by
  intro a
  by_cases h : A a
  · apply (Derivable.atom a).congr
    intro ρ p
    exact ⟨fun he => ⟨he, Eq.mp (congrArg A he.symm) h⟩, And.left⟩
  · apply (Derivable.empty a).congr
    intro ρ p
    exact ⟨False.elim, fun ⟨he, hp⟩ => h (he ▸ hp)⟩
theorem Available.and (hP : Available r P) (hQ : Available r Q) :
    Available r (fun ρ p => P ρ p ∧ Q ρ p) := by
  intro a
  apply (Derivable.meet 0 (by simp) (hP a) (hQ a)).congr
  intro ρ p
  rw [Occ.move_zero]
  exact ⟨fun ⟨⟨he, hp⟩, _, hq⟩ => ⟨he, hp, hq⟩,
    fun ⟨he, hp, hq⟩ => ⟨⟨he, hp⟩, he, hq⟩⟩
theorem Available.adjacent (hP : Available r P) (k : ℤ) (hk : k.natAbs ≤ 1) :
    Available r (fun ρ p => P ρ (p.move k)) := by
  classical
  intro a
  let F : Window r → Rule := fun b ρ p =>
    word ρ r p = a ∧ word ρ r (p.move k) = b ∧ P ρ (p.move k)
  have hf : ∀ b, Derivable r a (F b) :=
    fun b => Derivable.meet k hk (Derivable.atom a) (hP b)
  have hd : ∀ b c ρ p, F b ρ p → F c ρ p → b = c :=
    fun _ _ _ _ h₁ h₂ => h₁.2.1.symm.trans h₂.2.1
  apply (Derivable.finite_union F hf hd).congr
  intro ρ p
  constructor
  · rintro ⟨_, he, _, hp⟩
    exact ⟨he, hp⟩
  · rintro ⟨he, hp⟩
    exact ⟨_, he, rfl, hp⟩
theorem Available.shift (hP : Available r P) (k : ℤ) :
    Available r (fun ρ p => P ρ (p.move k)) := by
  induction k using Int.induction_on with
  | zero => simpa only [Occ.move_zero] using hP
  | succ i ih =>
    apply (ih.adjacent 1 (by simp)).congr
    intro ρ p
    rw [Occ.move_add, add_comm (1 : ℤ)]
  | pred i ih =>
    apply (ih.adjacent (-1) (by simp)).congr
    intro ρ p
    rw [Occ.move_add, show (-1 : ℤ) + -(i : ℤ) = -(i : ℤ) - 1 by omega]
theorem Available.forall_finite {ι : Type} [Fintype ι]
    (F : ι → Rule) (hf : ∀ i, Available r (F i)) :
    Available r (fun ρ p => ∀ i, F i ρ p) := by
  classical
  suffices hs : ∀ s : Finset ι, Available r (fun ρ p => ∀ i ∈ s, F i ρ p) by
    exact (hs Finset.univ).congr (by intros; simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact (available_atom r (fun _ => True)).congr (by intros; simp)
  | @insert i s _ ih =>
    exact ((hf i).and ih).congr (fun ρ p => (Finset.forall_mem_insert i s (fun j => F j ρ p)).symm)
theorem available_sign (hr : 1 ≤ r) (i : ℤ) (b : Bool) :
    Available r (fun ρ p => sign ρ p i = b) := by
  let j : Offset r := ⟨i % 2, Finset.mem_Icc.mpr (by omega)⟩
  apply ((available_atom r (fun w => w.2 j = b)).shift (i / 2)).congr
  intro ρ p
  change (sign ρ (p.move (i / 2)) (i % 2) = b ↔ sign ρ p i = b)
  rw [sign_move, show 2 * (i / 2) + i % 2 = i by omega]
theorem available_word (hr : 1 ≤ r) (w : Window n) :
    Available r (fun ρ p => word ρ n p = w) := by
  classical
  have hpar := available_atom r (fun v => v.1 = w.1)
  have hb := Available.forall_finite
    (fun (i : Offset n) ρ p => sign ρ p i.val = w.2 i)
    (fun i => available_sign hr i.val (w.2 i))
  apply (hpar.and hb).congr
  intro ρ p
  constructor
  · rintro ⟨hp, he⟩
    exact Prod.ext hp (funext he)
  · intro he
    exact ⟨congrArg Prod.fst he, fun i => congrArg (fun v : Window n => v.2 i) he⟩
theorem available_window (hr : 1 ≤ r) (A : Window n → Prop) :
    Available r (fun ρ p => A (word ρ n p)) := by
  classical
  intro a
  let F : Window n → Rule := fun w ρ p =>
    word ρ r p = a ∧ word ρ n p = w ∧ A w
  have hf : ∀ w, Derivable r a (F w) := by
    intro w
    by_cases hw : A w
    · exact ((available_word hr w) a).congr (by intro ρ p; simp [F, hw])
    · exact (Derivable.empty a).congr (by intro ρ p; simp [F, hw])
  have hd : ∀ b c ρ p, F b ρ p → F c ρ p → b = c :=
    fun _ _ _ _ h₁ h₂ => h₁.2.1.symm.trans h₂.2.1
  apply (Derivable.finite_union F hf hd).congr
  intro ρ p
  constructor
  · rintro ⟨w, he, hw, hh⟩
    exact ⟨he, Eq.mp (congrArg A hw.symm) hh⟩
  · rintro ⟨he, hp⟩
    exact ⟨_, he, rfl, hp⟩
theorem Depends.available (h : Depends n P) (hr : 1 ≤ r) : Available r P := by
  let A : Window n → Prop := fun w => ∃ ρ p, word ρ n p = w ∧ P ρ p
  apply (available_window hr A).congr
  intro ρ p
  constructor
  · rintro ⟨σ, q, he, hq⟩
    exact (h σ ρ q p he).mp hq
  · exact fun hp => ⟨ρ, p, rfl, hp⟩
theorem derivable_iff (hr : 1 ≤ r) :
    Derivable r a P ↔ (∃ s, Depends s P) ∧ (∀ ρ p, P ρ p → word ρ r p = a) := by
  refine ⟨fun h => ⟨h.depends, h.subset⟩, ?_⟩
  rintro ⟨⟨s, hs⟩, sub⟩
  apply (hs.available hr a).congr
  exact fun ρ p => ⟨And.right, fun hp => ⟨sub _ _ hp, hp⟩⟩
theorem synthesize_on (hr : 1 ≤ r) (C : Occ → Prop)
    (hl : ∀ p q, word ρ n p = word ρ n q → (C p ↔ C q))
    (hc : ∀ p, C p → word ρ r p = a) :
    ∃ P : Rule, Derivable r a P ∧ ∀ p, P ρ p ↔ C p := by
  let A : Window n → Prop := fun w => ∃ p, word ρ n p = w ∧ C p
  refine ⟨_, available_window hr A a, ?_⟩
  intro p
  constructor
  · rintro ⟨_, q, he, hq⟩
    exact (hl q p he).mp hq
  · exact fun hp => ⟨hc p hp, p, rfl, hp⟩
end K2179.Selectors
end

-- K2179.Guarded
section
namespace K2179.Selectors
open K2179.Recurrence
variable {ρ : Labels} {p q : Occ} {r s n k M : ℕ} {d D i : ℤ}
variable {P Q : ℤ → Prop}
def Occ.slide (p : Occ) (i : ℤ) : Occ := ⟨p.atOffset i, p.pos⟩
theorem sign_slide (ρ : Labels) (p : Occ) (i j : ℤ) :
    sign ρ (p.slide i) j = sign ρ p (i + j) := by
  rcases p with ⟨x, b⟩
  cases b <;> simp [sign, Occ.slide, Occ.atOffset, add_assoc, sub_sub]
theorem word_slide (he : word ρ r p = word ρ r q) (h : i.natAbs + s ≤ r) :
    word ρ s (p.slide i) = word ρ s (q.slide i) := by
  obtain ⟨hp, hh⟩ := word_eq.mp he
  refine word_eq.mpr ⟨?_, ?_⟩
  · change p.atOffset i % 2 = q.atOffset i % 2
    unfold Occ.atOffset
    split_ifs <;> omega
  intro j hj
  rw [sign_slide, sign_slide]
  exact hh _ (by omega)
theorem sign_agrees (ρ : Labels) (p : Occ) (i : ℤ) :
    sign ρ p i = true ↔ ρ (p.atOffset i) = p.pos := by
  rcases p with ⟨x, b⟩
  cases b <;> simp [sign, Occ.atOffset]
theorem sign_center (ρ : Labels) (p : Occ) :
    sign ρ p 0 = true ↔ ρ p.site = p.pos := by
  rw [sign_agrees]
  simp [Occ.atOffset]
def Child (ρ : Labels) (P : ℤ → Prop) (p : Occ) (i d : ℤ) : Prop :=
  Next P (p.atOffset i - d) (p.atOffset i + d) ∧ sign ρ p i = true
structure Plan where
  u : ℤ
  du : ℤ
  v : ℤ
  dv : ℤ
  deriving DecidableEq
def Fits (ρ : Labels) (P : ℤ → Prop) (D : ℤ) (p : Occ) (d : ℤ) (w : Plan) : Prop :=
  Child ρ P p w.u w.du ∧ Child ρ P p w.v w.dv ∧
  -d + D < w.u - w.du ∧ w.u + w.du + D < w.v - w.dv ∧ w.v + w.dv + D < d
def Parent (ρ : Labels) (Q : ℤ → Prop) (p : Occ) (d : ℤ) : Prop :=
  ρ p.site = p.pos ∧ Next Q (p.site - d) (p.site + d)
theorem plan_of_pair (ha : AlignedPair ρ P p.pos D (p.site - d) (p.site + d)) :
    ∃ w, Fits ρ P D p d w := by
  obtain ⟨u, a, v, b, hu, hv, hsu, hsv, h₁, h₂, h₃⟩ := ha
  by_cases hp : p.pos = true
  · have eu : p.atOffset (u - p.site) = u := by simp [Occ.atOffset, hp]
    have ev : p.atOffset (v - p.site) = v := by simp [Occ.atOffset, hp]
    refine ⟨⟨u - p.site, a, v - p.site, b⟩, ?_⟩
    change Child ρ P p (u - p.site) a ∧ Child ρ P p (v - p.site) b ∧
      -d + D < u - p.site - a ∧ u - p.site + a + D < v - p.site - b ∧
      v - p.site + b + D < d
    unfold Child
    rw [sign_agrees, sign_agrees, eu, ev]
    exact ⟨⟨hu, hsu⟩, ⟨hv, hsv⟩, by omega, by omega, by omega⟩
  · have eu : p.atOffset (p.site - u) = u := by simp [Occ.atOffset, hp]
    have ev : p.atOffset (p.site - v) = v := by simp [Occ.atOffset, hp]
    refine ⟨⟨p.site - v, b, p.site - u, a⟩, ?_⟩
    change Child ρ P p (p.site - v) b ∧ Child ρ P p (p.site - u) a ∧
      -d + D < p.site - v - b ∧ p.site - v + b + D < p.site - u - a ∧
      p.site - u + a + D < d
    unfold Child
    rw [sign_agrees, sign_agrees, eu, ev]
    exact ⟨⟨hv, hsv⟩, ⟨hu, hsu⟩, by omega, by omega, by omega⟩
private theorem next_radius_unique {m d e : ℤ} (hd : Next P (m - d) (m + d))
    (he : Next P (m - e) (m + e)) : d = e := by
  have h₁ := hd.2.2.1
  have h₂ := he.2.2.1
  rcases lt_trichotomy d e with h | h | h
  · exact (he.2.2.2 (m - d) (by omega) (by omega) hd.1).elim
  · exact h
  · exact (hd.2.2.2 (m - e) (by omega) (by omega) he.1).elim
theorem Child.transfer (hc : Child ρ P p i d) (hP : Cuts ρ P r)
    (hk : ∀ m e : ℤ, Next P (m - e) (m + e) → e.natAbs ≤ k)
    (he : word ρ n p = word ρ n q) (hi : i.natAbs + (r + k) ≤ n) :
    Child ρ P q i d := by
  have hw := word_same (word_slide he hi)
  have hs := (word_eq.mp he).2 i (by omega)
  exact ⟨hP.rule.transfer_tile hw hc.1 (hk _ _ hc.1), hs.symm.trans hc.2⟩
theorem Fits.transfer {w : Plan} (hf : Fits ρ P D p d w) (hD : 0 ≤ D)
    (hP : Cuts ρ P r)
    (hk : ∀ m e : ℤ, Next P (m - e) (m + e) → e.natAbs ≤ k)
    (hd : d.natAbs ≤ M) (he : word ρ n p = word ρ n q) (hn : M + (r + k) ≤ n) :
    Fits ρ P D q d w := by
  obtain ⟨hu, hv, h₁, h₂, h₃⟩ := hf
  have ha := hu.1.2.2.1
  have hb := hv.1.2.2.1
  exact ⟨hu.transfer hP hk he (by omega), hv.transfer hP hk he (by omega), h₁, h₂, h₃⟩
theorem choose_plans (hP : Cuts ρ P r) (hQ : Cuts ρ Q s) (hD : 0 ≤ D)
    (ha : ∀ x y, Next Q x y → AlignedPair ρ P (ρ ((x + y) / 2)) D x y) :
    ∃ n : ℕ, Finite (Window n) ∧ ∃ f : Window n → Plan,
      ∀ p d, Parent ρ Q p d → Fits ρ P D p d (f (word ρ n p)) := by
  classical
  obtain ⟨k, hk⟩ := hP.frequent.radius_bound
  obtain ⟨M, hM⟩ := hQ.frequent.radius_bound
  let n := M + (r + k) + s
  have hn : M + (r + k) ≤ n := by dsimp [n]; omega
  have hn' : s + M ≤ n := by dsimp [n]; omega
  have chooseOne : ∀ w : Window n, ∃ plan : Plan, ∀ p d, Parent ρ Q p d →
      word ρ n p = w → Fits ρ P D p d plan := by
    intro w
    by_cases h : ∃ p d, Parent ρ Q p d ∧ word ρ n p = w
    · obtain ⟨p, d, hp, hw⟩ := h
      have hpair := ha _ _ hp.2
      rw [show (p.site - d + (p.site + d)) / 2 = p.site by omega, hp.1] at hpair
      obtain ⟨plan, hf⟩ := plan_of_pair (p := p) (d := d) hpair
      refine ⟨plan, ?_⟩
      intro q e hq he
      have eq := hw.trans he.symm
      have hm := word_same (word_shrink eq hn')
      have hd := hM _ _ hp.2
      have ht := hQ.rule.transfer_tile hm hp.2 hd
      have hde := next_radius_unique ht hq.2
      subst e
      exact hf.transfer hD hP hk hd eq hn
    · refine ⟨⟨0, 0, 0, 0⟩, ?_⟩
      intro p d hp hw
      exact (h ⟨p, d, hp, hw⟩).elim
  choose f hf using chooseOne
  exact ⟨n, inferInstance, f, fun p d hp => hf _ p d hp rfl⟩
theorem guarded_coarsening (hP : Cuts ρ P r) (hρ : QuasiPeriodic ρ) (D : ℤ) (hD : 0 ≤ D) :
    ∃ Q : ℤ → Prop, ∃ s : ℕ, Cuts ρ Q s ∧ (∀ t, Q t → P t) ∧
      ∃ n : ℕ, Finite (Window n) ∧ ∃ f : Window n → Plan,
        ∀ p d, Parent ρ Q p d → Fits ρ P D p d (f (word ρ n p)) := by
  obtain ⟨Q, s, hQ, sub, ha⟩ := hP.coarsen_aligned hρ D hD
  exact ⟨Q, s, hQ, sub, choose_plans hP hQ hD ha⟩
theorem parent_selector (hQ : Cuts ρ Q s) (hr : 1 ≤ r) (a : Window r)
    (A : Window n → Prop) :
    ∃ T : Rule, Derivable r a T ∧ ∀ p, T ρ p ↔
      word ρ r p = a ∧ (∃ d, Parent ρ Q p d) ∧ A (word ρ n p) := by
  obtain ⟨j, hj⟩ := hQ.midpoint_rule
  let C : Occ → Prop := fun p =>
    word ρ r p = a ∧ (∃ d, Parent ρ Q p d) ∧ A (word ρ n p)
  refine synthesize_on (n := j + r + n) hr C ?_ (fun _ hp => hp.1)
  intro p q he
  have er := word_shrink he (s := r) (by omega)
  have en := word_shrink he (s := n) (by omega)
  have hm := hj _ _ (word_same (word_shrink he (s := j) (by omega)))
  have h0 := (word_eq.mp he).2 0 (by simp)
  have hs : ρ p.site = p.pos ↔ ρ q.site = q.pos := by
    rw [← sign_center, ← sign_center, h0]
  have hp : (∃ d, Parent ρ Q p d) ↔ ∃ d, Parent ρ Q q d := by
    constructor
    · rintro ⟨d, hb, hd⟩
      obtain ⟨e, he'⟩ := hm.mp ⟨d, hd⟩
      exact ⟨e, hs.mp hb, he'⟩
    · rintro ⟨d, hb, hd⟩
      obtain ⟨e, he'⟩ := hm.mpr ⟨d, hd⟩
      exact ⟨e, hs.mpr hb, he'⟩
  unfold C
  rw [er, en, hp]
theorem even_anchor (hQ : Cuts ρ Q s) (hp : Parent ρ Q (p.slide d) d) :
    p.site % 2 = 0 := by
  rcases p with ⟨x, b⟩
  cases b
  · simpa [Occ.slide, Occ.atOffset] using hQ.even _ hp.2.2.1
  · simpa [Occ.slide, Occ.atOffset] using hQ.even _ hp.2.1
theorem Parent.anchor (hp : Parent ρ Q p d) (hQ : Cuts ρ Q s) :
    ∃ z : ℤ, (Occ.mk (2 * z) p.pos).slide d = p := by
  let b := p.slide (-d)
  have hb : b.slide d = p := by
    dsimp [b]
    rcases p with ⟨x, c⟩
    cases c <;> simp [Occ.slide, Occ.atOffset]
  have ha : b.site % 2 = 0 := even_anchor hQ (p := b) (d := d) (by rwa [hb])
  refine ⟨b.site / 2, ?_⟩
  change (Occ.mk (2 * (b.site / 2)) b.pos).slide d = p
  rw [show 2 * (b.site / 2) = b.site by omega]
  exact hb
theorem anchor_selector (hQ : Cuts ρ Q s) (hr : 1 ≤ r) (a : Window r)
    (d : ℤ) (A : Window n → Prop) :
    ∃ T : Rule, Derivable r a T ∧ ∀ p, T ρ p ↔
      word ρ r p = a ∧ Parent ρ Q (p.slide d) d ∧ A (word ρ n (p.slide d)) := by
  let C : Occ → Prop := fun p =>
    word ρ r p = a ∧ Parent ρ Q (p.slide d) d ∧ A (word ρ n (p.slide d))
  let m := r + n + s + 2 * d.natAbs
  refine synthesize_on (n := m) hr C ?_ (fun _ hp => hp.1)
  intro p q he
  have er := word_shrink he (s := r) (by dsimp [m]; omega)
  have en := word_slide he (i := d) (s := n) (by dsimp [m]; omega)
  have es := word_slide he (i := d) (s := s + d.natAbs) (by dsimp [m]; omega)
  have em := word_same es
  have h0 := (word_eq.mp es).2 0 (by simp)
  have hs : ρ (p.slide d).site = (p.slide d).pos ↔
      ρ (q.slide d).site = (q.slide d).pos := by
    rw [← sign_center, ← sign_center, h0]
  have hp : Parent ρ Q (p.slide d) d ↔ Parent ρ Q (q.slide d) d := by
    exact ⟨fun h => ⟨hs.mp h.1, hQ.rule.transfer_tile em h.2 le_rfl⟩,
           fun h => ⟨hs.mpr h.1, hQ.rule.transfer_tile em.symm h.2 le_rfl⟩⟩
  unfold C
  rw [er, en, hp]
end K2179.Selectors
end

-- K2179.LocalRules
section
namespace K2179.LocalRules
open Set K2179.Localized K2179.Recurrence K2179.Selectors
noncomputable section
variable {ρ : Labels} {r n : ℕ} {a : Window r} {P Q : Rule}
variable {Γ H K : Subgroup Line} {C D : Set Site} {I : Set ℝ} {f F G : Line}
def doubled (p : Site) : Occ := ⟨2 * p.1, p.2⟩
theorem doubled_injective : Function.Injective doubled := by
  intro p q h
  have h₁ : 2 * p.1 = 2 * q.1 := congrArg Occ.site h
  exact Prod.ext (by omega) (congrArg Occ.pos h)
theorem doubled_shift (p : Site) (k : ℤ) :
    doubled (shift k p) = (doubled p).move k := by
  rcases p with ⟨n,b⟩
  cases b <;> simp [doubled, shift, Occ.move, Occ.atOffset] <;> omega
def locations (ρ : Labels) (a : Window r) : Set Site :=
  {p | word ρ r (doubled p) = a}
def selected (ρ : Labels) (P : Rule) : Set Site :=
  {p | P ρ (doubled p)}
theorem separated_atom (hs : Spaced ρ r 10) (a : Window r) :
    Separated (locations ρ a) I₀ := by
  apply separated_I₀
  intro p hp q hq hne
  by_contra hn
  apply hne
  apply doubled_injective
  apply hs _ _ (Eq.trans hp (Eq.symm hq))
  change (2 * p.1 - 2 * q.1).natAbs ≤ 10
  omega
theorem selected_meet (ρ : Labels) (P Q : Rule) (k : ℤ) :
    selected ρ (fun σ p => P σ p ∧ Q σ (p.move k)) =
      selected ρ P ∩ shift k ⁻¹' selected ρ Q := by
  ext p
  change (P ρ (doubled p) ∧ Q ρ ((doubled p).move k)) ↔
    (P ρ (doubled p) ∧ Q ρ (doubled (shift k p)))
  rw [doubled_shift]
theorem placed_union (sep : Separated (C ∪ D) I)
    (dis : ∀ p ∈ C, p ∈ D → False) (h : Placed C I f F) (l : Placed D I f G) :
    Placed (C ∪ D) I f (F * G) := by
  refine ⟨h.supp, ?_, ?_⟩
  · intro p hp t ht
    change F (G (chart p t)) = chart p (f t)
    rcases hp with hp | hp
    · have hn : chart p t ∉ region D I := by
        rintro ⟨q, hq, u, hu, e⟩
        obtain rfl := sep q (Or.inr hq) p (Or.inl hp) u hu t ht e
        exact dis _ hp hq
      rw [l.outside _ hn, h.inside _ hp _ ht]
    · rw [l.inside _ hp _ ht]
      apply h.outside
      rintro ⟨q, hq, u, hu, e⟩
      obtain rfl := sep q (Or.inl hq) p (Or.inr hp) u hu _ (l.supp.maps ht) e
      exact dis _ hq hp
  · intro x hx
    have hc : x ∉ region C I := by
      rintro ⟨p, hp, t, ht, e⟩
      exact hx ⟨p, Or.inl hp, t, ht, e⟩
    have hd : x ∉ region D I := by
      rintro ⟨p, hp, t, ht, e⟩
      exact hx ⟨p, Or.inr hp, t, ht, e⟩
    change F (G x) = x
    rw [l.outside _ hd, h.outside _ hc]
theorem realized_union (sep : Separated (C ∪ D) I)
    (dis : ∀ p ∈ C, p ∈ D → False)
    (hc : H ≤ realized Γ C I) (hd : H ≤ realized Γ D I) :
    H ≤ realized Γ (C ∪ D) I := by
  intro f hf
  obtain ⟨F, hF, h⟩ := mem_realized.mp (hc hf)
  obtain ⟨G, hG, l⟩ := mem_realized.mp (hd hf)
  exact ⟨F * G, Γ.mul_mem hF hG, placed_union sep dis h l⟩
theorem realized_empty (hc : H ≤ realized Γ C I) : H ≤ realized Γ ∅ I := by
  intro f hf
  obtain ⟨_, _, h⟩ := mem_realized.mp (hc hf)
  exact ⟨1, Γ.one_mem, h.supp, fun p hp => (Set.notMem_empty p hp).elim, Supported.one _⟩
structure LocalData (H K : Subgroup Line) : Prop where
  small : K ≤ H
  supp : ∀ f ∈ K, Supported J f
  moves : ∀ k : ℤ, k.natAbs ≤ 1 → ∀ g ∈ K, Localized.translate k g ∈ H
  compress : ∀ f ∈ H, ∃ a ∈ H, a * f * a⁻¹ ∈ K
variable [Group.IsPerfect K]
theorem derived (data : LocalData H K) (hs : Spaced ρ r 10)
    (base : ∀ a : Window r, H ≤ realized Γ (locations ρ a) I₀)
    (h : Derivable r a P) :
    H ≤ realized Γ (selected ρ P) I₀ := by
  induction h with
  | atom a => exact base a
  | empty a => exact realized_empty (base a)
  | @meet a b P Q k hk hP hQ ihP ihQ =>
    rw [selected_meet]
    have sep : Separated (selected ρ P) I₀ :=
      (separated_atom hs a).mono (fun p hp => hP.subset ρ (doubled p) hp)
    exact selector_inter (by omega) (by omega) sep data.small data.supp
      (data.moves k hk) data.compress ihP ihQ
  | @unite a P Q hP hQ hd ihP ihQ =>
    have sep : Separated (selected ρ P ∪ selected ρ Q) I₀ := by
      apply (separated_atom hs a).mono
      intro p hp
      exact Or.elim hp (hP.subset ρ (doubled p)) (hQ.subset ρ (doubled p))
    exact realized_union sep (fun p => hd ρ (doubled p)) ihP ihQ
theorem available (data : LocalData H K) (hs : Spaced ρ r 10)
    (base : ∀ a : Window r, H ≤ realized Γ (locations ρ a) I₀)
    (h : Available r P) (a : Window r) :
    H ≤ realized Γ (locations ρ a ∩ selected ρ P) I₀ :=
  derived data hs base (h a)
def WindowRule (ρ : Labels) (n : ℕ) (C : Set Site) : Prop :=
  ∀ p q, word ρ n (doubled p) = word ρ n (doubled q) → (p ∈ C ↔ q ∈ C)
theorem finite_window_atom (data : LocalData H K) (hs : Spaced ρ r 10) (hr : 1 ≤ r)
    (base : ∀ a : Window r, H ≤ realized Γ (locations ρ a) I₀)
    (h : WindowRule ρ n C) (a : Window r) :
    H ≤ realized Γ (locations ρ a ∩ C) I₀ := by
  let A : Window n → Prop := fun w => ∃ p ∈ C, word ρ n (doubled p) = w
  have e : selected ρ (fun σ p => A (word σ n p)) = C := by
    ext p
    constructor
    · rintro ⟨q, hq, eq⟩
      exact (h q p eq).mp hq
    · exact fun hp => ⟨p, hp, rfl⟩
  have sub := available data hs base (available_window hr A) a
  rw [e] at sub
  exact sub
theorem realized_by_atoms (sep : Separated C I)
    (pieces : ∀ a : Window r, H ≤ realized Γ (locations ρ a ∩ C) I) :
    H ≤ realized Γ C I := by
  classical
  let piece (s : Finset (Window r)) : Set Site := {p | word ρ r (doubled p) ∈ s ∧ p ∈ C}
  have step (s : Finset (Window r)) : H ≤ realized Γ (piece s) I := by
    induction s using Finset.induction_on with
    | empty =>
      have e : piece ∅ = ∅ := by ext; simp [piece]
      rw [e]
      exact realized_empty (pieces (word ρ r (doubled (0, true))))
    | @insert a s ha ih =>
      have e : piece (insert a s) = (locations ρ a ∩ C) ∪ piece s := by
        ext
        simp [piece, locations, or_and_right]
      rw [e]
      refine realized_union (sep.mono ?_) ?_ (pieces a) ih
      · intro p hp
        exact Or.elim hp And.right And.right
      · intro p hp hq
        have he : word ρ r (doubled p) = a := hp.1
        exact ha (he ▸ hq.1)
  have e : piece Finset.univ = C := by ext; simp [piece]
  rw [← e]
  exact step _
theorem finite_window (data : LocalData H K) (hs : Spaced ρ r 10) (hr : 1 ≤ r)
    (base : ∀ a : Window r, H ≤ realized Γ (locations ρ a) I₀)
    (h : WindowRule ρ n C) (sep : Separated C I₀) :
    H ≤ realized Γ C I₀ :=
  realized_by_atoms sep (finite_window_atom data hs hr base h)
private def cell (p : Site) : Set ℝ := Ioo ((p.1 : ℝ) - 2) ((p.1 : ℝ) + 2)
private theorem chart_mem (p : Site) {t : ℝ} (ht : t ∈ I₀) : chart p t ∈ cell p := by
  change -2 < t ∧ t < 2 at ht
  change (p.1 : ℝ) - 2 < chart p t ∧ chart p t < (p.1 : ℝ) + 2
  unfold chart
  split <;> constructor <;> linarith [ht.1, ht.2]
private theorem cell_rep {p : Site} {x : ℝ} (hx : x ∈ cell p) :
    ∃ t ∈ I₀, chart p t = x := by
  change (p.1 : ℝ) - 2 < x ∧ x < (p.1 : ℝ) + 2 at hx
  unfold chart
  by_cases h : p.2 = true
  · refine ⟨x - p.1, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
    rw [if_pos h]
    ring
  · refine ⟨(p.1 : ℝ) - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
    rw [if_neg h]
    ring
private theorem chart_lt (p : Site) (f : Line) {t u : ℝ} (h : chart p t < chart p u) :
    chart p (f t) < chart p (f u) := by
  rcases p with ⟨m, b⟩
  cases b <;> simp only [chart, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · have h' := f.strictMono (show u < t by linarith)
    linarith
  · have h' := f.strictMono (show t < u by linarith)
    linarith
private structure Paste (C : Set Site) (f : Line) (u : ℝ → ℝ) : Prop where
  inside : ∀ p ∈ C, ∀ t ∈ I₀, u (chart p t) = chart p (f t)
  outside : ∀ x ∉ region C I₀, u x = x
private theorem paste_exists (sep : Separated C I₀) (f : Line) :
    ∃ u : ℝ → ℝ, Paste C f u := by
  have point (x : ℝ) : ∃ y : ℝ,
      (∀ p ∈ C, ∀ t ∈ I₀, chart p t = x → y = chart p (f t)) ∧
      (x ∉ region C I₀ → y = x) := by
    by_cases hx : x ∈ region C I₀
    · obtain ⟨p, hp, t, ht, rfl⟩ := hx
      refine ⟨chart p (f t), ?_, fun hn => (hn ⟨p,hp,t,ht,rfl⟩).elim⟩
      intro q hq s hs e
      obtain rfl := sep q hq p hp s hs t ht e
      obtain rfl := chart_injective _ e
      rfl
    · exact ⟨x, fun p hp t ht e => (hx ⟨p, hp, t, ht, e⟩).elim, fun _ => rfl⟩
  choose u hu using point
  exact ⟨u, fun p hp t ht => (hu _).1 p hp t ht rfl, fun x => (hu x).2⟩
variable {u v : ℝ → ℝ}
private theorem Paste.leftInv (hu : Paste C f u) (hv : Paste C f⁻¹ v)
    (sf : Supported I₀ f) : Function.LeftInverse v u := by
  intro x
  by_cases hx : x ∈ region C I₀
  · obtain ⟨p, hp, t, ht, rfl⟩ := hx
    rw [hu.inside _ hp _ ht, hv.inside _ hp _ (sf.maps ht)]
    exact congrArg (chart p) (f.symm_apply_apply t)
  · rw [hu.outside _ hx, hv.outside _ hx]
private theorem Paste.stays (hu : Paste C f u) (sf : Supported I₀ f)
    {p : Site} (hp : p ∈ C) {x : ℝ} (hx : x ∈ cell p) : u x ∈ cell p := by
  obtain ⟨t, ht, rfl⟩ := cell_rep hx
  rw [hu.inside _ hp _ ht]
  exact chart_mem _ (sf.maps ht)
private theorem Paste.strictMono (hu : Paste C f u) (hv : Paste C f⁻¹ v)
    (sf : Supported I₀ f) : StrictMono u := by
  intro x y hxy
  by_cases same : ∃ p ∈ C, x ∈ cell p ∧ y ∈ cell p
  · obtain ⟨p, hp, hx, hy⟩ := same
    obtain ⟨t, ht, rfl⟩ := cell_rep hx
    obtain ⟨s, hs, rfl⟩ := cell_rep hy
    rw [hu.inside _ hp _ ht, hu.inside _ hp _ hs]
    exact chart_lt _ _ hxy
  have hxy' : u x < y := by
    by_cases hx : x ∈ region C I₀
    · obtain ⟨p, hp, t, ht, rfl⟩ := hx
      have hc := chart_mem p ht
      have hy : (p.1 : ℝ) + 2 ≤ y := by
        by_contra! h
        exact same ⟨p, hp, hc, lt_trans hc.1 hxy, h⟩
      exact lt_of_lt_of_le (hu.stays sf hp hc).2 hy
    · rwa [hu.outside _ hx]
  by_cases hy : y ∈ region C I₀
  · obtain ⟨p, hp, t, ht, rfl⟩ := hy
    have hc := chart_mem p ht
    have hx : u x ≤ (p.1 : ℝ) - 2 := by
      by_contra! h
      have hux : u x ∈ cell p := ⟨h, lt_trans hxy' hc.2⟩
      have hx := hv.stays sf.inv hp hux
      rw [hu.leftInv hv sf x] at hx
      exact same ⟨p, hp, hx, hc⟩
    exact lt_of_le_of_lt hx (hu.stays sf hp hc).1
  · rwa [hu.outside _ hy]
theorem exists_placed (sep : Separated C I₀) (sf : Supported I₀ f) :
    ∃ F : Line, Placed C I₀ f F := by
  obtain ⟨u, hu⟩ := paste_exists sep f
  obtain ⟨v, hv⟩ := paste_exists sep f⁻¹
  have hi : Paste C (f⁻¹)⁻¹ u := by simpa using hu
  have onto : Function.Surjective u := (hv.leftInv hi sf.inv).surjective
  exact ⟨StrictMono.orderIsoOfSurjective u (hu.strictMono hv sf) onto, sf, hu.inside, hu.outside⟩
variable {ι : Type*}
structure GeneratorFamily (ρ : Labels) (r : ℕ) (H : Subgroup Line)
    (b : ι → Line) (B : Window r × ι → Line) : Prop where
  finite : (Set.range B).Finite
  placed : ∀ a i, Placed (locations ρ a) I₀ (b i) (B (a, i))
  base : ∀ a : Window r, H ≤ realized (Subgroup.closure (Set.range B)) (locations ρ a) I₀
  atom : ∀ {n C}, WindowRule ρ n C → ∀ a : Window r,
    H ≤ realized (Subgroup.closure (Set.range B)) (locations ρ a ∩ C) I₀
  window : ∀ {n C}, WindowRule ρ n C → Separated C I₀ →
    H ≤ realized (Subgroup.closure (Set.range B)) C I₀
theorem generators_for_partition [Finite ι] (data : LocalData H K)
    (hs : Spaced ρ r 10) (hr : 1 ≤ r)
    (b : ι → Line) (sb : ∀ i, Supported I₀ (b i))
    (gen : H ≤ Subgroup.closure (Set.range b)) :
    ∃ B : Window r × ι → Line, GeneratorFamily ρ r H b B := by
  classical
  choose B placed using fun a : Window r => fun i : ι =>
    exists_placed (separated_atom hs a) (sb i)
  let A : Window r × ι → Line := fun p => B p.1 p.2
  let Γ := Subgroup.closure (Set.range A)
  have base (a : Window r) : H ≤ realized Γ (locations ρ a) I₀ := by
    apply gen.trans
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    have hin : A (a, i) ∈ Γ := Subgroup.subset_closure (Set.mem_range_self (a, i))
    exact ⟨A (a, i), hin, placed a i⟩
  exact ⟨A, Set.finite_range _, placed, base, fun h => finite_window_atom data hs hr base h,
    fun h => finite_window data hs hr base h⟩
theorem finite_generators [Finite ι] (data : LocalData H K) (hρ : QuasiPeriodic ρ)
    (b : ι → Line) (sb : ∀ i, Supported I₀ (b i))
    (gen : H ≤ Subgroup.closure (Set.range b)) :
    ∃ r : ℕ, 1 ≤ r ∧ Spaced ρ r 10 ∧
      ∃ B : Window r × ι → Line, GeneratorFamily ρ r H b B := by
  obtain ⟨r, hr, _, hs⟩ := basic_partition hρ 10
  exact ⟨r, hr, hs, generators_for_partition data hs hr b sb gen⟩
variable {b : ι → Line} {B : Window r × ι → Line}
theorem GeneratorFamily.rule (fam : GeneratorFamily ρ r H b B)
    (h : Derivable r a P) : H ≤ realized (Subgroup.closure (Set.range B)) (selected ρ P) I₀ := by
  obtain ⟨n, hn⟩ := h.depends
  have hw : WindowRule ρ n (selected ρ P) := fun p q => hn ρ ρ (doubled p) (doubled q)
  have he : locations ρ a ∩ selected ρ P = selected ρ P :=
    inter_eq_self_of_subset_right (fun p => h.subset ρ (doubled p))
  have hsub := fam.atom hw a
  rwa [he] at hsub
theorem GeneratorFamily.anchor {Q : ℤ → Prop} {s : ℕ} (fam : GeneratorFamily ρ r H b B)
    (hQ : Cuts ρ Q s) (hr : 1 ≤ r) (a : Window r) (d : ℤ) (A : Window n → Prop) :
    H ≤ realized (Subgroup.closure (Set.range B))
      (locations ρ a ∩ {p | Parent ρ Q ((doubled p).slide d) d ∧
        A (word ρ n ((doubled p).slide d))}) I₀ := by
  obtain ⟨T, ht, he⟩ := anchor_selector hQ hr a d A
  have e : selected ρ T = locations ρ a ∩ {p | Parent ρ Q ((doubled p).slide d) d ∧
      A (word ρ n ((doubled p).slide d))} := Set.ext fun p => he (doubled p)
  rw [← e]
  exact fam.rule ht
end
end K2179.LocalRules
end

-- K2179.Rotations
section
namespace K2179.Rotations
open K2179.Insert
abbrev Perm := Equiv.Perm X
theorem split_bit (x : X) : ∃ a y, x = cons a y := ⟨x 0, tail x, (eta x).symm⟩
theorem shift_zero_zero (x : X) : S (cons false (cons false x)) = cons false x := rfl
theorem shift_zero_one (x : X) : S (cons false (cons true x)) = cons true (cons false x) :=
  rfl
theorem shift_one (x : X) : S (cons true x) = cons true (cons true x) := rfl
def extend (f : X → X) (x : X) : X :=
  if x 0 then cons true (f (tail x)) else x
theorem extend_zero (f : X → X) (x : X) : extend f (cons false x) = cons false x := rfl
theorem extend_one (f : X → X) (x : X) : extend f (cons true x) = cons true (f x) := rfl
theorem extend_left (g : Perm) : Function.LeftInverse (extend g.symm) (extend g) := by
  intro x
  obtain ⟨a, x, rfl⟩ := split_bit x
  cases a
  · rfl
  · rw [extend_one, extend_one, g.symm_apply_apply]
def right : Perm →* Perm where
  toFun g := ⟨extend g, extend g.symm, extend_left g, extend_left g.symm⟩
  map_one' := by
    apply Equiv.ext
    intro x
    obtain ⟨a, x, rfl⟩ := split_bit x
    cases a <;> rfl
  map_mul' := by
    intro g h
    apply Equiv.ext
    intro x
    obtain ⟨a, x, rfl⟩ := split_bit x
    cases a <;> rfl
theorem right_zero (g : Perm) (x : X) : right g (cons false x) = cons false x := rfl
theorem right_one (g : Perm) (x : X) : right g (cons true x) = cons true (g x) := rfl
theorem right_box (g : Perm) : OnBox (right g) (put [true]) g := by
  refine ⟨right_one g, ?_⟩
  intro x hx
  obtain ⟨a, x, rfl⟩ := split_bit x
  cases a
  · rfl
  · exact (hx ⟨x, rfl⟩).elim
theorem right_right (g : Perm) : right (right g) = S * right g * S⁻¹ := by
  apply Equiv.ext
  intro y
  obtain ⟨x, rfl⟩ := S.surjective y
  change right (right g) (S x) = S (right g (S.symm (S x)))
  rw [S.symm_apply_apply]
  obtain ⟨a, x, rfl⟩ := split_bit x
  cases a with
  | false =>
    obtain ⟨b, y, rfl⟩ := split_bit x
    cases b <;> rfl
  | true => rfl
def F : Subgroup Perm := Subgroup.closure ({S, right S} : Set Perm)
theorem shift_mem : S ∈ F := by
  unfold F
  exact Subgroup.subset_closure (by simp)
theorem right_shift_mem : right S ∈ F := by
  unfold F
  exact Subgroup.subset_closure (by simp)
theorem right_mem {g : Perm} (hg : g ∈ F) : right g ∈ F := by
  have h : F ≤ F.comap right := by
    change Subgroup.closure ({S, right S} : Set Perm) ≤ F.comap right
    rw [Subgroup.closure_le]
    intro f hf
    change right f ∈ F
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact right_shift_mem
    · rw [right_right]
      exact F.mul_mem (F.mul_mem shift_mem right_shift_mem) (F.inv_mem shift_mem)
  exact h hg
inductive Tree where
  | leaf
  | node (left right : Tree)
namespace Tree
def leaves : Tree → List Word
  | leaf => [[]]
  | node a b => a.leaves.map (List.cons false) ++ b.leaves.map (List.cons true)
theorem leaves_node (a b : Tree) :
    (node a b).leaves.length = a.leaves.length + b.leaves.length := by
  simp only [leaves, List.length_append, List.length_map]
theorem leaves_pos (t : Tree) : 0 < t.leaves.length := by
  induction t with
  | leaf => exact Nat.zero_lt_succ _
  | node a b ha hb => rw [leaves_node]; omega
theorem cover (t : Tree) (x : X) : ∃ w ∈ t.leaves, ∃ y, x = put w y := by
  induction t generalizing x with
  | leaf => exact ⟨[], by simp [leaves], x, rfl⟩
  | node a b ha hb =>
    obtain ⟨c, z, rfl⟩ := split_bit x
    rw [leaves]
    cases c with
    | false =>
      obtain ⟨w, hw, y, rfl⟩ := ha z
      exact ⟨false :: w, List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨w, hw, rfl⟩)), y, rfl⟩
    | true =>
      obtain ⟨w, hw, y, rfl⟩ := hb z
      exact ⟨true :: w, List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨w, hw, rfl⟩)), y, rfl⟩
def spine : ℕ → Tree → Tree
  | 0, t => t
  | n+1, t => node leaf (spine n t)
theorem spine_add (m n : ℕ) (t : Tree) :
    spine (m+n) t = spine m (spine n t) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add, spine, spine, ih]
def comb (n : ℕ) : Tree := spine (n-1) leaf
end Tree
open K2179.Rotations.Tree
def Matches (g : Perm) (t u : Tree) : Prop :=
  ∀ x : X, t.leaves.map (fun w => g (put w x)) = u.leaves.map (fun w => put w x)
theorem Matches.at_leaf {g : Perm} {t u : Tree} (h : Matches g t u)
    (k : ℕ) (ht : k < t.leaves.length) (hu : k < u.leaves.length) (x : X) :
    g (put t.leaves[k] x) = put u.leaves[k] x := by
  have he := congrArg (fun l : List X => l[k]?) (h x)
  simpa only [List.getElem?_map, List.getElem?_eq_getElem ht, List.getElem?_eq_getElem hu,
    Option.map_some, Option.some.injEq] using he
theorem Matches.unique {g h : Perm} {t u : Tree} (hg : Matches g t u) (hh : Matches h t u) :
    g = h := by
  apply Equiv.ext
  intro x
  obtain ⟨w, hw, z, rfl⟩ := t.cover x
  exact List.map_eq_map_iff.mp ((hg z).trans (hh z).symm) w hw
theorem Matches.trans {g h : Perm} {t u v : Tree} (hg : Matches g t u) (hh : Matches h u v) :
    Matches (h * g) t v := by
  intro x
  have e := congrArg (List.map (fun y => h y)) (hg x)
  simp only [List.map_map, Function.comp_def] at e
  exact e.trans (hh x)
theorem Matches.symm {g : Perm} {t u : Tree} (hg : Matches g t u) :
    Matches g.symm u t := by
  intro x
  have e := congrArg (List.map (fun y => g.symm y)) (hg x).symm
  simpa only [List.map_map, Function.comp_def, g.symm_apply_apply] using e
theorem Matches.right_child {g : Perm} {t u : Tree} (hg : Matches g t u) :
    Matches (right g) (node leaf t) (node leaf u) := by
  intro x
  have e := congrArg (List.map (cons true)) (hg x)
  simpa only [leaves, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.map_map, Function.comp_def, put, right_zero, right_one] using
    congrArg (List.cons (cons false x)) e
theorem rotation (a b c : Tree) : Matches S (node (node a b) c) (node a (node b c)) := by
  intro x
  simp only [leaves, List.map_append, List.map_map, Function.comp_def, put,
    shift_zero_zero, shift_zero_one, shift_one, List.append_assoc]
def Moves (t u : Tree) : Prop := ∃ g ∈ F, Matches g t u
theorem Moves.refl (t : Tree) : Moves t t := ⟨1, F.one_mem, fun _ => rfl⟩
theorem Moves.symm {t u : Tree} (h : Moves t u) : Moves u t := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨g.symm, F.inv_mem hg, he.symm⟩
theorem Moves.trans {t u v : Tree} (h : Moves t u) (k : Moves u v) : Moves t v := by
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨f, hf, hq⟩ := k
  exact ⟨f * g, F.mul_mem hf hg, he.trans hq⟩
theorem Moves.spine {t u : Tree} (h : Moves t u) (n : ℕ) :
    Moves (Tree.spine n t) (Tree.spine n u) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨g, hg, he⟩ := ih
    exact ⟨right g, right_mem hg, he.right_child⟩
theorem swing (a b : Tree) : Moves (node a b) (spine a.leaves.length b) := by
  induction a generalizing b with
  | leaf => exact Moves.refl _
  | node l r hl hr =>
    have step : Moves (node (node l r) b) (node l (node r b)) :=
      ⟨S, shift_mem, rotation l r b⟩
    rw [leaves_node, spine_add]
    exact (step.trans (hl (node r b))).trans ((hr b).spine l.leaves.length)
theorem normalize (t : Tree) : Moves t (comb t.leaves.length) := by
  induction t with
  | leaf => exact Moves.refl _
  | node a b _ hb =>
    have h := b.leaves_pos
    have eq : (node a b).leaves.length - 1 = a.leaves.length + (b.leaves.length - 1) := by
      rw [leaves_node]
      omega
    rw [comb, eq, spine_add]
    exact (swing a b).trans (hb.spine a.leaves.length)
theorem all_pairs (t u : Tree) (h : t.leaves.length = u.leaves.length) : Moves t u := by
  have ht := normalize t
  rw [h] at ht
  exact ht.trans (normalize u).symm
theorem realize (t u : Tree) (h : t.leaves.length = u.leaves.length) :
    ∃ g ∈ F, ∀ (k : ℕ) (ht : k < t.leaves.length) (hu : k < u.leaves.length) (x : X),
      g (put t.leaves[k] x) = put u.leaves[k] x := by
  obtain ⟨g, hg, he⟩ := all_pairs t u h
  exact ⟨g, hg, he.at_leaf⟩
theorem mem_of_matches {g : Perm} {t u : Tree} (h : Matches g t u) : g ∈ F := by
  have eq := congrArg List.length (h (fun _ => false))
  simp only [List.length_map] at eq
  obtain ⟨f, hf, he⟩ := all_pairs t u eq
  rwa [h.unique he]
def extendLeft (f : X → X) (x : X) : X :=
  if x 0 then x else cons false (f (tail x))
theorem extendLeft_zero (f : X → X) (x : X) :
    extendLeft f (cons false x) = cons false (f x) := rfl
theorem extendLeft_inv (g : Perm) :
    Function.LeftInverse (extendLeft g.symm) (extendLeft g) := by
  intro x
  obtain ⟨a, x, rfl⟩ := split_bit x
  cases a
  · rw [extendLeft_zero, extendLeft_zero, g.symm_apply_apply]
  · rfl
def left : Perm →* Perm where
  toFun g := ⟨extendLeft g, extendLeft g.symm, extendLeft_inv g, extendLeft_inv g.symm⟩
  map_one' := by
    apply Equiv.ext
    intro x
    obtain ⟨a, x, rfl⟩ := split_bit x
    cases a <;> rfl
  map_mul' := by
    intro g h
    apply Equiv.ext
    intro x
    obtain ⟨a, x, rfl⟩ := split_bit x
    cases a <;> rfl
theorem left_zero (g : Perm) (x : X) : left g (cons false x) = cons false (g x) := rfl
theorem left_one (g : Perm) (x : X) : left g (cons true x) = cons true x := rfl
theorem left_box (g : Perm) : OnBox (left g) (put [false]) g := by
  refine ⟨left_zero g, ?_⟩
  intro x hx
  obtain ⟨a, x, rfl⟩ := split_bit x
  cases a
  · exact (hx ⟨x, rfl⟩).elim
  · rfl
theorem Matches.left_child {g : Perm} {t u : Tree} (hg : Matches g t u) :
    Matches (left g) (node t leaf) (node u leaf) := by
  intro x
  have e := congrArg (List.map (cons false)) (hg x)
  simpa only [leaves, List.map_append, List.map_cons, List.map_nil, List.map_map,
    Function.comp_def, put, left_zero, left_one] using
    congrArg (fun l => l ++ [cons true x]) e
theorem left_mem {g : Perm} (hg : g ∈ F) : left g ∈ F := by
  have h : F ≤ F.comap left := by
    change Subgroup.closure ({S, right S} : Set Perm) ≤ F.comap left
    rw [Subgroup.closure_le]
    intro f hf
    change left f ∈ F
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact mem_of_matches (rotation leaf leaf leaf).left_child
    · exact mem_of_matches (rotation leaf leaf leaf).right_child.left_child
  exact h hg
def copy : Word → Perm →* Perm
  | [] => MonoidHom.id _
  | false :: u => left.comp (copy u)
  | true :: u => right.comp (copy u)
theorem copy_append (u v : Word) (g : Perm) :
    copy (u ++ v) g = copy u (copy v g) := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    cases b <;> simp only [List.cons_append, copy, MonoidHom.comp_apply, ih]
theorem copy_box (u : Word) (g : Perm) : OnBox (copy u g) (put u) g := by
  induction u with
  | nil => exact ⟨fun _ => rfl, fun x hx => (hx ⟨x, rfl⟩).elim⟩
  | cons a u ih =>
    cases a
    · exact (left_box (copy u g)).comp ih
    · exact (right_box (copy u g)).comp ih
theorem copy_mem (u : Word) {g : Perm} (hg : g ∈ F) : copy u g ∈ F := by
  induction u with
  | nil => exact hg
  | cons a u ih =>
    cases a
    · exact left_mem ih
    · exact right_mem ih
theorem box_unique {g h f : Perm} {i : X → X} (hg : OnBox g i f) (hh : OnBox h i f) :
    g = h := by
  classical
  apply Equiv.ext
  intro x
  by_cases h : ∃ y, x = i y
  · obtain ⟨y, rfl⟩ := h
    rw [hg.1, hh.1]
  · rw [hg.2 _ h, hh.2 _ h]
theorem copy_conjugate {u v : Word} {g : Perm} (h : ∀ x, g (put u x) = put v x) (f : Perm) :
    g * copy u f * g⁻¹ = copy v f := by
  have e : g ∘ put u = put v := funext h
  have a := (copy_box u f).conjugate g
  rw [e] at a
  exact box_unique a (copy_box v f)
def Interior (w : Word) : Prop := false ∈ w ∧ true ∈ w
theorem Interior.append {u : Word} (h : Interior u) (v : Word) : Interior (u ++ v) :=
  ⟨List.mem_append.mpr (Or.inl h.1), List.mem_append.mpr (Or.inl h.2)⟩
def Sends (u v : Word) : Prop := ∃ g ∈ F, ∀ x, g (put u x) = put v x
theorem Sends.refl (u : Word) : Sends u u := ⟨1, F.one_mem, fun _ => rfl⟩
theorem Sends.symm {u v : Word} (h : Sends u v) : Sends v u := by
  obtain ⟨g, hg, he⟩ := h
  refine ⟨g.symm, F.inv_mem hg, fun x => ?_⟩
  rw [← he, g.symm_apply_apply]
theorem Sends.trans {u v w : Word} (h : Sends u v) (k : Sends v w) : Sends u w := by
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨f, hf, hq⟩ := k
  exact ⟨f * g, F.mul_mem hf hg, fun x => (congrArg f (he x)).trans (hq x)⟩
theorem Sends.append {u v : Word} (h : Sends u v) (w : Word) : Sends (u ++ w) (v ++ w) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨g, hg, fun x => by rw [put_append, he, put_append]⟩
theorem Sends.child {u v : Word} (h : Sends u v) (b : Bool) : Sends (b :: u) (b :: v) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨copy [b] g, copy_mem _ hg, fun x =>
    ((copy_box [b] g).1 (put u x)).trans (congrArg (put [b]) (he x))⟩
theorem doubled (a : Bool) : Sends [a, a] [a] := by
  cases a
  · exact ⟨S, shift_mem, shift_zero_zero⟩
  · exact Sends.symm ⟨S, shift_mem, shift_one⟩
theorem middle : Sends [false, true] [true, false] := ⟨S, shift_mem, shift_zero_one⟩
theorem shorten_middle (w : Word) : Sends ([false, true] ++ w) [false, true] := by
  induction w with
  | nil => exact Sends.refl _
  | cons b w ih =>
    have h : Sends [false, true, b] [false, true] := by
      cases b
      · exact ((middle.append [false]).trans ((doubled false).child true)).trans middle.symm
      · exact (doubled true).child false
    exact (h.append w).trans ih
theorem shorten_aux (w : Word) (b : Bool) (h : (!b) ∈ w) :
    Sends (b :: w) [false, true] := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    by_cases he : a = b
    · subst a
      have ht : (!b) ∈ w := by cases b <;> simpa using h
      exact ((doubled b).append w).trans (ih ht)
    · cases b <;> cases a
      · contradiction
      · exact shorten_middle w
      · exact (middle.symm.append w).trans (shorten_middle w)
      · contradiction
theorem shorten {u : Word} (h : Interior u) : Sends u [false, true] := by
  cases u with
  | nil => exact (List.not_mem_nil h.1).elim
  | cons a u =>
    apply shorten_aux
    cases a
    · simpa using h.2
    · simpa using h.1
theorem transitive {u v : Word} (hu : Interior u) (hv : Interior v) : Sends u v :=
  (shorten hu).trans (shorten hv).symm
theorem conjugate_interior {u v : Word} (hu : Interior u) (hv : Interior v) (f : Perm) :
    ∃ g ∈ F, copy v f = g * copy u f * g⁻¹ := by
  obtain ⟨g, hg, he⟩ := transitive hu hv
  exact ⟨g, hg, (copy_conjugate he f).symm⟩
theorem pentagon : S * S = right S * S * left S := by
  apply Equiv.ext
  intro x
  obtain ⟨a, x, rfl⟩ := split_bit x
  obtain ⟨b, x, rfl⟩ := split_bit x
  obtain ⟨c, x, rfl⟩ := split_bit x
  cases a <;> cases b <;> cases c <;> rfl
open scoped commutatorElement
theorem pentagon_commutator {G : Type*} [Group G] {H : Subgroup G} {x y z : G}
    (hx : x ∈ H) (hy : ∃ a ∈ H, y = a * x * a⁻¹) (hz : ∃ b ∈ H, z = b * x * b⁻¹)
    (hp : x * x = y * x * z) : x ∈ ⁅H, H⁆ := by
  obtain ⟨a, ha, he⟩ := hy
  obtain ⟨b, hb, hf⟩ := hz
  let D := ⁅H, H⁆
  have h₁ : y * x⁻¹ ∈ D := by
    rw [he]
    exact Subgroup.commutator_mem_commutator ha hx
  have h₂ : x * z * x⁻¹ * x⁻¹ ∈ D := by
    have e : x * z * x⁻¹ * x⁻¹ = ⁅x * b, x⁆ := by
      rw [hf, commutatorElement_def]
      group
    rw [e]
    exact Subgroup.commutator_mem_commutator (H.mul_mem hx hb) hx
  have e : y * x⁻¹ * x * (x * z * x⁻¹ * x⁻¹) = 1 := by
    calc
      _ = y * x * z * x⁻¹ * x⁻¹ := by group
      _ = 1 := by rw [← hp]; group
  have hm : y * x⁻¹ * x * (x * z * x⁻¹ * x⁻¹) ∈ D := by
    rw [e]
    exact D.one_mem
  exact (D.mul_mem_cancel_left h₁).mp ((D.mul_mem_cancel_right h₂).mp hm)
theorem copy_pentagon (u : Word) :
    copy u S * copy u S = copy (u ++ [true]) S * copy u S * copy (u ++ [false]) S := by
  have e := congrArg (fun f => copy u f) pentagon
  simp only [map_mul] at e
  rw [copy_append, copy_append]
  exact e
theorem interior_rotation {u : Word} (hu : Interior u) : copy u S ∈ ⁅F, F⁆ :=
  pentagon_commutator (copy_mem u shift_mem)
    (conjugate_interior hu (hu.append [true]) S)
    (conjugate_interior hu (hu.append [false]) S) (copy_pentagon u)
theorem interior_copy {u : Word} (hu : Interior u) {g : Perm} (hg : g ∈ F) :
    copy u g ∈ ⁅F, F⁆ := by
  have h : F ≤ (⁅F, F⁆ : Subgroup Perm).comap (copy u) := by
    change Subgroup.closure ({S, right S} : Set Perm) ≤ _
    rw [Subgroup.closure_le]
    intro f hf
    change copy u f ∈ ⁅F, F⁆
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact interior_rotation hu
    · have e := interior_rotation (hu.append [true])
      rw [copy_append] at e
      exact e
  exact h hg
end K2179.Rotations
end

-- K2179.Perfect
section
namespace K2179.Perfect
open K2179.Insert K2179.Rotations K2179.Rotations.Tree
def Before (u v : Word) : Prop := ∀ x y, Earlier (put u x) (put v y)
def Covers (l : List Word) : Prop := ∀ x, ∃ w ∈ l, ∃ y, x = put w y
theorem Covers.pos {l : List Word} (hc : Covers l) : 0 < l.length := by
  obtain ⟨w, hw, _⟩ := hc (fun _ => false)
  exact List.length_pos_of_mem hw
theorem earlier_irrefl (x : X) : ¬Earlier x x := by
  rintro ⟨i, _, hl, hr⟩
  rw [hl] at hr
  contradiction
theorem Before.cons {u v : Word} (b : Bool) : Before (b :: u) (b :: v) ↔ Before u v := by
  unfold Before
  simp only [put, earlier_cons]
  cases b <;> simp
theorem leaves_ordered (t : Tree) : t.leaves.Pairwise Before := by
  induction t with
  | leaf => simp [leaves]
  | node a b ha hb =>
    rw [leaves, List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨ha.imp (fun {_ _} h => (Before.cons false).mpr h),
      hb.imp (fun {_ _} h => (Before.cons true).mpr h), ?_⟩
    intro u hu v hv x y
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hv
    exact (earlier_cons ..).mpr (Or.inl ⟨rfl, rfl⟩)
theorem empty_leaf {l : List Word} (hp : l.Pairwise Before) (he : [] ∈ l) :
    l = [[]] := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem he
  cases s with
  | cons u s =>
    have h : Before u [] :=
      List.rel_of_pairwise_cons hp (List.mem_append.mpr (Or.inr (by simp)))
    exact (earlier_irrefl _ (h (fun _ => false) (put u (fun _ => false)))).elim
  | nil =>
    cases t with
    | nil => rfl
    | cons v t =>
      have h : Before [] v := List.rel_of_pairwise_cons hp (by simp)
      exact (earlier_irrefl _ (h (put v (fun _ => false)) (fun _ => false))).elim
theorem split_ordered {l : List Word} (hp : l.Pairwise Before) (he : [] ∉ l) :
    ∃ a b : List Word, l = a.map (List.cons false) ++ b.map (List.cons true) := by
  induction l with
  | nil => exact ⟨[], [], rfl⟩
  | cons u l ih =>
    obtain ⟨a, b, rfl⟩ := ih hp.of_cons (fun h => he (List.mem_cons_of_mem _ h))
    cases u with
    | nil => exact (he (by simp)).elim
    | cons c u =>
      cases c with
      | false => exact ⟨u :: a, b, rfl⟩
      | true =>
        cases a with
        | nil => exact ⟨[], u :: b, rfl⟩
        | cons v a =>
          have h : Before (true :: u) (false :: v) :=
            List.rel_of_pairwise_cons hp (by simp)
          have e := h (fun _ => false) (fun _ => false)
          simp [put, earlier_cons] at e
theorem covers_split {a b : List Word}
    (hc : Covers (a.map (List.cons false) ++ b.map (List.cons true))) :
    Covers a ∧ Covers b := by
  have h (c : Bool) (x : X) : ∃ w ∈ (if c then b else a), ∃ y, x = put w y := by
    obtain ⟨w, hw, y, he⟩ := hc (cons c x)
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨w, hm, rfl⟩ := List.mem_map.mp h
      have e : c = false := congrFun he 0
      subst c
      exact ⟨w, hm, y, funext fun i => congrFun he (i+1)⟩
    · obtain ⟨w, hm, rfl⟩ := List.mem_map.mp h
      have e : c = true := congrFun he 0
      subst c
      exact ⟨w, hm, y, funext fun i => congrFun he (i+1)⟩
  exact ⟨h false, h true⟩
theorem tree_of_partition {l : List Word} (hp : l.Pairwise Before) (hc : Covers l) :
    ∃ t : Tree, t.leaves = l := by
  have aux (n : ℕ) (l : List Word) (hp : l.Pairwise Before) (hc : Covers l) (hn : l.length ≤ n) :
      ∃ t : Tree, t.leaves = l := by
    induction n generalizing l with
    | zero => exact (Nat.not_lt_of_le hn hc.pos).elim
    | succ n ih =>
      by_cases he : [] ∈ l
      · exact ⟨leaf, (empty_leaf hp he).symm⟩
      obtain ⟨a, b, rfl⟩ := split_ordered hp he
      obtain ⟨ha, hb⟩ := covers_split hc
      have pa := ha.pos
      have pb := hb.pos
      simp only [List.length_append, List.length_map] at hn
      rw [List.pairwise_append, List.pairwise_map, List.pairwise_map] at hp
      obtain ⟨s, hs⟩ := ih a (hp.1.imp fun {_ _} h => (Before.cons false).mp h) ha (by omega)
      obtain ⟨t, ht⟩ := ih b (hp.2.1.imp fun {_ _} h => (Before.cons true).mp h) hb (by omega)
      exact ⟨node s t, by rw [leaves, hs, ht]⟩
  exact aux _ l hp hc le_rfl
def Increasing (g : Perm) : Prop := ∀ x y, Earlier x y → Earlier (g x) (g y)
def Affine (g : Perm) (p : Word) : Prop := ∃ v : Word, ∀ x, g (put p x) = put v x
def FinitePieces (g : Perm) : Prop := ∃ n : ℕ, ∀ p : Word, n ≤ p.length → Affine g p
def full : ℕ → Tree
  | 0 => leaf
  | n+1 => node (full n) (full n)
theorem full_length (n : ℕ) (w : Word) (hw : w ∈ (full n).leaves) : w.length = n := by
  induction n generalizing w with
  | zero =>
    simp only [full, leaves, List.mem_singleton] at hw
    rw [hw]
    rfl
  | succ n ih =>
    rw [full, leaves] at hw
    rcases List.mem_append.mp hw with h | h <;>
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h <;> rw [List.length_cons, ih v hv]
theorem mem_of_pieces {g : Perm} (hi : Increasing g) (hf : FinitePieces g) : g ∈ F := by
  classical
  obtain ⟨n, hn⟩ := hf
  have act (w : Word) (hw : w ∈ (full n).leaves) :
      ∃ v : Word, ∀ x, g (put w x) = put v x := hn w (full_length n w hw).ge
  choose! q hq using act
  have hp : ((full n).leaves.map q).Pairwise Before := by
    apply List.pairwise_map.mpr
    refine (leaves_ordered _).imp_of_mem ?_
    intro a b ha hb hab x y
    rw [← hq a ha, ← hq b hb]
    exact hi _ _ (hab x y)
  have hc : Covers ((full n).leaves.map q) := by
    intro x
    obtain ⟨y, rfl⟩ := g.surjective x
    obtain ⟨w, hw, z, rfl⟩ := (full n).cover y
    exact ⟨q w, List.mem_map.mpr ⟨w, hw, rfl⟩, z, hq w hw z⟩
  obtain ⟨u, he⟩ := tree_of_partition hp hc
  apply mem_of_matches (t := full n) (u := u)
  intro x
  rw [he, List.map_map]
  exact List.map_eq_map_iff.mpr fun w hw => hq w hw x
def run (b : Bool) : ℕ → Word
  | 0 => []
  | n+1 => b :: run b n
theorem run_add (b : Bool) (m n : ℕ) : run b (m+n) = run b m ++ run b n := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add, run, run, ih, List.cons_append]
theorem run_length (b : Bool) (n : ℕ) : (run b n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, List.length_cons, ih]
theorem put_run (b : Bool) (m n : ℕ) (x : X) :
    put (run b (m+n)) x = put (run b m) (put (run b n) x) := by
  rw [run_add, put_append]
theorem put_swap (b : Bool) (m n : ℕ) (x : X) :
    put (run b m) (put (run b n) x) = put (run b n) (put (run b m) x) := by
  rw [← put_run, Nat.add_comm, put_run]
def Germ (g : Perm) (b : Bool) : Prop := ∃ m n, ∀ x, g (put (run b m) x) = put (run b n) x
structure Good (g : Perm) : Prop where
  pieces : FinitePieces g
  inc : Increasing g
  germ : ∀ b, Germ g b
theorem Good.mul {g f : Perm} (hg : Good g) (hf : Good f) : Good (g * f) := by
  refine ⟨?_, fun x y h => hg.inc _ _ (hf.inc x y h), ?_⟩
  · obtain ⟨m, hm⟩ := hf.pieces
    obtain ⟨n, hn⟩ := hg.pieces
    refine ⟨m+n, fun p hp => ?_⟩
    obtain ⟨v, hv⟩ := hm (p.take m) (by simp only [List.length_take]; omega)
    obtain ⟨w, hw⟩ := hn (v ++ p.drop m) (by
      rw [List.length_append, List.length_drop]
      omega)
    refine ⟨w, fun x => ?_⟩
    change g (f (put p x)) = _
    rw [← List.take_append_drop m p, put_append, hv, ← put_append, hw]
  · intro b
    obtain ⟨i, j, hij⟩ := hf.germ b
    obtain ⟨k, l, hkl⟩ := hg.germ b
    refine ⟨i+k, l+j, fun x => ?_⟩
    change g (f (put (run b (i+k)) x)) = _
    rw [put_run, hij, put_swap, hkl, put_run]
theorem Good.right_child {g : Perm} (hg : Good g) : Good (right g) := by
  constructor
  · obtain ⟨n, hn⟩ := hg.pieces
    refine ⟨n+1, ?_⟩
    rintro (_ | ⟨_ | _, p⟩) hp
    · simp at hp
    · exact ⟨false :: p, fun _ => rfl⟩
    · obtain ⟨v, hv⟩ := hn p (Nat.le_of_succ_le_succ hp)
      exact ⟨true :: v, fun x => by rw [put, right_one, hv, put]⟩
  · intro x y h
    obtain ⟨a, u, rfl⟩ := split_bit x
    obtain ⟨b, v, rfl⟩ := split_bit y
    cases a <;> cases b <;> simp [right_zero, right_one, earlier_cons] at h ⊢
    · exact h
    · exact hg.inc _ _ h
  · rintro (_ | _)
    · exact ⟨1, 1, fun _ => rfl⟩
    · obtain ⟨i, j, h⟩ := hg.germ true
      exact ⟨i+1, j+1, fun x => congrArg (cons true) (h x)⟩
theorem pieces_two {g : Perm} (h : ∀ a b, Affine g [a, b]) : FinitePieces g := by
  refine ⟨2, ?_⟩
  rintro (_ | ⟨a, _ | ⟨b, w⟩⟩) hp
  · simp at hp
  · simp at hp
  · obtain ⟨v, hv⟩ := h a b
    exact ⟨v ++ w, fun x => (hv (put w x)).trans (put_append _ _ _).symm⟩
theorem good_S : Good S := by
  refine ⟨pieces_two ?_, binaryShift_valid.inc false, ?_⟩
  · rintro (_ | _) (_ | _)
    · exact ⟨[false], fun _ => rfl⟩
    · exact ⟨[true, false], fun _ => rfl⟩
    · exact ⟨[true, true, false], fun _ => rfl⟩
    · exact ⟨[true, true, true], fun _ => rfl⟩
  · rintro (_ | _)
    · exact ⟨2, 1, fun _ => rfl⟩
    · exact ⟨1, 2, fun _ => rfl⟩
theorem good_S_inv : Good S.symm := by
  refine ⟨pieces_two ?_, binaryShift_valid.inc true, ?_⟩
  · rintro (_ | _) (_ | _)
    · exact ⟨[false, false, false], fun _ => rfl⟩
    · exact ⟨[false, false, true], fun _ => rfl⟩
    · exact ⟨[false, true], fun _ => rfl⟩
    · exact ⟨[true], fun _ => rfl⟩
  · rintro (_ | _)
    · exact ⟨1, 2, fun _ => rfl⟩
    · exact ⟨2, 1, fun _ => rfl⟩
theorem good_one : Good 1 :=
  ⟨⟨0, fun p _ => ⟨p, fun _ => rfl⟩⟩, fun _ _ h => h, fun _ => ⟨0, 0, fun _ => rfl⟩⟩
def regular : Subgroup Perm where
  carrier := {g | Good g ∧ Good g.symm}
  one_mem' := ⟨good_one, good_one⟩
  mul_mem' := fun {_ _} hg hf => ⟨hg.1.mul hf.1, hf.2.mul hg.2⟩
  inv_mem' := fun {_} hg => ⟨hg.2, hg.1⟩
theorem good {g : Perm} (hg : g ∈ F) : Good g := by
  have h : F ≤ regular := by
    unfold F
    rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨good_S, good_S_inv⟩, ⟨good_S.right_child, good_S_inv.right_child⟩⟩
  exact (h hg).1
theorem mem_iff {g : Perm} : g ∈ F ↔ Increasing g ∧ FinitePieces g :=
  ⟨fun hg => ⟨(good hg).inc, (good hg).pieces⟩, fun h => mem_of_pieces h.1 h.2⟩
theorem remove_prefix {w v : Word} {f : X → X} (h : ∀ x, put w x = put v (f x)) :
    ∃ r : Word, ∀ x, f x = put r x := by
  have h' : ∃ r, w = v ++ r := by
    rcases comparable (h (fun _ => false)) with a | ⟨r, hr⟩
    · exact a
    · cases r with
      | nil => exact ⟨[], by simpa using hr.symm⟩
      | cons a r =>
        have he := h (fun _ => !a)
        rw [hr, put_append] at he
        have bad : (!a) = a := congrFun (put_inj w he) 0
        cases a <;> cases bad
  obtain ⟨r, rfl⟩ := h'
  exact ⟨r, fun x => put_inj v ((h x).symm.trans (put_append _ _ x))⟩
theorem restrict_mem {g f : Perm} {u v : Word} (hg : g ∈ F)
    (he : ∀ x, g (put u x) = put v (f x)) : f ∈ F := by
  apply mem_of_pieces
  · intro x y h
    have e := (good hg).inc _ _ ((earlier_put u x y).mpr h)
    rw [he, he, earlier_put] at e
    exact e
  · obtain ⟨n, hn⟩ := (good hg).pieces
    refine ⟨n, fun p hp => ?_⟩
    obtain ⟨w, hw⟩ := hn (u ++ p) (by rw [List.length_append]; omega)
    apply remove_prefix (w := w) (v := v) (f := fun x => f (put p x))
    intro x
    rw [← hw, put_append, he]
def Supported (g : Perm) (u : Word) : Prop := ∀ x, (¬ ∃ y, x = put u y) → g x = x
theorem Supported.inv {g : Perm} {u : Word} (h : Supported g u) : Supported g.symm u := by
  intro x hx
  exact g.injective ((g.apply_symm_apply _).trans (h x hx).symm)
theorem Supported.inside {g : Perm} {u : Word} (h : Supported g u) (x : X) :
    ∃ y, g (put u x) = put u y := by
  by_contra hn
  exact hn ⟨x, g.injective (h _ hn)⟩
theorem restriction {g : Perm} {u : Word} (hg : g ∈ F) (ho : Supported g u) :
    ∃ f ∈ F, g = copy u f := by
  choose f hf using ho.inside
  choose j hj using ho.inv.inside
  have hfj (x : X) : j (f x) = x := by
    apply put_inj u
    rw [← hj, ← hf, g.symm_apply_apply]
  have hjf (x : X) : f (j x) = x := by
    apply put_inj u
    rw [← hf, ← hj, g.apply_symm_apply]
  let k : Perm := ⟨f, j, hfj, hjf⟩
  exact ⟨k, restrict_mem (f := k) hg hf, box_unique ⟨hf, ho⟩ (copy_box u k)⟩
def Fixes (g : Perm) (b : Bool) (n : ℕ) : Prop := ∀ x, g (put (run b n) x) = put (run b n) x
theorem Fixes.mono {g : Perm} {b : Bool} {n m : ℕ} (h : Fixes g b n) (e : n ≤ m) :
    Fixes g b m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le e
  intro x
  rw [put_run]
  exact h _
def E : Subgroup Perm where
  carrier := {g | g ∈ F ∧ ∀ b, ∃ n, Fixes g b n}
  one_mem' := ⟨F.one_mem, fun _ => ⟨0, fun _ => rfl⟩⟩
  mul_mem' := by
    intro g h hg hh
    refine ⟨F.mul_mem hg.1 hh.1, fun b => ?_⟩
    obtain ⟨m, hm⟩ := hg.2 b
    obtain ⟨n, hn⟩ := hh.2 b
    refine ⟨max m n, fun x => ?_⟩
    change g (h (put (run b (max m n)) x)) = _
    rw [hn.mono (le_max_right m n) x, hm.mono (le_max_left m n) x]
  inv_mem' := by
    intro g hg
    refine ⟨F.inv_mem hg.1, fun b => ?_⟩
    obtain ⟨n, hn⟩ := hg.2 b
    exact ⟨n, fun x => g.injective ((g.apply_symm_apply _).trans (hn x).symm)⟩
theorem E_le : E ≤ F := fun _ hg => hg.1
theorem mixed_disjoint {u : Word} (hu : Interior u) (b : Bool) (k : ℕ)
    (hk : u.length ≤ k) (x y : X) : put u x ≠ put (run b k) y := by
  have hm : (!b) ∈ u := by cases b; exact hu.2; exact hu.1
  have no (n : ℕ) : (!b) ∉ run b n := by
    induction n with
    | zero => simp [run]
    | succ n ih => cases b <;> simp [run] <;> exact ih
  intro e
  rcases comparable e with ⟨r, hr⟩ | ⟨r, hr⟩
  · have len := congrArg List.length hr
    rw [List.length_append, run_length] at len
    have er : r = [] := List.length_eq_zero_iff.mp (by omega)
    rw [er, List.append_nil] at hr
    rw [hr] at hm
    exact no _ hm
  · apply no k
    rw [hr]
    exact List.mem_append.mpr (Or.inl hm)
theorem copy_E {u : Word} (hu : Interior u) {g : Perm} (hg : g ∈ F) : copy u g ∈ E := by
  refine ⟨copy_mem u hg, fun b => ⟨u.length, fun x => ?_⟩⟩
  apply (copy_box u g).2
  rintro ⟨y, he⟩
  exact mixed_disjoint hu b _ le_rfl _ _ he.symm
theorem run_single (b : Bool) (n : ℕ) : Sends (run b (n+1)) [b] := by
  induction n with
  | zero => exact Sends.refl _
  | succ n ih => exact (ih.child b).trans (doubled b)
theorem run_chart (b : Bool) (m n : ℕ) : Sends (run b (m+1)) (run b (n+1)) :=
  (run_single b m).trans (run_single b n).symm
def Away (b : Bool) (n : ℕ) (x : X) : Prop := ¬ ∃ y, x = put (run b n) y
theorem opposite (b : Bool) (k n : ℕ) (x : X) :
    Away (!b) (k+1) (put (run b (n+1)) x) := by
  rintro ⟨y, h⟩
  have e : b = !b := congrFun h 0
  cases b <;> cases e
theorem correct {g : Perm} (hg : g ∈ F) (b : Bool) (k : ℕ) :
    ∃ h ∈ F, (∃ n, Fixes h b n) ∧ ∀ x, Away b (k+1) x → h x = g x := by
  obtain ⟨m, n, he⟩ := (good hg).germ b
  obtain ⟨f, hf, ha⟩ := run_chart b n m
  let c := run b (k+1)
  refine ⟨g * copy c f, F.mul_mem hg (copy_mem _ hf), ⟨k+1+(n+1), ?_⟩, ?_⟩
  · intro x
    change g (copy c f (put (run b (k+1+(n+1))) x)) = _
    rw [put_run]
    change g (copy c f (put c (put (run b (n+1)) x))) = put c (put (run b (n+1)) x)
    rw [(copy_box c f).1, ha]
    unfold c
    rw [← put_run, ← put_run, show k+1+(m+1) = m+(k+2) by omega,
      show k+1+(n+1) = n+(k+2) by omega, put_run b m (k+2), he, put_run b n (k+2)]
  · intro x hx
    exact congrArg g ((copy_box c f).2 x hx)
theorem adjust {g : Perm} (hg : g ∈ F) (k : ℕ) :
    ∃ h ∈ E, ∀ x, Away false (k+1) x → Away true (k+1) x → h x = g x := by
  obtain ⟨f, hf, ⟨n, hn⟩, hfg⟩ := correct hg false k
  obtain ⟨h, hh, ht, hhf⟩ := correct hf true k
  refine ⟨h, ⟨hh, ?_⟩, fun x h₀ h₁ => (hhf x h₁).trans (hfg x h₀)⟩
  rintro (_ | _)
  · refine ⟨n+1, fun x => ?_⟩
    exact (hhf _ (opposite false k n x)).trans (hn.mono (Nat.le_succ n) x)
  · exact ht
theorem transitive_E {u v : Word} (hu : Interior u) (hv : Interior v) :
    ∃ g ∈ E, ∀ x, g (put u x) = put v x := by
  obtain ⟨f, hf, he⟩ := transitive hu hv
  obtain ⟨g, hg, h⟩ := adjust hf u.length
  refine ⟨g, hg, fun x => ?_⟩
  have away (b : Bool) : Away b (u.length+1) (put u x) := by
    rintro ⟨y, hy⟩
    exact mixed_disjoint hu b _ (Nat.le_succ _) x y hy
  exact (h _ (away false) (away true)).trans (he x)
theorem spread (n : ℕ) : ∃ f ∈ F,
    (∀ x, f (put (run false (n+1)) x) = cons false x) ∧
    (∀ m x, f (put (run true (m+1)) x) = put (run true (m+n+1)) x) := by
  induction n with
  | zero => exact ⟨1, F.one_mem, fun _ => rfl, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨f, hf, h₀, h₁⟩ := ih
    refine ⟨f * S, F.mul_mem hf shift_mem, fun x => ?_, fun m x => ?_⟩
    · exact h₀ x
    · rw [show m+(n+1)+1 = (m+1)+n+1 by omega]
      exact h₁ (m+1) x
theorem central (n : ℕ) : ∃ h ∈ F,
    ∀ x, Away false (n+2) x → Away true (n+2) x → ∃ y, h x = put [true, false] y := by
  obtain ⟨f, hf, h₀, h₁⟩ := spread (n+1)
  obtain ⟨g, hg, he⟩ := run_chart true (n+1+n) 0
  let h := right g * f
  have first (x : X) : h (put (run false (n+2)) x) = cons false x := by
    change right g (f (put (run false (n+1+1)) x)) = _
    rw [h₀, right_zero]
  have last (x : X) : h (put (run true (n+2)) x) = cons true (cons true x) := by
    change right g (f (put (run true (n+1+1)) x)) = _
    rw [h₁]
    exact congrArg (cons true) (he x)
  refine ⟨h, F.mul_mem (right_mem hg) hf, fun x hx₀ hx₁ => ?_⟩
  obtain ⟨a, y, hy⟩ := split_bit (h x)
  cases a
  · exact (hx₀ ⟨y, h.injective (hy.trans (first y).symm)⟩).elim
  · obtain ⟨b, z, rfl⟩ := split_bit y
    cases b
    · exact ⟨z, hy⟩
    · exact (hx₁ ⟨z, h.injective (hy.trans (last z).symm)⟩).elim
theorem compress_middle (n : ℕ) {u : Word} (hu : Interior u) :
    ∃ h ∈ E, ∀ x, Away false (n+2) x → Away true (n+2) x → ∃ y, h x = put u y := by
  obtain ⟨f, hf, hc⟩ := central n
  obtain ⟨g, hg, he⟩ := transitive (u := [true, false]) (by simp [Interior]) hu
  obtain ⟨h, hh, ha⟩ := adjust (F.mul_mem hg hf) (n+1)
  refine ⟨h, hh, fun x hx₀ hx₁ => ?_⟩
  obtain ⟨y, hy⟩ := hc x hx₀ hx₁
  exact ⟨y, (ha x hx₀ hx₁).trans ((congrArg g hy).trans (he y))⟩
theorem moving_away {g : Perm} {b : Bool} {n : ℕ} (h : Fixes g b n)
    {x : X} (hx : g x ≠ x) : Away b n x := by
  rintro ⟨y, rfl⟩
  exact hx (h y)
theorem compress {g : Perm} (hg : g ∈ E) {u : Word} (hu : Interior u) :
    ∃ h ∈ E, Supported (h * g * h⁻¹) u := by
  obtain ⟨m, hm⟩ := hg.2 false
  obtain ⟨n, hn⟩ := hg.2 true
  obtain ⟨h, hh, hc⟩ := compress_middle (m+n) hu
  refine ⟨h, hh, fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ := h.surjective x
  have he : g y = y := by
    by_contra hne
    exact hx (hc y (moving_away (hm.mono (by omega)) hne)
      (moving_away (hn.mono (by omega)) hne))
  change h (g (h.symm (h y))) = h y
  rw [h.symm_apply_apply, he]
theorem compress_copy {g : Perm} (hg : g ∈ E) {u : Word} (hu : Interior u) :
    ∃ h ∈ E, ∃ f ∈ F, h * g * h⁻¹ = copy u f := by
  obtain ⟨h, hh, ho⟩ := compress hg hu
  exact ⟨h, hh, restriction (E_le (E.mul_mem (E.mul_mem hh hg) (E.inv_mem hh))) ho⟩
theorem conjugate_E {u v : Word} (hu : Interior u) (hv : Interior v) (f : Perm) :
    ∃ g ∈ E, copy v f = g * copy u f * g⁻¹ := by
  obtain ⟨g, hg, he⟩ := transitive_E hu hv
  exact ⟨g, hg, (copy_conjugate he f).symm⟩
theorem compact_rotation {u : Word} (hu : Interior u) : copy u S ∈ ⁅E, E⁆ :=
  pentagon_commutator (copy_E hu shift_mem)
    (conjugate_E hu (hu.append [true]) S)
    (conjugate_E hu (hu.append [false]) S) (copy_pentagon u)
theorem compact_copy {u : Word} (hu : Interior u) {g : Perm} (hg : g ∈ F) :
    copy u g ∈ ⁅E, E⁆ := by
  have h : F ≤ (⁅E, E⁆ : Subgroup Perm).comap (copy u) := by
    change Subgroup.closure ({S, right S} : Set Perm) ≤ _
    rw [Subgroup.closure_le]
    intro f hf
    change copy u f ∈ ⁅E, E⁆
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact compact_rotation hu
    · have e := compact_rotation (hu.append [true])
      rw [copy_append] at e
      exact e
  exact h hg
theorem perfect : ⁅E, E⁆ = E := by
  apply le_antisymm
  · exact (Subgroup.commutator_le_sup E E).trans (sup_le le_rfl le_rfl)
  · intro g hg
    have hi : Interior [false, true] := by simp [Interior]
    obtain ⟨h, hh, f, hf, he⟩ := compress_copy hg hi
    have hn := Subgroup.normalizer_commutator_ge_left E E hh
    apply (Subgroup.mem_normalizer_iff.mp hn g).mpr
    rw [he]
    exact compact_copy hi hf
theorem perfect_image {G : Type*} [Group G] (φ : Perm →* G) :
    ⁅E.map φ, E.map φ⁆ = E.map φ := by
  rw [← Subgroup.map_commutator, perfect]
end K2179.Perfect
end

-- K2179.Static
section
namespace K2179.Static
open K2179.Insert K2179.Rotations K2179.Split K2179.Localized
open K2179.Recurrence K2179.Selectors K2179.LocalRules
noncomputable section
def j : Line where
  toFun x := 4 * x - 2
  invFun x := (x + 2) / 4
  left_inv x := by ring
  right_inv x := by ring
  map_rel_iff' := by
    intro x y
    change 4 * x - 2 ≤ 4 * y - 2 ↔ x ≤ y
    constructor <;> intro h <;> linarith
theorem j_apply (x : ℝ) : j x = 4 * x - 2 := rfl
theorem j_zero : j 0 = -2 := by rw [j_apply]; norm_num
theorem j_one : j 1 = 2 := by rw [j_apply]; norm_num
theorem increasing : F ≤ orderPerm := fun _ hg => (Perfect.good hg).inc
def realF : F →* Line := (onChart j).comp (Subgroup.inclusion increasing)
theorem realF_injective : Function.Injective realF := by
  intro f g he
  exact Subtype.ext (congrArg (fun p : orderPerm => p.val) (onChart_injective j he))
theorem realF_value (f : F) (x : X) :
    realF f (j (value x)) = j (value (f.val x)) :=
  onChart_value j (Subgroup.inclusion increasing f) x
theorem realF_supp (f : F) : Supported I₀ (realF f) := by
  intro x hx
  change onChart j (Subgroup.inclusion increasing f) x = x
  by_cases h : x ∈ Set.Icc (j 0) (j 1)
  · rcases h.1.eq_or_lt with e | e
    · rw [← e, onChart_lo]
    rcases h.2.eq_or_lt with e' | e'
    · rw [e', onChart_hi]
    · rw [j_zero] at e
      rw [j_one] at e'
      exact (hx ⟨e, e'⟩).elim
  · exact onChart_out _ _ h
def copyF (u : Word) : F →* F where
  toFun f := ⟨copy u f.val, copy_mem u f.property⟩
  map_one' := Subtype.ext (map_one (copy u))
  map_mul' f g := Subtype.ext (map_mul (copy u) f.val g.val)
def incl : Perfect.E →* F := Subgroup.inclusion Perfect.E_le
def realE : Perfect.E →* Line := realF.comp incl
def H : Subgroup Line := realE.range
theorem mem_H (g : Perm) (hg : g ∈ Perfect.E) :
    realF ⟨g, Perfect.E_le hg⟩ ∈ H := ⟨⟨g, hg⟩, rfl⟩
theorem copy_in_H {u : Word} (hu : Interior u) (f : F) : realF (copyF u f) ∈ H :=
  mem_H _ (Perfect.copy_E hu f.property)
def basic : Bool → Line
  | false => realF ⟨S, shift_mem⟩
  | true => realF ⟨right S, right_shift_mem⟩
theorem basic_supp (b : Bool) : Supported I₀ (basic b) := by
  cases b <;> exact realF_supp _
theorem realF_generated (f : F) : realF f ∈ Subgroup.closure (Set.range basic) := by
  let G := Subgroup.closure (Set.range basic)
  have h : F ≤ (G.comap (onChart j)).map orderPerm.subtype := by
    unfold F
    rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    constructor
    · refine ⟨⟨S, increasing shift_mem⟩, ?_, rfl⟩
      exact Subgroup.subset_closure (show basic false ∈ Set.range basic from ⟨false, rfl⟩)
    · refine ⟨⟨right S, increasing right_shift_mem⟩, ?_, rfl⟩
      exact Subgroup.subset_closure (show basic true ∈ Set.range basic from ⟨true, rfl⟩)
  obtain ⟨p, hp, he⟩ := h f.property
  have e : p = Subgroup.inclusion increasing f := Subtype.ext he
  rw [e] at hp
  exact hp
theorem H_generated : H ≤ Subgroup.closure (Set.range basic) := by
  rintro _ ⟨g, rfl⟩
  exact realF_generated (incl g)
def position (u : Word) (x : X) : ℝ := j (value (put u x))
theorem copy_inside (u : Word) (f : F) (x : X) :
    realF (copyF u f) (position u x) = position u (f.val x) := by
  unfold position
  rw [realF_value]
  exact congrArg (fun z => j (value z)) ((copy_box u f.val).1 x)
theorem copy_outside (u : Word) (f : F) {t : ℝ} (ht : ¬ ∃ x, position u x = t) :
    realF (copyF u f) t = t := by
  by_cases h : t ∈ I₀
  · have ht' : j.symm t ∈ Set.Icc (0 : ℝ) 1 := by
      change -2 < t ∧ t < 2 at h
      change 0 ≤ (t + 2) / 4 ∧ (t + 2) / 4 ≤ 1
      constructor <;> linarith [h.1, h.2]
    obtain ⟨x, hx⟩ := value_onto ht'
    have ex : j (value x) = t := by rw [hx, j.apply_symm_apply]
    have hf : (copyF u f).val x = x := by
      apply (copy_box u f.val).2
      rintro ⟨y, rfl⟩
      exact ht ⟨y, ex⟩
    rw [← ex, realF_value, hf]
  · exact realF_supp _ _ h
theorem translate_copy {u v : Word} {k : ℤ}
    (he : ∀ x, position v x + k = position u x) (f : F) :
    Localized.translate k (realF (copyF u f)) = realF (copyF v f) := by
  apply OrderIso.ext
  funext t
  change realF (copyF u f) (t + k) - k = realF (copyF v f) t
  by_cases h : ∃ x, position v x = t
  · obtain ⟨x, rfl⟩ := h
    rw [he, copy_inside, copy_inside, ← he, add_sub_cancel_right]
  · have hn : ¬ ∃ x, position u x = t + k := by
      rintro ⟨x, hx⟩
      exact h ⟨x, add_right_cancel ((he x).trans hx)⟩
    rw [copy_outside _ _ hn, copy_outside _ _ h, add_sub_cancel_right]
def centre : Word := [true, false, false, true, false]
def west : Word := [false, true, false, true, false]
def east : Word := [true, true, false, true, false]
theorem centre_interior : Interior centre := by simp [Interior, centre]
theorem west_interior : Interior west := by simp [Interior, west]
theorem east_interior : Interior east := by simp [Interior, east]
theorem centre_position (x : X) : position centre x = 1 / 4 + value x / 8 := by
  norm_num [position, centre, j_apply, put, value_cons]
  ring
theorem west_position (x : X) : position west x + (↑(1 : ℤ) : ℝ) = position centre x := by
  norm_num [position, west, centre, j_apply, put, value_cons]
  ring
theorem east_position (x : X) : position east x + (↑(-1 : ℤ) : ℝ) = position centre x := by
  norm_num [position, east, centre, j_apply, put, value_cons]
  ring
theorem centre_supp (f : F) : Supported J (realF (copyF centre f)) := by
  intro t ht
  by_cases h : ∃ x, position centre x = t
  · obtain ⟨x, rfl⟩ := h
    rw [copy_inside]
    rw [centre_position] at ht
    have hx := value_bounds x
    rcases hx.1.eq_or_lt with h₀ | h₀
    · have hl : f.val low = low :=
        low_fixed (fromPerm_valid (Subgroup.inclusion increasing f)) false
      rw [eq_low h₀.symm, hl]
    rcases hx.2.eq_or_lt with h₁ | h₁
    · have hh : f.val high = high :=
        high_fixed (fromPerm_valid (Subgroup.inclusion increasing f)) false
      rw [eq_high h₁, hh]
    · exact (ht ⟨by linarith, by linarith⟩).elim
  · exact copy_outside _ _ h
def smallAction : Perfect.E →* Line := realF.comp ((copyF centre).comp incl)
def K : Subgroup Line := smallAction.range
instance K_perfect : Group.IsPerfect K := by
  let _ : Group.IsPerfect Perfect.E := Subgroup.isPerfect_iff.mpr Perfect.perfect
  exact Group.IsPerfect.range smallAction
theorem K_le : K ≤ H := by
  rintro _ ⟨f, rfl⟩
  exact copy_in_H centre_interior (incl f)
theorem K_supp : ∀ g ∈ K, Supported J g := by
  rintro _ ⟨f, rfl⟩
  exact centre_supp (incl f)
theorem K_moves (k : ℤ) (hk : k.natAbs ≤ 1) : ∀ g ∈ K, Localized.translate k g ∈ H := by
  rintro _ ⟨f, rfl⟩
  change Localized.translate k (realF (copyF centre (incl f))) ∈ H
  rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with rfl | rfl | rfl
  · rw [translate_copy east_position]
    exact copy_in_H east_interior _
  · rw [translate_copy (v := centre) (by intro x; simp)]
    exact copy_in_H centre_interior _
  · rw [translate_copy west_position]
    exact copy_in_H west_interior _
theorem H_compress : ∀ g ∈ H, ∃ a ∈ H, a * g * a⁻¹ ∈ K := by
  rintro _ ⟨g, rfl⟩
  have hi : Interior [false, true] := by simp [Interior]
  obtain ⟨h, hh, f, hf, he⟩ :=
    Perfect.compress_copy g.property (centre_interior.append [false, true])
  rw [copy_append] at he
  let a : Perfect.E := ⟨h, hh⟩
  let b : Perfect.E := ⟨copy [false, true] f, Perfect.copy_E hi hf⟩
  have eq : incl (a * g * a⁻¹) = copyF centre (incl b) := Subtype.ext he
  refine ⟨realE a, ⟨a, rfl⟩, b, ?_⟩
  rw [← map_inv, ← map_mul, ← map_mul]
  exact congrArg realF eq.symm
theorem localData : LocalData H K := ⟨K_le, K_supp, K_moves, H_compress⟩
theorem static_generators {ρ : Labels} (hρ : QuasiPeriodic ρ) :
    ∃ r : ℕ, 1 ≤ r ∧ Spaced ρ r 10 ∧
      ∃ B : Window r × Bool → Line, GeneratorFamily ρ r H basic B :=
  finite_generators localData hρ basic basic_supp H_generated
theorem j_preserves (x : ℝ) : j x ∈ Charts.dyad ↔ x ∈ Charts.dyad := by
  have h₂ : (2 : ℝ) ∈ Charts.dyad := by simp
  have h₄ : (4 : ℝ) ∈ Charts.dyad := by simp
  have hq : (1 / 4 : ℝ) ∈ Charts.dyad := by
    have h := Charts.two_pow (-2)
    norm_num at h ⊢
    exact h
  rw [j_apply]
  constructor
  · intro h
    have hx := Charts.dyad.mul_mem hq (Charts.dyad.add_mem h h₂)
    rwa [show (1 / 4 : ℝ) * (4 * x - 2 + 2) = x by ring] at hx
  · exact fun h => Charts.dyad.sub_mem (Charts.dyad.mul_mem h₄ h) h₂
theorem realF_preserves (f : F) (x : ℝ) : realF f x ∈ Charts.dyad ↔ x ∈ Charts.dyad :=
  onChart_preserves j_preserves (Subgroup.inclusion increasing f) x
theorem basic_preserves (i : Bool) (x : ℝ) : basic i x ∈ Charts.dyad ↔ x ∈ Charts.dyad := by
  cases i <;> exact realF_preserves _ _
theorem chart_preserves (p : Site) (x : ℝ) : Localized.chart p x ∈ Charts.dyad ↔ x ∈ Charts.dyad := by
  have hn : (p.1 : ℝ) ∈ Charts.dyad := by simp
  have h (t : ℝ) : (p.1 : ℝ) + t ∈ Charts.dyad ↔ t ∈ Charts.dyad := by
    constructor
    · intro ht
      simpa using Charts.dyad.sub_mem ht hn
    · exact Charts.dyad.add_mem hn
  rw [Localized.chart, h]
  split <;> simp
theorem placed_displacement {C : Set Site} {f g : Line} (h : Placed C I₀ f g) (x : ℝ) :
    |g x - x| ≤ 4 := by
  by_cases hx : x ∈ region C I₀
  · obtain ⟨p, hp, t, ht, rfl⟩ := hx
    have hs := h.supp.maps ht
    rw [h.inside _ hp _ ht]
    change -2 < t ∧ t < 2 at ht
    change -2 < f t ∧ f t < 2 at hs
    unfold Localized.chart
    split <;> rw [abs_le] <;> constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
  · rw [h.outside _ hx]
    norm_num
theorem placed_preserves {C : Set Site} {f g : Line} (h : Placed C I₀ f g)
    (hf : ∀ x, f x ∈ Charts.dyad ↔ x ∈ Charts.dyad) (x : ℝ) :
    g x ∈ Charts.dyad ↔ x ∈ Charts.dyad := by
  by_cases hx : x ∈ region C I₀
  · obtain ⟨p, hp, t, ht, rfl⟩ := hx
    rw [h.inside _ hp _ ht, chart_preserves, hf, chart_preserves]
  · rw [h.outside _ hx]
theorem basic_moves : basic false (-1) = 0 := by
  have h := realF_value ⟨S, shift_mem⟩ (cons false (cons true low))
  change basic false (j (value (cons false (cons true low)))) =
    j (value (S (cons false (cons true low)))) at h
  rw [shift_zero_one] at h
  norm_num [value_cons, j_apply] at h
  exact h
variable {ρ : Labels} {r : ℕ} {B : Window r × Bool → Line}
theorem generator_preserves (hB : GeneratorFamily ρ r H basic B) (i : Window r × Bool)
    (x : ℝ) : B i x ∈ Charts.dyad ↔ x ∈ Charts.dyad :=
  placed_preserves (hB.placed i.1 i.2) (basic_preserves i.2) x
theorem generator_displacement (hB : GeneratorFamily ρ r H basic B) (i : Window r × Bool)
    (x : ℝ) : |B i x - x| ≤ 4 :=
  placed_displacement (hB.placed i.1 i.2) x
def marked (ρ : Labels) (r : ℕ) : Window r × Bool := (word ρ r (doubled (0, true)), false)
theorem generator_moves (hB : GeneratorFamily ρ r H basic B) :
    B (marked ρ r) (-1) = 0 := by
  have h := (hB.placed (word ρ r (doubled (0, true))) false).inside (0, true) rfl (-1)
    (show (-1 : ℝ) ∈ I₀ by norm_num [I₀])
  simpa [Localized.chart, basic_moves, marked] using h
theorem generator_ne_one (hB : GeneratorFamily ρ r H basic B) : B (marked ρ r) ≠ 1 := by
  intro he
  have h := generator_moves hB
  rw [he] at h
  change (-1 : ℝ) = 0 at h
  norm_num at h
theorem realize_window (hB : GeneratorFamily ρ r H basic B) {n : ℕ} {C : Set Site}
    (hw : WindowRule ρ n C) (sep : Separated C I₀) (f : Perfect.E) :
    ∃ g ∈ Subgroup.closure (Set.range B), Placed C I₀ (realE f) g :=
  mem_realized.mp (hB.window hw sep (show realE f ∈ H from ⟨f, rfl⟩))
theorem static_finite_window :
    ∃ r : ℕ, 1 ≤ r ∧ Spaced ternary r 10 ∧ ∃ B : Window r × Bool → Line,
      GeneratorFamily ternary r H basic B ∧
      B (marked ternary r) ≠ 1 ∧
      (∀ i x, |B i x - x| ≤ 4) ∧
      (∀ i x, B i x ∈ Charts.dyad ↔ x ∈ Charts.dyad) ∧
      ∀ {n C}, WindowRule ternary n C → Separated C I₀ → ∀ f : Perfect.E,
        ∃ g ∈ Subgroup.closure (Set.range B), Placed C I₀ (realE f) g := by
  obtain ⟨r, hr, hs, B, hB⟩ := static_generators ternary_quasiPeriodic
  exact ⟨r, hr, hs, B, hB, generator_ne_one hB, generator_displacement hB,
    generator_preserves hB, fun hw sep => realize_window hB hw sep⟩
end
end K2179.Static
end

-- K2179.Barriers
section
namespace K2179.Barriers
open Set
noncomputable section
abbrev Line := ℝ ≃o ℝ
variable {α ι P : Type*} {F G : α → Line} {w : List α}
variable {L R H M D : ℝ} {x : ℝ} {S : Set ℝ}
def eval (F : α → Line) (w : List α) : Line := (w.map F).prod
theorem eval_nil (F : α → Line) (x : ℝ) : eval F [] x = x := rfl
theorem eval_cons (F : α → Line) (a : α) (w : List α) (x : ℝ) :
    eval F (a :: w) x = F a (eval F w x) := rfl
theorem eval_append (F : α → Line) (p q : List α) :
    eval F (p ++ q) = eval F p * eval F q := by
  simp only [eval, List.map_append, List.prod_append]
def Inside (F : α → Line) (w : List α) (x : ℝ) (S : Set ℝ) : Prop :=
  ∀ p q : List α, p ++ q = w → eval F q x ∈ S
theorem Inside.start (h : Inside F w x S) : x ∈ S := by
  simpa only [eval_nil] using h w [] (List.append_nil _)
theorem Inside.tail {a : α} (h : Inside F (a :: w) x S) : Inside F w x S := by
  intro p q hpq
  exact h (a :: p) q (by rw [List.cons_append, hpq])
theorem Inside.finish (h : Inside F w x S) : eval F w x ∈ S :=
  h [] w (List.nil_append _)
def Matches (F G : α → Line) (w : List α) (S : Set ℝ) : Prop :=
  ∀ a ∈ w, ∀ y ∈ S, F a y = G a y
theorem Inside.transfer (h : Inside F w x S) (e : Matches F G w S) :
    eval F w x = eval G w x := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    rw [eval_cons, eval_cons, e a (List.mem_cons_self ..) _ h.tail.finish]
    exact congrArg (G a) (ih h.tail (fun b hb => e b (List.mem_cons_of_mem a hb)))
theorem Inside.transfer_suffix (h : Inside F w x S) (e : Matches F G w S)
    (p q : List α) (hpq : p ++ q = w) : eval F q x = eval G q x := by
  subst w
  have hq : Inside F q x S := by
    intro r s hrs
    exact h (p ++ r) s (by rw [List.append_assoc, hrs])
  exact hq.transfer (fun a ha => e a (List.mem_append.mpr (Or.inr ha)))
def Budget (F : α → Line) (w : List α) (L : ℝ) : Prop :=
  ∀ (x : ℝ) (p q : List α), p ++ q = w → |eval F q x - x| ≤ L
theorem eval_displacement (h : ∀ a ∈ w, ∀ y, |F a y - y| ≤ R) (x : ℝ) :
    |eval F w x - x| ≤ w.length * R := by
  induction w with
  | nil => simp [eval_nil]
  | cons a t ih =>
    rw [eval_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ |F a (eval F t x) - eval F t x| + |eval F t x - x| := abs_sub_le _ _ _
      _ ≤ R + t.length * R := add_le_add (h a (List.mem_cons_self ..) _)
        (ih fun b hb => h b (List.mem_cons_of_mem a hb))
      _ = _ := by ring
theorem budget_of_letters (hR : 0 ≤ R) (h : ∀ a ∈ w, ∀ y, |F a y - y| ≤ R)
    (hL : w.length * R ≤ L) : Budget F w L := by
  intro x p q hpq
  subst w
  apply (eval_displacement (w := q) (fun a ha => h a (List.mem_append.mpr (Or.inr ha))) x).trans
  apply le_trans _ hL
  rw [List.length_append, Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) hR
def Witnesses (F : α → Line) (w : List α) (H : ℝ) : Prop :=
  ∀ a : ℝ, ∃ x y, Inside F w x (Icc a (a + H)) ∧ Inside F w y (Icc a (a + H)) ∧
    eval F w x < x ∧ y < eval F w y
theorem witnesses_of_recurring_moves (h : Budget F w L)
    (hR : ∀ a : ℝ, ∃ x ∈ Icc a (a + R), ∃ y ∈ Icc a (a + R),
      eval F w x < x ∧ y < eval F w y)
    (hH : R + 2 * L ≤ H) : Witnesses F w H := by
  intro a
  obtain ⟨x, hx, y, hy, h₁, h₂⟩ := hR (a + L)
  have margin : ∀ z ∈ Icc (a + L) (a + L + R), Inside F w z (Icc a (a + H)) := by
    intro z hz p q hpq
    obtain ⟨hl, hu⟩ := abs_le.mp (h z p q hpq)
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  exact ⟨x, y, margin x hx, margin y hy, h₁, h₂⟩
theorem Witnesses.fixed (h : Witnesses F w H) (a : ℝ)
    (e : Matches F G w (Icc a (a + H))) :
    ∃ z ∈ Icc a (a + H), eval G w z = z := by
  obtain ⟨x, y, hx, hy, h₁, h₂⟩ := h a
  rw [hx.transfer e] at h₁
  rw [hy.transfer e] at h₂
  exact isPreconnected_Icc.intermediate_value₂ hx.start hy.start
    (eval G w).continuous.continuousOn continuousOn_id h₁.le h₂.le
structure Tile where
  lo : ℝ
  hi : ℝ
  ordered : lo ≤ hi
def Tile.carrier (t : Tile) : Set ℝ := Icc t.lo t.hi
def Near (t : Tile) (D x : ℝ) : Prop := ∃ z ∈ t.carrier, |z - x| ≤ D
def Spaced (T : ι → Tile) (d : ℝ) : Prop :=
  ∀ i j, i ≠ j → (T i).hi + d < (T j).lo ∨ (T j).hi + d < (T i).lo
variable {T : ι → Tile}
theorem Spaced.weaken (h : Spaced T D) (e : R ≤ D) : Spaced T R := by
  intro i j hij
  rcases h i j hij with h' | h'
  · left
    linarith
  · right
    linarith
theorem Spaced.unique (h : Spaced T (2 * D)) {i j : ι}
    (hi : Near (T i) D x) (hj : Near (T j) D x) : i = j := by
  obtain ⟨u, hu, hu'⟩ := hi
  obtain ⟨v, hv, hv'⟩ := hj
  obtain ⟨ul, uu⟩ := abs_le.mp hu'
  obtain ⟨vl, vu⟩ := abs_le.mp hv'
  by_contra hij
  rcases h i j hij with h' | h'
  · linarith [hu.2, hv.1]
  · linarith [hv.2, hu.1]
def Brackets (f : Line) (R : ℝ) : Prop :=
  ∀ x, ∃ a b, a ≤ x ∧ x ≤ b ∧ b - a ≤ R ∧ f a = a ∧ f b = b
theorem brackets_of_sparse_changes (h : Witnesses F w H) (hH : 0 < H)
    (hM : 0 ≤ M) (size : ∀ i, (T i).hi - (T i).lo ≤ M)
    (sep : Spaced T (2 * H))
    (unchanged : ∀ a ∈ w, ∀ y, (∀ i, y ∉ (T i).carrier) → F a y = G a y) :
    Brackets (eval G w) (M + 4 * H) := by
  have fixed : ∀ a : ℝ, (∀ y ∈ Icc a (a + H), ∀ i, y ∉ (T i).carrier) →
      ∃ z ∈ Icc a (a + H), eval G w z = z := by
    intro a ha
    exact h.fixed a (fun b hb y hy => unchanged b hb y (ha y hy))
  intro x
  by_cases hit : ∃ i, Near (T i) H x
  · obtain ⟨i, z, hz, hzx⟩ := hit
    obtain ⟨hl, hu⟩ := abs_le.mp hzx
    obtain ⟨a, ha, fa⟩ := fixed ((T i).lo - 2 * H) (by
      intro y hy j hj
      by_cases hij : i = j
      · subst j
        linarith [hj.1, hy.2]
      rcases sep i j hij with h' | h'
      · linarith [hj.1, hy.2, (T i).ordered]
      · linarith [hj.2, hy.1])
    obtain ⟨b, hb, fb⟩ := fixed ((T i).hi + H) (by
      intro y hy j hj
      by_cases hij : i = j
      · subst j
        linarith [hj.2, hy.1]
      rcases sep i j hij with h' | h'
      · linarith [hj.1, hy.2]
      · linarith [hj.2, hy.1, (T i).ordered])
    exact ⟨a, b, by linarith [ha.2, hz.1], by linarith [hb.1, hz.2],
      by linarith [ha.1, hb.2, size i], fa, fb⟩
  · obtain ⟨a, ha, fa⟩ := fixed (x - H) (by
      intro y hy j hj
      exact hit ⟨j, y, hj, abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩)
    obtain ⟨b, hb, fb⟩ := fixed x (by
      intro y hy j hj
      exact hit ⟨j, y, hj, abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩)
    exact ⟨a, b, by linarith [ha.2], hb.1, by linarith [ha.1, hb.2], fa, fb⟩
theorem power_step (f : Line) (k : ℤ) (x : ℝ) :
    (f ^ (k + 1)) x = f ((f ^ k) x) := by
  rw [add_comm k, zpow_add, zpow_one]
  rfl
theorem fixed_power {f : Line} {a : ℝ} (ha : f a = a) (k : ℤ) :
    (f ^ k) a = a := by
  induction k using Int.induction_on with
  | zero => rw [zpow_zero]; rfl
  | succ n ih => rw [power_step, ih, ha]
  | pred n ih =>
    apply f.injective
    rw [← power_step, sub_add_cancel, ih, ha]
theorem Brackets.displacement {f : Line} (b : Brackets f R) (k : ℤ) (x : ℝ) :
    |(f ^ k) x - x| ≤ R := by
  obtain ⟨a, c, hax, hxc, hac, ha, hc⟩ := b x
  have lower := (f ^ k).monotone hax
  have upper := (f ^ k).monotone hxc
  rw [fixed_power ha] at lower
  rw [fixed_power hc] at upper
  exact abs_le.mpr ⟨by linarith, by linarith⟩
def state (F : α → Line) (w : List α) (x : ℝ) (k : ℤ) (q : List α) : ℝ :=
  eval F q ((eval F w ^ k) x)
theorem reverse_state (F : α → Line) (x : ℝ) (k : ℤ) (p q : List α) (hpq : p ++ q = w) :
    (eval F p)⁻¹ ((eval F w ^ (k + 1)) x) = state F w x k q := by
  subst w
  rw [power_step, state, eval_append]
  exact (eval F p).symm_apply_apply _
def TraceIn (F : α → Line) (w : List α) (x : ℝ) (S : Set ℝ) : Prop :=
  ∀ k : ℤ, Inside F w ((eval F w ^ k) x) S
def SameTrace (F G : α → Line) (w : List α) (x : ℝ) : Prop :=
  ∀ (k : ℤ) (p q : List α), p ++ q = w → state F w x k q = state G w x k q
theorem SameTrace.power (h : SameTrace F G w x) (k : ℤ) :
    (eval F w ^ k) x = (eval G w ^ k) x := by
  simpa only [state, eval_nil] using h k w [] (List.append_nil _)
theorem SameTrace.natPower (h : SameTrace F G w x) (n : ℕ) :
    (eval F w ^ n) x = (eval G w ^ n) x := by
  simpa only [zpow_natCast] using h.power n
theorem SameTrace.reverse (h : SameTrace F G w x)
    (k : ℤ) (p q : List α) (hpq : p ++ q = w) :
    (eval F p)⁻¹ ((eval F w ^ (k + 1)) x) = (eval G p)⁻¹ ((eval G w ^ (k + 1)) x) := by
  rw [reverse_state F x k p q hpq, reverse_state G x k p q hpq, h k p q hpq]
theorem TraceIn.transfer (h : TraceIn F w x S) (e : Matches F G w S) :
    SameTrace F G w x := by
  have eq : ∀ k : ℤ, (eval F w ^ k) x = (eval G w ^ k) x := by
    intro k
    induction k using Int.induction_on with
    | zero => rw [zpow_zero, zpow_zero]
    | succ n ih =>
      rw [power_step, power_step, (h _).transfer e, ih]
    | pred n ih =>
      apply (eval G w).injective
      rw [← (h _).transfer e, ← power_step, ← power_step, sub_add_cancel, ih]
  intro k p q hpq
  rw [state, state, (h k).transfer_suffix e p q hpq, eq]
theorem state_bound (b : Brackets (eval F w) R) (h : Budget F w L)
    (x : ℝ) (k : ℤ) (p q : List α) (hpq : p ++ q = w) :
    |state F w x k q - x| ≤ R + L := by
  apply (abs_sub_le _ ((eval F w ^ k) x) _).trans
  rw [add_comm R L]
  exact add_le_add (h _ p q hpq) (b.displacement k x)
theorem trace_in_ball (b : Brackets (eval F w) R) (h : Budget F w L)
    (margin : R + L ≤ D) (x : ℝ) :
    TraceIn F w x {y | |y - x| ≤ D} := by
  intro k p q hpq
  exact (state_bound b h x k p q hpq).trans margin
def Local (T : ι → Tile) (A : (ι → P) → α → Line) (w : List α) : Prop :=
  ∀ s t : ι → P, ∀ a ∈ w, ∀ x, (∀ i, x ∈ (T i).carrier → s i = t i) → A s a x = A t a x
structure Setup (T : ι → Tile) (A : (ι → P) → α → Line) (w : List α)
    (base : ι → P) (M H L D : ℝ) : Prop where
  width : ∀ i, (T i).hi - (T i).lo ≤ M
  nonneg : 0 ≤ M
  window : 0 < H
  cost : 0 ≤ L
  margin : M + 4 * H + L < D
  spaced : Spaced T (2 * D)
  localRule : Local T A w
  movement : ∀ s, Budget (A s) w L
  baseline : Witnesses (A base) w H
variable {A : (ι → P) → α → Line} {base : ι → P}
namespace Setup
variable (u : Setup T A w base M H L D)
include u
theorem radius_pos : 0 < D := by
  linarith [u.nonneg, u.window, u.cost, u.margin]
theorem brackets (s : ι → P) : Brackets (eval (A s) w) (M + 4 * H) := by
  apply brackets_of_sparse_changes u.baseline u.window u.nonneg u.width
    (u.spaced.weaken (by linarith [u.nonneg, u.window, u.cost, u.margin]))
  intro a ha y hy
  exact u.localRule base s a ha y (fun i hi => (hy i hi).elim)
theorem bound (s : ι → P) (x : ℝ) (k : ℤ) (p q : List α) (hpq : p ++ q = w) :
    |state (A s) w x k q - x| < D :=
  (state_bound (u.brackets s) (u.movement s) x k p q hpq).trans_lt u.margin
theorem orbit (s : ι → P) (x : ℝ) (n : ℕ) :
    |(eval (A s) w ^ n) x - x| < D := by
  simpa only [state, eval_nil, zpow_natCast] using u.bound s x n w [] (List.append_nil _)
theorem trace (s : ι → P) (x : ℝ) : TraceIn (A s) w x {y | |y - x| ≤ D} :=
  trace_in_ball (u.brackets s) (u.movement s) u.margin.le x
theorem unique_visit {s t : ι → P} {i j : ι} {k l : ℤ} {p q r v : List α}
    (hpq : p ++ q = w) (hrv : r ++ v = w)
    (hi : state (A s) w x k q ∈ (T i).carrier)
    (hj : state (A t) w x l v ∈ (T j).carrier) : i = j :=
  u.spaced.unique (x := x) ⟨_, hi, (u.bound s x k p q hpq).le⟩
    ⟨_, hj, (u.bound t x l r v hrv).le⟩
theorem compare (s : ι → P) (e : Matches (A s) G w {y | |y - x| ≤ D}) :
    SameTrace (A s) G w x :=
  (u.trace s x).transfer e
theorem insulate {s t : ι → P} (e : ∀ i, Near (T i) D x → s i = t i) :
    SameTrace (A s) (A t) w x := by
  apply u.compare s
  intro a ha y hy
  exact u.localRule s t a ha y (fun i hi => e i ⟨y, hi, hy⟩)
theorem near {i : ι} {s t : ι → P} (hx : Near (T i) D x) (e : s i = t i) :
    SameTrace (A s) (A t) w x := by
  apply u.insulate
  intro j hj
  rw [u.spaced.unique hj hx]
  exact e
theorem away {i : ι} {s t : ι → P} (hx : ¬ Near (T i) D x)
    (e : ∀ j, j ≠ i → s j = t j) : SameTrace (A s) (A t) w x := by
  apply u.insulate
  intro j hj
  exact e j (fun hji => hx (hji ▸ hj))
theorem at_cut {c : ℝ} (far : ∀ i, ∀ y ∈ (T i).carrier, 2 * D < |y - c|)
    (hx : |x - c| ≤ D) (s t : ι → P) : SameTrace (A s) (A t) w x := by
  apply u.insulate
  rintro i ⟨y, hy, hyx⟩
  have h := (abs_sub_le y x c).trans (add_le_add hyx hx)
  exfalso
  linarith [far i y hy]
theorem cut_image {c : ℝ} (hx : |x - c| ≤ D) (s : ι → P) (n : ℕ) :
    |(eval (A s) w ^ n) x - c| < 2 * D := by
  apply (abs_sub_le _ x _).trans_lt
  linarith [u.orbit s x n]
end Setup
def signed (σ : α → Bool) (F : α → Line) (a : α) : Line :=
  if σ a then (F a)⁻¹ else F a
theorem eval_free (F : α → Line) (w : List (α × Bool)) :
    eval (signed (fun i : α × Bool => !i.2) (fun i => F i.1)) w =
      FreeGroup.lift F (FreeGroup.mk w) := by
  have e : signed (fun i : α × Bool => !i.2) (fun i => F i.1) =
      (fun i : α × Bool => cond i.2 (F i.1) (F i.1)⁻¹) := by
    funext i
    rcases i with ⟨a, b⟩
    cases b <;> rfl
  rw [e, eval, FreeGroup.lift_mk]
theorem inv_displacement {f : Line} (h : ∀ z, |f z - z| ≤ R) (y : ℝ) :
    |f⁻¹ y - y| ≤ R := by
  have h' := h (f.symm y)
  rw [f.apply_symm_apply, abs_sub_comm] at h'
  exact h'
theorem inv_agree {f g : Line} {y : ℝ} (e : f (f⁻¹ y) = g (f⁻¹ y)) :
    f⁻¹ y = g⁻¹ y := by
  apply g.injective
  rw [← e]
  exact (f.apply_symm_apply y).trans (g.apply_symm_apply y).symm
theorem budget_signed (σ : α → Bool) (hR : 0 ≤ R)
    (h : ∀ a ∈ w, ∀ y, |F a y - y| ≤ R)
    (hL : w.length * R ≤ L) : Budget (signed σ F) w L := by
  apply budget_of_letters hR _ hL
  intro a ha y
  unfold signed
  split
  · exact inv_displacement (h a ha) y
  · exact h a ha y
theorem maps_tile {f : Line} {t : Tile} (hl : f t.lo = t.lo) (hr : f t.hi = t.hi) :
    MapsTo f t.carrier t.carrier := by
  intro y hy
  have h₁ := f.monotone hy.1
  have h₂ := f.monotone hy.2
  rw [hl] at h₁
  rw [hr] at h₂
  exact ⟨h₁, h₂⟩
theorem Local.signed_rule (h : Local T A w) (σ : α → Bool)
    (pres : ∀ s t, ∀ a ∈ w, A s a = A t a ∨
      ∀ i, MapsTo (A s a) (T i).carrier (T i).carrier) :
    Local T (fun s => signed σ (A s)) w := by
  intro s t a ha y hy
  change signed σ (A s) a y = signed σ (A t) a y
  unfold signed
  split
  · rcases pres s t a ha with he | hm
    · rw [he]
    apply inv_agree
    apply h s t a ha
    intro i hi
    apply hy i
    have ht := hm i hi
    rwa [RelIso.apply_inv_self] at ht
  · exact h s t a ha y hy
theorem signed_matches (σ : α → Bool) {a b : ℝ}
    (hR : 0 ≤ R) (h : ∀ i ∈ w, ∀ y, |F i y - y| ≤ R)
    (e : Matches F G w (Icc (a - D - R) (b + D + R))) (hx : x ∈ Icc a b) :
    Matches (signed σ F) (signed σ G) w {y | |y - x| ≤ D} := by
  intro i hi y hy
  obtain ⟨yl, yu⟩ := abs_le.mp (show |y - x| ≤ D from hy)
  unfold signed
  split
  · apply inv_agree
    obtain ⟨zl, zu⟩ := abs_le.mp (inv_displacement (h i hi) y)
    exact e i hi _ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · exact e i hi y ⟨by linarith [hx.1], by linarith [hx.2]⟩
theorem clip_traces {a b : ℝ} {σ : α → Bool}
    (u : Setup T (fun s => signed σ (A s)) w base M H L D) (s : ι → P)
    (hR : 0 ≤ R) (h : ∀ i ∈ w, ∀ y, |A s i y - y| ≤ R)
    (e : Matches (A s) G w (Icc (a - D - R) (b + D + R))) (hx : x ∈ Icc a b) :
    SameTrace (signed σ (A s)) (signed σ G) w x :=
  u.compare s (signed_matches σ hR h e hx)
theorem dense_move {f : Line} (hf : f ≠ 1) (hs : Dense S) : ∃ x ∈ S, f x ≠ x := by
  by_contra h
  apply hf
  apply OrderIso.ext
  apply Continuous.ext_on hs f.continuous (1 : Line).continuous
  intro y hy
  change f y = y
  by_contra hne
  exact h ⟨y, hy, hne⟩
theorem finite_tests (σ : α → Bool) (hx : x ∈ S)
    (pres : ∀ a ∈ w, ∀ y ∈ S, F a y ∈ S ∧ (F a)⁻¹ y ∈ S) :
    eval (signed σ F) w x ∈ S ∧
    ∃ K : Finset (α × ℝ), (∀ k ∈ K, k.1 ∈ w ∧ k.2 ∈ S ∧ F k.1 k.2 ∈ S) ∧
      ∀ G : α → Line, (∀ k ∈ K, F k.1 k.2 = G k.1 k.2) →
        eval (signed σ F) w x = eval (signed σ G) w x := by
  classical
  induction w with
  | nil => exact ⟨hx, ∅, by simp, fun _ _ => rfl⟩
  | cons a t ih =>
    obtain ⟨hy, K, hk, eq⟩ := ih (fun b hb => pres b (List.mem_cons_of_mem a hb))
    let y := eval (signed σ F) t x
    have ha : a ∈ a :: t := List.mem_cons_self ..
    have query : ∃ z ∈ S, F a z ∈ S ∧ signed σ F a y ∈ S ∧
        ∀ G : α → Line, F a z = G a z → signed σ F a y = signed σ G a y := by
      by_cases h : σ a = true
      · have hz := (pres a ha y hy).2
        have hz' : F a ((F a)⁻¹ y) ∈ S := by
          change F a ((F a).symm y) ∈ S
          rwa [(F a).apply_symm_apply]
        exact ⟨(F a)⁻¹ y, hz, hz', by simpa only [signed, if_pos h] using hz,
          fun G he => by simpa only [signed, if_pos h] using inv_agree he⟩
      · have hz := (pres a ha y hy).1
        exact ⟨y, hy, hz, by simpa only [signed, if_neg h] using hz,
          fun G he => by simpa only [signed, if_neg h] using he⟩
    obtain ⟨z, hz, hz', moved, step⟩ := query
    simp only [eval_cons]
    refine ⟨moved, insert (a, z) K, ?_, ?_⟩
    · intro k h
      rcases Finset.mem_insert.mp h with rfl | h'
      · exact ⟨ha, hz, hz'⟩
      · exact ⟨List.mem_cons_of_mem a (hk k h').1, (hk k h').2⟩
    · intro G hG
      have tail := eq G (fun k h => hG k (Finset.mem_insert_of_mem h))
      rw [← tail]
      exact step G (hG (a, z) (Finset.mem_insert_self ..))
theorem moving_baseline (σ : α → Bool) (hs : Dense S)
    (hf : eval (signed σ F) w ≠ 1)
    (pres : ∀ a ∈ w, ∀ y ∈ S, F a y ∈ S ∧ (F a)⁻¹ y ∈ S)
    (good : (α → Line) → Prop)
    (fill : ∀ K : Finset (α × ℝ), (∀ k ∈ K, k.1 ∈ w ∧ k.2 ∈ S ∧ F k.1 k.2 ∈ S) →
      ∃ G : α → Line, good G ∧ ∀ k ∈ K, F k.1 k.2 = G k.1 k.2) :
    ∃ G : α → Line, good G ∧ ∃ y ∈ S, eval (signed σ G) w y ≠ y := by
  obtain ⟨y, hy, hm⟩ := dense_move hf hs
  obtain ⟨_, K, hk, eq⟩ := finite_tests σ hy pres
  obtain ⟨G, hg, h⟩ := fill K hk
  exact ⟨G, hg, y, hy, fun he => hm ((eq G h).trans he)⟩
def Copy (F : α → Line) (w : List α) (x : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ (p : List α) (a : α) (q : List α), p ++ (a :: q) = w →
    F a (φ (eval F q x)) = φ (F a (eval F q x))
theorem Copy.endpoint {φ : ℝ → ℝ} (h : Copy F w x φ) :
    eval F w (φ x) = φ (eval F w x) := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    have tail : Copy F t x φ :=
      fun p b q hpq => h (a :: p) b q (by rw [List.cons_append, hpq])
    rw [eval_cons, eval_cons, ih tail]
    exact h [] a t (List.nil_append _)
theorem witnesses_of_copies (h : Budget F w L) (hm : eval F w x ≠ x)
    (copies : ∀ a : ℝ, ∃ t c : ℝ, x + t ∈ Icc a (a + R) ∧ c - x ∈ Icc a (a + R) ∧
      Copy F w x (fun y => y + t) ∧ Copy F w x (fun y => c - y))
    (hH : R + 2 * L ≤ H) : Witnesses F w H := by
  apply witnesses_of_recurring_moves h _ hH
  intro a
  obtain ⟨t, c, ht, hc, et, ec⟩ := copies a
  have ht' : eval F w (x + t) = eval F w x + t := et.endpoint
  have hc' : eval F w (c - x) = c - eval F w x := ec.endpoint
  rcases lt_or_gt_of_ne hm with hl | hr
  · exact ⟨x + t, ht, c - x, hc, by linarith, by linarith⟩
  · exact ⟨c - x, hc, x + t, ht, by linarith, by linarith⟩
def corrected (J f : Line) (n : ℕ) : Line := J⁻¹ * f ^ n
theorem SameTrace.corrected_eq (h : SameTrace F G w x) (J : Line) (n : ℕ) :
    corrected J (eval F w) n x = corrected J (eval G w) n x :=
  congrArg J.symm (h.natPower n)
theorem Setup.corrected_fixed (u : Setup T A w base M H L D) {c : ℝ} {J : Line} {n : ℕ}
    (far : ∀ i, ∀ y ∈ (T i).carrier, 2 * D < |y - c|)
    (he : ∀ y, |y - c| ≤ D → J y = (eval (A base) w ^ n) y)
    (s : ι → P) (hx : |x - c| ≤ D) : corrected J (eval (A s) w) n x = x := by
  rw [(u.at_cut far hx s base).corrected_eq J n]
  change J.symm ((eval (A base) w ^ n) x) = x
  rw [← he x hx, J.symm_apply_apply]
theorem factor (J f : Line) (n : ℕ) : f ^ n = J * corrected J f n := by
  rw [corrected, ← mul_assoc, mul_inv_cancel, one_mul]
theorem fragment {f : Line} {t : Tile} (hl : f t.lo = t.lo) (hr : f t.hi = t.hi) :
    ∃ g : Line, (∀ y ∈ t.carrier, g y = f y) ∧ (∀ y ∉ t.carrier, g y = y) := by
  classical
  let g : ℝ → ℝ := fun y => if y ∈ t.carrier then f y else y
  have inside : ∀ y ∈ t.carrier, g y = f y := fun y hy => if_pos hy
  have outside : ∀ y ∉ t.carrier, g y = y := fun y hy => if_neg hy
  have maps := maps_tile hl hr
  have mono : StrictMono g := by
    intro y z hyz
    by_cases hy : y ∈ t.carrier
    · rw [inside y hy]
      by_cases hz : z ∈ t.carrier
      · rw [inside z hz]
        exact f.strictMono hyz
      · rw [outside z hz]
        have hz' : t.hi < z := lt_of_not_ge (fun h => hz ⟨hy.1.trans hyz.le, h⟩)
        exact (maps hy).2.trans_lt hz'
    · rw [outside y hy]
      by_cases hz : z ∈ t.carrier
      · rw [inside z hz]
        have hy' : y < t.lo := lt_of_not_ge (fun h => hy ⟨h, hyz.le.trans hz.2⟩)
        exact hy'.trans_le (maps hz).1
      · rwa [outside z hz]
  have onto : Function.Surjective g := by
    intro y
    by_cases hy : y ∈ t.carrier
    · have h₁ : f.symm t.lo = t.lo := by
        exact (congrArg f.symm hl.symm).trans (f.symm_apply_apply _)
      have h₂ : f.symm t.hi = t.hi := by
        exact (congrArg f.symm hr.symm).trans (f.symm_apply_apply _)
      exact ⟨f.symm y, (inside _ (maps_tile h₁ h₂ hy)).trans (f.apply_symm_apply y)⟩
    · exact ⟨y, outside y hy⟩
  exact ⟨StrictMono.orderIsoOfSurjective g mono onto, inside, outside⟩
theorem splice {f g : Line} {c : ℝ} (he : f c = g c) :
    ∃ h : Line, (∀ y, y ≤ c → h y = f y) ∧ (∀ y, c ≤ y → h y = g y) := by
  let h : ℝ → ℝ := fun y => if y ≤ c then f y else g y
  have left : ∀ y, y ≤ c → h y = f y := fun y hy => if_pos hy
  have right : ∀ y, c ≤ y → h y = g y := by
    intro y hy
    rcases hy.eq_or_lt with e | e
    · subst y
      exact (left c le_rfl).trans he
    · exact if_neg e.not_ge
  have mono : StrictMono h := by
    intro y z hyz
    rcases le_or_gt z c with hz | hz
    · rw [left y (hyz.le.trans hz), left z hz]
      exact f.strictMono hyz
    rcases le_or_gt c y with hy | hy
    · rw [right y hy, right z (hy.trans hyz.le)]
      exact g.strictMono hyz
    rw [left y hy.le, right z hz.le]
    exact (f.strictMono hy).trans (he.trans_lt (g.strictMono hz))
  have onto : Function.Surjective h := by
    intro y
    rcases le_total y (f c) with hy | hy
    · obtain ⟨z, rfl⟩ := f.surjective y
      exact ⟨z, left z (f.le_iff_le.mp hy)⟩
    · rw [he] at hy
      obtain ⟨z, rfl⟩ := g.surjective y
      exact ⟨z, right z (g.le_iff_le.mp hy)⟩
  exact ⟨StrictMono.orderIsoOfSurjective h mono onto, left, right⟩
theorem cut_map {f l r : Line} {c : ℝ} (hd : 0 < D)
    (ll : l (c - 3 * D) = c - 3 * D) (lr : l (c - D) = f (c - D))
    (rl : f (c + D) = r (c + D)) (rr : r (c + 3 * D) = c + 3 * D) :
    ∃ j : Line, (∀ y, |y - c| ≤ D → j y = f y) ∧
      (∀ y, 3 * D ≤ |y - c| → j y = y) ∧
      (∀ y ∈ Icc (c - 3 * D) (c - D), j y = l y) ∧
      (∀ y ∈ Icc (c + D) (c + 3 * D), j y = r y) := by
  obtain ⟨a, al, ar⟩ := splice lr
  obtain ⟨b, bl, br⟩ := splice ((ar (c + D) (by linarith)).trans rl)
  have h₁ : b (c - 3 * D) = c - 3 * D := by
    rw [bl _ (by linarith), al _ (by linarith), ll]
  have h₂ : b (c + 3 * D) = c + 3 * D := by
    rw [br _ (by linarith), rr]
  let t : Tile := ⟨c - 3 * D, c + 3 * D, by linarith⟩
  obtain ⟨j, inside, outside⟩ := fragment (t := t) h₁ h₂
  have mid : ∀ y, c - 3 * D ≤ y → y ≤ c + 3 * D → j y = b y :=
    fun y hy₁ hy₂ => inside y ⟨hy₁, hy₂⟩
  refine ⟨j, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨h, k⟩ := abs_le.mp hy
    rw [mid y (by linarith) (by linarith), bl _ (by linarith), ar _ (by linarith)]
  · intro y hy
    by_cases h : y ∈ t.carrier
    · have h₃ : c - 3 * D ≤ y := h.1
      have h₄ : y ≤ c + 3 * D := h.2
      rw [inside y h]
      rcases le_abs.mp hy with e | e
      · rwa [show y = c + 3 * D by linarith]
      · rwa [show y = c - 3 * D by linarith]
    · exact outside y h
  · intro y hy
    rw [mid y hy.1 (by linarith [hy.2]), bl _ (by linarith [hy.2]), al y hy.2]
  · intro y hy
    rw [mid y (by linarith [hy.1]) hy.2, br y hy.1]
theorem paste (sep : Spaced T 0) (f : ι → Line)
    (hl : ∀ i, f i (T i).lo = (T i).lo) (hr : ∀ i, f i (T i).hi = (T i).hi) :
    ∃ g : Line, (∀ i, ∀ y ∈ (T i).carrier, g y = f i y) ∧
      (∀ y, (∀ i, y ∉ (T i).carrier) → g y = y) := by
  classical
  let hit (y : ℝ) := ∃ i, y ∈ (T i).carrier
  let g (y : ℝ) := if h : hit y then f (Classical.choose h) y else y
  have inside : ∀ i, ∀ y ∈ (T i).carrier, g y = f i y := by
    intro i y hy
    have h : hit y := ⟨i, hy⟩
    have hj : y ∈ (T (Classical.choose h)).carrier := Classical.choose_spec h
    have e : Classical.choose h = i := by
      by_contra hne
      rcases sep _ _ hne with e | e
      · linarith [hj.2, hy.1]
      · linarith [hy.2, hj.1]
    unfold g
    rw [dif_pos h, e]
  have outside : ∀ y, ¬ hit y → g y = y := fun _ hy => dif_neg hy
  have maps (i : ι) := maps_tile (hl i) (hr i)
  have mono : StrictMono g := by
    intro y z hyz
    by_cases hy : hit y
    · obtain ⟨i, hi⟩ := hy
      rw [inside i y hi]
      by_cases hz : hit z
      · obtain ⟨j, hj⟩ := hz
        rw [inside j z hj]
        by_cases h : i = j
        · subst j
          exact (f i).strictMono hyz
        rcases sep i j h with e | e
        · linarith [(maps i hi).2, (maps j hj).1]
        · linarith [hi.1, hj.2]
      · rw [outside z hz]
        have h : (T i).hi < z := lt_of_not_ge (fun e => hz ⟨i, hi.1.trans hyz.le, e⟩)
        exact (maps i hi).2.trans_lt h
    · rw [outside y hy]
      by_cases hz : hit z
      · obtain ⟨j, hj⟩ := hz
        rw [inside j z hj]
        have h : y < (T j).lo := lt_of_not_ge (fun e => hy ⟨j, e, hyz.le.trans hj.2⟩)
        exact h.trans_le (maps j hj).1
      · rwa [outside z hz]
  have onto : Function.Surjective g := by
    intro y
    by_cases hy : hit y
    · obtain ⟨i, hi⟩ := hy
      obtain ⟨z, rfl⟩ := (f i).surjective y
      have hz : z ∈ (T i).carrier := by
        constructor
        · apply (f i).le_iff_le.mp
          rw [hl]
          exact hi.1
        · apply (f i).le_iff_le.mp
          rw [hr]
          exact hi.2
      exact ⟨z, inside i z hz⟩
    · exact ⟨y, outside y hy⟩
  exact ⟨StrictMono.orderIsoOfSurjective g mono onto, inside,
    fun y hy => outside y (fun h => let ⟨i, hi⟩ := h; hy i hi)⟩
theorem eval_fixes (e : ∀ a ∈ w, F a x = x) : eval F w x = x := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    rw [eval_cons, ih (fun i hi => e i (List.mem_cons_of_mem a hi)), e a (List.mem_cons_self ..)]
theorem eval_one_color {i : α} {y : ℝ} (hn : w.Nodup) (hi : i ∈ w) (e : F i x = y)
    (other : ∀ j ∈ w, j ≠ i → F j x = x ∧ F j y = y) : eval F w x = y := by
  induction w with
  | nil => cases hi
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    rw [eval_cons]
    rcases List.mem_cons.mp hi with rfl | hi
    · have eh : ∀ j ∈ t, F j x = x := by
        intro j hj
        exact (other j (List.mem_cons_of_mem _ hj) (fun h => ha (h ▸ hj))).1
      rw [eval_fixes eh, e]
    · have hai : a ≠ i := fun h => ha (h.symm ▸ hi)
      rw [ih ht hi (fun j hj => other j (List.mem_cons_of_mem a hj)),
        (other a (List.mem_cons_self ..) hai).2]
theorem factor_by_color {f : Line} {U : α → Set ℝ} (hn : w.Nodup)
    (inside : ∀ i ∈ w, ∀ x ∈ U i, F i x = f x)
    (outside : ∀ i ∈ w, ∀ x ∉ U i, F i x = x)
    (cover : ∀ x, f x ≠ x → ∃ i ∈ w, x ∈ U i)
    (overlap : ∀ i ∈ w, ∀ j ∈ w, i ≠ j → ∀ x ∈ U i, x ∈ U j → f x = x) :
    eval F w = f := by
  apply OrderIso.ext
  funext x
  by_cases e : f x = x
  · rw [e]
    apply eval_fixes
    intro i hi
    by_cases hx : x ∈ U i
    · exact (inside i hi x hx).trans e
    · exact outside i hi x hx
  obtain ⟨i, hi, hx⟩ := cover x e
  have move := inside i hi x hx
  have image : f x ∈ U i := by
    by_contra h
    exact e ((F i).injective ((outside i hi (f x) h).trans move.symm))
  apply eval_one_color hn hi move
  intro j hj hji
  constructor
  · exact outside j hj _ (fun h => e (overlap j hj i hi hji x h hx))
  · exact outside j hj _ (fun h => e (f.injective (overlap j hj i hi hji _ h image)))
def around (c : ℝ) {D : ℝ} (hd : 0 < D) : Tile :=
  ⟨c - 3 * D, c + 3 * D, by linarith⟩
theorem Setup.charted_corrections {κ : Type*} (u : Setup T A w base M H L D) (n : ℕ)
    (c : κ → ℝ) (sep : Spaced (fun j => around (c j) u.radius_pos) 0)
    (far : ∀ j i, ∀ y ∈ (T i).carrier, 2 * D < |y - c j|)
    (l r : κ → Line)
    (fill : ∀ j, l j (c j - 3 * D) = c j - 3 * D ∧
      l j (c j - D) = (eval (A base) w ^ n) (c j - D) ∧
      (eval (A base) w ^ n) (c j + D) = r j (c j + D) ∧ r j (c j + 3 * D) = c j + 3 * D) :
    ∃ J : Line, (∀ j y, |y - c j| ≤ D → J y = (eval (A base) w ^ n) y) ∧
      (∀ y, (∀ j, 3 * D ≤ |y - c j|) → J y = y) ∧
      (∀ j, ∀ y ∈ Icc (c j - 3 * D) (c j - D), J y = l j y) ∧
      (∀ j, ∀ y ∈ Icc (c j + D) (c j + 3 * D), J y = r j y) ∧
      (∀ s j y, |y - c j| ≤ D → corrected J (eval (A s) w) n y = y) := by
  classical
  have pieces : ∀ j, ∃ g : Line,
      (∀ y, |y - c j| ≤ D → g y = (eval (A base) w ^ n) y) ∧
      (∀ y, 3 * D ≤ |y - c j| → g y = y) ∧
      (∀ y ∈ Icc (c j - 3 * D) (c j - D), g y = l j y) ∧
      (∀ y ∈ Icc (c j + D) (c j + 3 * D), g y = r j y) := by
    intro j
    obtain ⟨hl, hlf, hfr, hr⟩ := fill j
    exact cut_map (c := c j) u.radius_pos hl hlf hfr hr
  choose g mid off gl gr using pieces
  have hl : ∀ j, g j (around (c j) u.radius_pos).lo = (around (c j) u.radius_pos).lo := by
    intro j
    exact off j _ (le_abs.mpr (Or.inr (by dsimp [around]; linarith)))
  have hr : ∀ j, g j (around (c j) u.radius_pos).hi = (around (c j) u.radius_pos).hi := by
    intro j
    exact off j _ (le_abs.mpr (Or.inl (by dsimp [around]; linarith)))
  obtain ⟨J, inside, outside⟩ := paste sep g hl hr
  have he : ∀ j y, |y - c j| ≤ D → J y = (eval (A base) w ^ n) y := by
    intro j y hy
    obtain ⟨lo, hi⟩ := abs_le.mp hy
    have mem : y ∈ (around (c j) u.radius_pos).carrier := by
      change c j - 3 * D ≤ y ∧ y ≤ c j + 3 * D
      exact ⟨by linarith [u.radius_pos], by linarith [u.radius_pos]⟩
    exact (inside j y mem).trans (mid j y hy)
  refine ⟨J, he, ?_, ?_, ?_, fun s j y hy => u.corrected_fixed (far j) (he j) s hy⟩
  · intro y hy
    by_cases hit : ∃ j, y ∈ (around (c j) u.radius_pos).carrier
    · obtain ⟨j, hj⟩ := hit
      exact (inside j y hj).trans (off j y (hy j))
    · exact outside y (fun j hj => hit ⟨j, hj⟩)
  · intro j y hy
    apply Eq.trans _ (gl j y hy)
    apply inside j y
    change c j - 3 * D ≤ y ∧ y ≤ c j + 3 * D
    exact ⟨hy.1, by linarith [u.radius_pos, hy.2]⟩
  · intro j y hy
    apply Eq.trans _ (gr j y hy)
    apply inside j y
    change c j - 3 * D ≤ y ∧ y ≤ c j + 3 * D
    exact ⟨by linarith [u.radius_pos, hy.1], hy.2⟩
theorem Setup.corrections {κ : Type*} (u : Setup T A w base M H L D) (n : ℕ)
    (c : κ → ℝ) (sep : Spaced (fun j => around (c j) u.radius_pos) 0)
    (far : ∀ j i, ∀ y ∈ (T i).carrier, 2 * D < |y - c j|)
    (fill : ∀ j, ∃ l r : Line, l (c j - 3 * D) = c j - 3 * D ∧
      l (c j - D) = (eval (A base) w ^ n) (c j - D) ∧
      (eval (A base) w ^ n) (c j + D) = r (c j + D) ∧ r (c j + 3 * D) = c j + 3 * D) :
    ∃ J : Line, (∀ j y, |y - c j| ≤ D → J y = (eval (A base) w ^ n) y) ∧
      (∀ y, (∀ j, 3 * D ≤ |y - c j|) → J y = y) ∧
      (∀ s j y, |y - c j| ≤ D → corrected J (eval (A s) w) n y = y) := by
  choose l r ll lr rl rr using fill
  obtain ⟨J, he, ho, _, _, hf⟩ := u.charted_corrections n c sep far l r
    (fun j => ⟨ll j, lr j, rl j, rr j⟩)
  exact ⟨J, he, ho, hf⟩
theorem two_points {a b p q : ℝ} (hab : a < b) (hpq : p < q) :
    ∃ f : Line, f a = p ∧ f b = q := by
  let m := (q - p) / (b - a)
  have hm : 0 < m := div_pos (sub_pos.mpr hpq) (sub_pos.mpr hab)
  let f (x : ℝ) := m * (x - a) + p
  have mono : StrictMono f := by
    intro x y hxy
    exact add_lt_add_left (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy a) hm) p
  have onto : Function.Surjective f := by
    intro y
    refine ⟨(y - p) / m + a, ?_⟩
    dsimp [f]
    rw [add_sub_cancel_right, mul_div_cancel₀ _ hm.ne', sub_add_cancel]
  refine ⟨StrictMono.orderIsoOfSurjective f mono onto, ?_, ?_⟩
  · change f a = p
    simp [f]
  · change (q - p) / (b - a) * (b - a) + p = q
    rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne', sub_add_cancel]
theorem Setup.order_corrections {κ : Type*} (u : Setup T A w base M H L D) (n : ℕ)
    (c : κ → ℝ) (sep : Spaced (fun j => around (c j) u.radius_pos) 0)
    (far : ∀ j i, ∀ y ∈ (T i).carrier, 2 * D < |y - c j|) :
    ∃ J : Line, (∀ j y, |y - c j| ≤ D → J y = (eval (A base) w ^ n) y) ∧
      (∀ y, (∀ j, 3 * D ≤ |y - c j|) → J y = y) ∧
      (∀ s j y, |y - c j| ≤ D → corrected J (eval (A s) w) n y = y) := by
  apply u.corrections n c sep far
  intro j
  have hd := u.radius_pos
  have low : |c j - D - c j| ≤ D := abs_le.mpr ⟨by linarith, by linarith⟩
  have high : |c j + D - c j| ≤ D := abs_le.mpr ⟨by linarith, by linarith⟩
  have hl := (abs_lt.mp (u.cut_image low base n)).1
  have hr := (abs_lt.mp (u.cut_image high base n)).2
  obtain ⟨l, ll, lr⟩ := two_points (show c j - 3 * D < c j - D by linarith)
    (show c j - 3 * D < (eval (A base) w ^ n) (c j - D) by linarith)
  obtain ⟨r, rl, rr⟩ := two_points (show c j + D < c j + 3 * D by linarith)
    (show (eval (A base) w ^ n) (c j + D) < c j + 3 * D by linarith)
  exact ⟨l, r, ll, lr, rl.symm, rr⟩
theorem word_preserves (h : ∀ i ∈ w, ∀ y, F i y ∈ S ↔ y ∈ S) :
    ∀ y, eval F w y ∈ S ↔ y ∈ S := by
  induction w with
  | nil => exact fun _ => Iff.rfl
  | cons a t ih =>
    intro y
    rw [eval_cons, h a (List.mem_cons_self ..)]
    exact ih (fun i hi => h i (List.mem_cons_of_mem a hi)) y
theorem power_preserves {f : Line} (h : ∀ y, f y ∈ S ↔ y ∈ S) (n : ℕ) :
    ∀ y, (f ^ n) y ∈ S ↔ y ∈ S := by
  induction n with
  | zero => rw [pow_zero]; exact fun _ => Iff.rfl
  | succ m ih =>
    intro y
    rw [pow_succ']
    exact (h ((f ^ m) y)).trans (ih y)
theorem Setup.subring_corrections {κ : Type*} (u : Setup T A w base M H L D) (n : ℕ)
    (c : κ → ℝ) (sep : Spaced (fun j => around (c j) u.radius_pos) 0)
    (far : ∀ j i, ∀ y ∈ (T i).carrier, 2 * D < |y - c j|)
    (B : Subring ℝ) (C : Line → Prop) (hc : ∀ j, c j ∈ B) (hd : D ∈ B)
    (letters : ∀ i ∈ w, ∀ y, A base i y ∈ B ↔ y ∈ B)
    (interpolate : ∀ {a b p q : ℝ}, a ∈ B → b ∈ B → p ∈ B → q ∈ B → a < b → p < q →
      ∃ h : Line, C h ∧ h a = p ∧ h b = q)
    (keep : ∀ {h : Line}, C h → ∀ y, h y ∈ B ↔ y ∈ B) :
    ∃ J : Line, (∀ j y, |y - c j| ≤ D → J y = (eval (A base) w ^ n) y) ∧
      (∀ y, (∀ j, 3 * D ≤ |y - c j|) → J y = y) ∧
      (∀ s j y, |y - c j| ≤ D → corrected J (eval (A s) w) n y = y) ∧
      (∀ y, J y ∈ B ↔ y ∈ B) ∧
      (∀ j, ∃ l r : Line, C l ∧ C r ∧
        (∀ y ∈ Icc (c j - 3 * D) (c j - D), J y = l y) ∧
        (∀ y ∈ Icc (c j + D) (c j + 3 * D), J y = r y)) := by
  have hp := power_preserves
    (word_preserves (F := A base) (w := w) (S := (B : Set ℝ)) letters) n
  have h3 : 3 * D ∈ B := B.mul_mem (by simp) hd
  have charts : ∀ j, ∃ l r : Line, C l ∧ C r ∧
      l (c j - 3 * D) = c j - 3 * D ∧ l (c j - D) = (eval (A base) w ^ n) (c j - D) ∧
      (eval (A base) w ^ n) (c j + D) = r (c j + D) ∧ r (c j + 3 * D) = c j + 3 * D := by
    intro j
    have hd' := u.radius_pos
    have low : |c j - D - c j| ≤ D := abs_le.mpr ⟨by linarith, by linarith⟩
    have high : |c j + D - c j| ≤ D := abs_le.mpr ⟨by linarith, by linarith⟩
    have hl := (abs_lt.mp (u.cut_image low base n)).1
    have hr := (abs_lt.mp (u.cut_image high base n)).2
    have a := B.sub_mem (hc j) h3
    have b := B.sub_mem (hc j) hd
    have p := B.add_mem (hc j) hd
    have q := B.add_mem (hc j) h3
    obtain ⟨l, h₁, ll, lr⟩ := interpolate a b a ((hp _).mpr b) (by linarith) (by linarith)
    obtain ⟨r, h₂, rl, rr⟩ := interpolate p q ((hp _).mpr p) q (by linarith) (by linarith)
    exact ⟨l, r, h₁, h₂, ll, lr, rl.symm, rr⟩
  choose l r h₁ h₂ ll lr rl rr using charts
  obtain ⟨J, mid, off, left, right, fix⟩ := u.charted_corrections n c sep far l r
    (fun j => ⟨ll j, lr j, rl j, rr j⟩)
  refine ⟨J, mid, off, fix, ?_, fun j => ⟨l j, r j, h₁ j, h₂ j, left j, right j⟩⟩
  intro y
  by_cases ho : ∀ j, 3 * D ≤ |y - c j|
  · rw [off y ho]
  obtain ⟨j, hj⟩ := not_forall.mp ho
  obtain ⟨lo, hi⟩ := abs_lt.mp (lt_of_not_ge hj)
  by_cases h : |y - c j| ≤ D
  · rw [mid j y h]
    exact hp y
  rcases le_abs.mp (lt_of_not_ge h).le with e | e
  · rw [right j y ⟨by linarith, by linarith⟩]
    exact keep (h₂ j) y
  · rw [left j y ⟨by linarith, by linarith⟩]
    exact keep (h₁ j) y
theorem near_iff {t : Tile} (hd : 0 ≤ D) :
    Near t D x ↔ x ∈ Icc (t.lo - D) (t.hi + D) := by
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨l, r⟩ := abs_le.mp h
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · intro hx
    rcases le_or_gt x t.lo with h | h
    · exact ⟨t.lo, ⟨le_rfl, t.ordered⟩, abs_le.mpr ⟨by linarith, by linarith [hx.1]⟩⟩
    rcases le_or_gt t.hi x with k | k
    · exact ⟨t.hi, ⟨t.ordered, le_rfl⟩, abs_le.mpr ⟨by linarith [hx.2], by linarith⟩⟩
    · exact ⟨x, ⟨h.le, k.le⟩, by simpa using hd⟩
theorem Setup.request (u : Setup T A w base M H L D) {i : ι} {a b : ℝ} {J : Line} {n : ℕ}
    (hab : a < b) (hs : Dense S)
    (vary : ∀ y ∈ Ioo a b ∩ S, ∃ s t : ι → P, (∀ j, j ≠ i → s j = t j) ∧
      corrected J (eval (A s) w) n y ≠ corrected J (eval (A t) w) n y) :
    ∀ y ∈ Icc a b, Near (T i) D y := by
  let W := Icc ((T i).lo - D) ((T i).hi + D)
  have mv : Ioo a b ∩ S ⊆ W := by
    intro y hy
    obtain ⟨s, t, he, hm⟩ := vary y hy
    apply (near_iff (t := T i) u.radius_pos.le).mp
    by_contra h
    exact hm ((u.away h he).corrected_eq J n)
  have hin : Ioo a b ⊆ W :=
    (hs.open_subset_closure_inter isOpen_Ioo).trans (closure_minimal mv isClosed_Icc)
  have hclosed := closure_minimal hin (show IsClosed W from isClosed_Icc)
  rw [closure_Ioo hab.ne] at hclosed
  exact fun _ hy => (near_iff u.radius_pos.le).mpr (hclosed hy)
theorem request_avoids_cut {t : Tile} {a b c : ℝ} (hd : 0 ≤ D) (hab : a ≤ b)
    (near : ∀ y ∈ Icc a b, Near t D y) (far : ∀ y ∈ t.carrier, 2 * D < |y - c|) :
    b < c - D ∨ c + D < a := by
  by_contra! h
  have hx : max a (c - D) ∈ Icc a b := ⟨le_max_left _ _, max_le hab h.1⟩
  have he : |max a (c - D) - c| ≤ D := by
    apply abs_le.mpr
    exact ⟨by linarith [le_max_right a (c - D)],
      by linarith [max_le h.2 (show c - D ≤ c + D by linarith)]⟩
  obtain ⟨y, hy, hy'⟩ := near _ hx
  have hi := (abs_sub_le y _ c).trans (add_le_add hy' he)
  linarith [far y hy]
end
end K2179.Barriers
end

-- K2179.Baseline
section
namespace K2179.Baseline
open K2179.Recurrence K2179.Barriers
open K2179.LocalRules
open K2179.Localized (Site chart I₀ region Placed)
open K2179.Selectors (word word_eq)
noncomputable section
variable {ρ : Labels} {f g : Line} {M : ℝ} {r s : ℕ}
def RuleAt (ρ : Labels) (f : Line) (M : ℝ) (r : ℕ) : Prop :=
  ∀ (a b : ℤ) (x : ℝ), |x - (a : ℝ) / 2| ≤ M →
    (Straight ρ r a b →
      f (x + ((b : ℝ) - a) / 2) = f x + ((b : ℝ) - a) / 2) ∧
    (Reversed ρ r a b →
      f (((b : ℝ) + a) / 2 - x) = ((b : ℝ) + a) / 2 - f x)
structure Rule (ρ : Labels) (f : Line) : Prop where
  bounded : ∃ D : ℝ, 0 ≤ D ∧ ∀ x, |f x - x| ≤ D
  windows : ∀ M : ℝ, ∃ r : ℕ, RuleAt ρ f M r
theorem RuleAt.enlarge (h : RuleAt ρ f M r) (hs : r ≤ s) : RuleAt ρ f M s := by
  intro a b x hx
  obtain ⟨ht, hc⟩ := h a b x hx
  exact ⟨fun e => ht ⟨e.1, fun i hi => e.2 i (hi.trans hs)⟩,
    fun e => hc ⟨e.1, fun i hi => e.2 i (hi.trans hs)⟩⟩
theorem Rule.one (ρ : Labels) : Rule ρ 1 := by
  refine ⟨⟨0, le_rfl, fun x => ?_⟩, fun M => ⟨0, ?_⟩⟩
  · change |x - x| ≤ (0 : ℝ)
    simp
  · exact fun _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩
theorem Rule.mul (hf : Rule ρ f) (hg : Rule ρ g) : Rule ρ (f * g) := by
  obtain ⟨D, hD, hd⟩ := hf.bounded
  obtain ⟨E, hE, he⟩ := hg.bounded
  refine ⟨⟨D + E, add_nonneg hD hE, fun x => ?_⟩, ?_⟩
  · exact (abs_sub_le (f (g x)) (g x) x).trans (add_le_add (hd _) (he _))
  intro M
  obtain ⟨r, hr⟩ := hf.windows (E + M)
  obtain ⟨s, hs⟩ := hg.windows M
  refine ⟨max r s, ?_⟩
  intro a b x hx
  have hy := (abs_sub_le (g x) x ((a : ℝ) / 2)).trans (add_le_add (he x) hx)
  obtain ⟨tf, cf⟩ := hr.enlarge (le_max_left r s) a b (g x) hy
  obtain ⟨tg, cg⟩ := hs.enlarge (le_max_right r s) a b x hx
  constructor
  · intro e
    change f (g _) = f (g x) + _
    rw [tg e, tf e]
  · intro e
    change f (g _) = _ - f (g x)
    rw [cg e, cf e]
theorem Rule.inv (hf : Rule ρ f) : Rule ρ f⁻¹ := by
  obtain ⟨D, hD, hd⟩ := hf.bounded
  have hi := inv_displacement hd
  refine ⟨⟨D, hD, hi⟩, ?_⟩
  intro M
  obtain ⟨r, hr⟩ := hf.windows (D + M)
  refine ⟨r, ?_⟩
  intro a b x hx
  have hy := (abs_sub_le (f⁻¹ x) x ((a : ℝ) / 2)).trans (add_le_add (hi x) hx)
  obtain ⟨ht, hc⟩ := hr a b (f⁻¹ x) hy
  have cancel (z : ℝ) : f (f⁻¹ z) = z := f.apply_symm_apply z
  constructor
  · intro e
    apply f.injective
    rw [cancel, ht e, cancel]
  · intro e
    apply f.injective
    rw [cancel, hc e, cancel]
variable {α : Type*} {F : α → Line} {w : List α} {x : ℝ}
theorem Rule.signed (hF : ∀ i, Rule ρ (F i)) (σ : α → Bool) (i : α) :
    Rule ρ (signed σ F i) := by
  unfold Barriers.signed
  split
  · exact (hF i).inv
  · exact hF i
theorem Rule.eval (hF : ∀ i, Rule ρ (F i)) (w : List α) : Rule ρ (eval F w) := by
  induction w with
  | nil => exact Rule.one ρ
  | cons a t ih => exact (hF a).mul ih
theorem word_budget (hF : ∀ i, Rule ρ (F i)) (w : List α) :
    ∃ L : ℝ, 0 ≤ L ∧ Budget F w L := by
  have bounds (u : List α) : ∃ D : ℝ, 0 ≤ D ∧ ∀ i ∈ u, ∀ z, |F i z - z| ≤ D := by
    induction u with
    | nil => exact ⟨0, le_rfl, by simp⟩
    | cons a t ih =>
      obtain ⟨D, hD, hd⟩ := (hF a).bounded
      obtain ⟨E, _, he⟩ := ih
      refine ⟨max D E, hD.trans (le_max_left _ _), ?_⟩
      intro i hi z
      rcases List.mem_cons.mp hi with rfl | hi
      · exact (hd z).trans (le_max_left _ _)
      · exact (he i hi z).trans (le_max_right _ _)
  obtain ⟨D, hD, hd⟩ := bounds w
  exact ⟨w.length * D, mul_nonneg (Nat.cast_nonneg _) hD, budget_of_letters hD hd le_rfl⟩
theorem word_windows (hF : ∀ i, Rule ρ (F i)) (w : List α) (M : ℝ) :
    ∃ r : ℕ, ∀ i ∈ w, RuleAt ρ (F i) M r := by
  induction w with
  | nil => exact ⟨0, by simp⟩
  | cons a t ih =>
    obtain ⟨r, hr⟩ := (hF a).windows M
    obtain ⟨s, hs⟩ := ih
    refine ⟨max r s, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hr.enlarge (le_max_left _ _)
    · exact (hs i hi).enlarge (le_max_right _ _)
theorem trajectory_copies (hρ : QuasiPeriodic ρ) (hF : ∀ i, Rule ρ (F i))
    {L : ℝ} (hL : Budget F w L) (x : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ a : ℝ, ∃ t c : ℝ,
      x + t ∈ Set.Icc a (a + R) ∧ c - x ∈ Set.Icc a (a + R) ∧
      Copy F w x (fun y => y + t) ∧ Copy F w x (fun y => c - y) := by
  obtain ⟨r, hr⟩ := word_windows hF w (L + |x|)
  have step (p : List α) (i : α) (q : List α) (e : p ++ (i :: q) = w) (j : ℤ) :=
    hr i (by rw [← e]; simp) 0 j (eval F q x) (by
      have h := hL x (p ++ [i]) q (by simpa using e)
      simpa using (abs_sub_le (eval F q x) x 0).trans
        (add_le_add h (le_refl |x - 0|)))
  apply hρ.real_copies r x (fun t => Copy F w x (fun y => y + t))
    (fun c => Copy F w x (fun y => c - y))
  · intro j hj p i q e
    simpa using (step p i q e j).1 hj
  · intro j hj p i q e
    simpa using (step p i q e j).2 hj
theorem witnesses (hρ : QuasiPeriodic ρ) (hF : ∀ i, Rule ρ (F i))
    (hm : eval F w x ≠ x) :
    ∃ H : ℝ, 0 < H ∧ Witnesses F w H := by
  obtain ⟨L, hL, budget⟩ := word_budget hF w
  obtain ⟨R, hR, copies⟩ := trajectory_copies hρ hF budget x
  exact ⟨R + 2 * L + 1, by linarith, witnesses_of_copies budget hm copies (by linarith)⟩
theorem signed_witnesses (hρ : QuasiPeriodic ρ) (hF : ∀ i, Rule ρ (F i))
    (σ : α → Bool) (hm : eval (signed σ F) w x ≠ x) :
    ∃ H : ℝ, 0 < H ∧ Witnesses (signed σ F) w H :=
  witnesses hρ (Rule.signed hF σ) hm
theorem free_witnesses (hρ : QuasiPeriodic ρ) (hF : ∀ i, Rule ρ (F i))
    {u : List (α × Bool)} (hm : FreeGroup.lift F (FreeGroup.mk u) x ≠ x) :
    ∃ H : ℝ, 0 < H ∧
      Witnesses (signed (fun i : α × Bool => !i.2) (fun i => F i.1)) u H := by
  apply signed_witnesses (w := u) (x := x) hρ (fun i : α × Bool => hF i.1)
  rwa [eval_free]
variable {C : Set Site} {a b : ℤ} {N : ℕ}
private theorem reverse_swap (h : Reversed ρ r a b) : Reversed ρ r b a := by
  refine ⟨h.1.symm, ?_⟩
  intro i hi
  have e := h.2 (-i) (by omega)
  rw [show a + -i = a - i by omega, show b - -i = b + i by omega] at e
  rw [e, Bool.not_not]
private theorem straight_words (h : Straight ρ r a b) (d : Bool) :
    word ρ r ⟨a, d⟩ = word ρ r ⟨b, d⟩ := by
  cases d
  · refine word_eq.mpr ⟨h.1, ?_⟩
    intro i hi
    simpa [Selectors.sign, sub_eq_add_neg] using congrArg Bool.not (h.2 (-i) (by omega))
  · exact straight_iff_frontWord.mp h
private theorem reverse_words (h : Reversed ρ r a b) (d : Bool) :
    word ρ r ⟨a, d⟩ = word ρ r ⟨b, !d⟩ := by
  cases d
  · exact (reversed_iff_backWord.mp (reverse_swap h)).symm
  · exact reversed_iff_backWord.mp h
private def Carries (C : Set Site) (φ : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ p ∈ C, ∀ t ∈ I₀, chart p t = x →
    ∃ q ∈ C, ∀ u : ℝ, chart q u = φ (chart p u)
private theorem placed_transport (h : Placed C I₀ f g) {φ ψ : ℝ → ℝ}
    (hx : Carries C φ x) (hy : Carries C ψ (φ x)) (hc : ψ (φ x) = x) :
    g (φ x) = φ (g x) := by
  by_cases hs : x ∈ region C I₀
  · obtain ⟨p, hp, t, ht, rfl⟩ := hs
    obtain ⟨q, hq, e⟩ := hx p hp t ht rfl
    rw [h.inside p hp t ht, ← e t, h.inside q hq t ht, e]
  · rw [h.outside x hs]
    apply h.outside
    rintro ⟨p, hp, t, ht, he⟩
    obtain ⟨q, hq, e⟩ := hy p hp t ht he
    exact hs ⟨q, hq, t, ht, (e t).trans ((congrArg ψ he).trans hc)⟩
private theorem close_center (hN : 2 * M + 4 ≤ (N : ℝ))
    (hx : |x - (a : ℝ) / 2| ≤ M) {p : Site} {t : ℝ}
    (ht : t ∈ I₀) (e : chart p t = x) : (2 * p.1 - a).natAbs ≤ N := by
  change -2 < t ∧ t < 2 at ht
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  have hp : (p.1 : ℝ) - 2 < x ∧ x < (p.1 : ℝ) + 2 := by
    unfold chart at e
    split at e <;> constructor <;> linarith [ht.1, ht.2]
  have lo : -(N : ℤ) ≤ 2 * p.1 - a := by
    exact_mod_cast (show -(N : ℝ) ≤ 2 * (p.1 : ℝ) - a by linarith [hp.2])
  have hi : 2 * p.1 - a ≤ (N : ℤ) := by
    exact_mod_cast (show 2 * (p.1 : ℝ) - a ≤ (N : ℝ) by linarith [hp.1])
  omega
private theorem carries_straight (hw : WindowRule ρ r C) (hN : 2 * M + 4 ≤ (N : ℝ))
    (hx : |x - (a : ℝ) / 2| ≤ M) (e : Straight ρ (r + N) a b) :
    Carries C (fun z => z + ((b : ℝ) - a) / 2) x := by
  intro p hp t ht he
  have hnear := close_center hN hx ht he
  have parity := e.1
  let k := (b - a) / 2
  have hk : 2 * k = b - a := by dsimp [k]; omega
  have hkr : 2 * (k : ℝ) = (b : ℝ) - a := by exact_mod_cast hk
  have st : Straight ρ r (2 * p.1) (2 * (p.1 + k)) := by
    refine ⟨by omega, ?_⟩
    intro i hi
    have eq := e.2 (2 * p.1 - a + i) (by omega)
    rw [show a + (2 * p.1 - a + i) = 2 * p.1 + i by omega,
        show b + (2 * p.1 - a + i) = 2 * (p.1 + k) + i by omega] at eq
    exact eq
  refine ⟨(p.1 + k, p.2), (hw p (p.1 + k, p.2) (straight_words st p.2)).mp hp, ?_⟩
  intro u
  simp only [chart, Int.cast_add]
  linarith
private theorem carries_reverse (hw : WindowRule ρ r C) (hN : 2 * M + 4 ≤ (N : ℝ))
    (hx : |x - (a : ℝ) / 2| ≤ M) (e : Reversed ρ (r + N) a b) :
    Carries C (fun z => ((b : ℝ) + a) / 2 - z) x := by
  intro p hp t ht he
  have hnear := close_center hN hx ht he
  have parity := e.1
  let k := (b + a) / 2
  have hk : 2 * k = b + a := by dsimp [k]; omega
  have hkr : 2 * (k : ℝ) = (b : ℝ) + a := by exact_mod_cast hk
  have rev : Reversed ρ r (2 * p.1) (2 * (k - p.1)) := by
    refine ⟨by omega, ?_⟩
    intro i hi
    have eq := e.2 (2 * p.1 - a + i) (by omega)
    rw [show a + (2 * p.1 - a + i) = 2 * p.1 + i by omega,
        show b - (2 * p.1 - a + i) = 2 * (k - p.1) - i by omega] at eq
    exact eq
  refine ⟨(k - p.1, !p.2), (hw p (k - p.1, !p.2) (reverse_words rev p.2)).mp hp, ?_⟩
  intro u
  cases hd : p.2 <;> simp [chart, hd] <;> linarith
theorem placed_ruleAt (hw : WindowRule ρ r C) (h : Placed C I₀ f g)
    (hN : 2 * M + 4 ≤ (N : ℝ)) : RuleAt ρ g M (r + N) := by
  intro a b x hx
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  constructor
  · intro e
    have es : Straight ρ (r + N) b a := ⟨e.1.symm, fun i hi => (e.2 i hi).symm⟩
    have hy : |x + ((b : ℝ) - a) / 2 - (b : ℝ) / 2| ≤ M :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact placed_transport h (carries_straight hw hN hx e)
      (carries_straight hw hN hy es) (by ring)
  · intro e
    have hy : |((b : ℝ) + a) / 2 - x - (b : ℝ) / 2| ≤ M :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact placed_transport h (carries_reverse hw hN hx e)
      (carries_reverse hw hN hy (reverse_swap e)) (by ring)
theorem placed_bound (h : Placed C I₀ f g) (x : ℝ) : |g x - x| ≤ 4 := by
  by_cases hs : x ∈ region C I₀
  · obtain ⟨p, hp, t, ht, rfl⟩ := hs
    have hu := h.supp.maps ht
    change -2 < t ∧ t < 2 at ht
    change -2 < f t ∧ f t < 2 at hu
    rw [h.inside p hp t ht]
    unfold chart
    split <;> apply abs_le.mpr <;> constructor <;> linarith [ht.1, ht.2, hu.1, hu.2]
  · rw [h.outside x hs]
    norm_num
theorem placed_rule (hw : WindowRule ρ r C) (h : Placed C I₀ f g) : Rule ρ g := by
  refine ⟨⟨4, by norm_num, placed_bound h⟩, ?_⟩
  intro M
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M + 4)
  exact ⟨r + N, placed_ruleAt hw h hN.le⟩
variable {H : Subgroup Line} {ι : Type*} {b₀ : ι → Line} {B : Window r × ι → Line}
theorem generator_rule (fam : GeneratorFamily ρ r H b₀ B) (i : Window r × ι) :
    Rule ρ (B i) := by
  rcases i with ⟨a, j⟩
  have hw : WindowRule ρ r (locations ρ a) := by
    intro p q he
    change (word ρ r (doubled p) = a ↔ word ρ r (doubled q) = a)
    rw [he]
  exact placed_rule hw (fam.placed a j)
end
end K2179.Baseline
end

-- K2179.Inward
section
namespace K2179.Split
open K2179.Insert K2179.Charts
noncomputable section
variable {x y : X} {f g : Pair} {u v : Word}
@[simp] theorem project_low : project low = 0 := Subtype.ext value_low
@[simp] theorem project_high : project high = 1 := Subtype.ext value_high
theorem put_low_value (u : Word) : value (put u low) = origin u := rfl
theorem put_high_value (u : Word) : value (put u high) = origin u + scale u := by
  rw [value_put, value_high, mul_one]
theorem earlier_iff_map (hf : Valid f) (b : Bool) :
    Earlier (f b x) (f b y) ↔ Earlier x y := by
  refine ⟨fun h => ?_, hf.inc b x y⟩
  have e := hf.inc (!b) _ _ h
  rwa [hf.undo b, hf.undo b] at e
theorem fiber_iff_map (hf : Valid f) (b : Bool) :
    value (f b x) = value (f b y) ↔ value x = value y := by
  refine ⟨fun h => ?_, preserves_fiber hf b⟩
  have e := preserves_fiber hf (!b) h
  rwa [hf.undo b, hf.undo b] at e
theorem mem_cylinder_iff (u : Word) (x : X) :
    x ∈ Set.range (put u) ↔ ¬ Earlier x (put u low) ∧ ¬ Earlier (put u high) x := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [earlier_put, earlier_put]
    constructor
    · intro h
      linarith [value_low, (earlier_bounds h).2.2]
    · intro h
      linarith [value_high, (earlier_bounds h).2.1]
  rintro ⟨hl, hr⟩
  by_contra hn
  have ne : x ≠ put u low := fun h => hn ⟨low, h.symm⟩
  have he := (earlier_total ne).resolve_left hl
  have no : ¬ ∃ y, x = put u y := by
    rintro ⟨y, hy⟩
    exact hn ⟨y, hy.symm⟩
  exact hr ((earlier_replace no high).1.mp he)
theorem inward_low (u : Word) : ¬ LeftAddress (put u low) := by
  rintro ⟨y, he, hv⟩
  have lt : value (put u low) < value (put u high) :=
    (value_put_lt u).mpr (by rw [value_low, value_high]; exact zero_lt_one)
  have mem : y ∈ Set.range (put u) := by
    apply (mem_cylinder_iff u y).mpr
    exact ⟨earlier_asymm he, fun h => by linarith [(earlier_bounds h).1]⟩
  obtain ⟨z, rfl⟩ := mem
  rw [earlier_put] at he
  have v := (value_put_eq u).mp hv
  linarith [value_low, (earlier_bounds he).2.2]
def RightAddress (x : X) : Prop := ∃ y, Earlier y x ∧ value y = value x
theorem inward_high (u : Word) : ¬ RightAddress (put u high) := by
  rintro ⟨y, he, hv⟩
  have lt : value (put u low) < value (put u high) :=
    (value_put_lt u).mpr (by rw [value_low, value_high]; exact zero_lt_one)
  have mem : y ∈ Set.range (put u) := by
    apply (mem_cylinder_iff u y).mpr
    exact ⟨fun h => by linarith [(earlier_bounds h).1], earlier_asymm he⟩
  obtain ⟨z, rfl⟩ := mem
  rw [earlier_put] at he
  have v := (value_put_eq u).mp hv
  linarith [value_high, (earlier_bounds he).2.1]
theorem map_inward_low (hf : Valid f) (b : Bool)
    (h : value (f b (put u low)) = value (put v low)) :
    f b (put u low) = put v low := by
  have nl : ¬ LeftAddress (f b (put u low)) := by
    rintro ⟨z, he, hv⟩
    have el := hf.inc (!b) _ _ he
    have vl := preserves_fiber hf (!b) hv
    rw [hf.undo b] at el vl
    exact inward_low u ⟨_, el, vl⟩
  exact address_ext (project_eq.mpr h) (iff_of_false nl (inward_low v))
theorem map_inward_high (hf : Valid f) (b : Bool)
    (h : value (f b (put u high)) = value (put v high)) :
    f b (put u high) = put v high := by
  have nr : ¬ RightAddress (f b (put u high)) := by
    rintro ⟨z, he, hv⟩
    have el := hf.inc (!b) _ _ he
    have vl := preserves_fiber hf (!b) hv
    rw [hf.undo b] at el vl
    exact inward_high u ⟨_, el, vl⟩
  by_contra hn
  rcases earlier_total hn with h' | h'
  · exact inward_high v ⟨_, h', h⟩
  · exact nr ⟨_, h', h.symm⟩
theorem maps_cylinder_iff (hf : Valid f) (b : Bool)
    (hl : value (f b (put u low)) = value (put v low))
    (hr : value (f b (put u high)) = value (put v high)) (x : X) :
    f b x ∈ Set.range (put v) ↔ x ∈ Set.range (put u) := by
  rw [mem_cylinder_iff, mem_cylinder_iff, ← map_inward_low hf b hl,
    ← map_inward_high hf b hr, earlier_iff_map hf b, earlier_iff_map hf b]
theorem image_put_of_values (hf : Valid f) (b : Bool)
    (hl : value (f b (put u low)) = value (put v low))
    (hr : value (f b (put u high)) = value (put v high)) :
    f b '' Set.range (put u) = Set.range (put v) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (maps_cylinder_iff hf b hl hr _).mpr hz
  · intro hx
    have h : f b (f (!b) x) = x := by simpa only [Bool.not_not] using hf.undo (!b) x
    refine ⟨f (!b) x, (maps_cylinder_iff hf b hl hr _).mp ?_, h⟩
    rwa [h]
theorem image_put (hf : Valid f)
    (hl : descend hf (cylinder u 0) = cylinder v 0)
    (hr : descend hf (cylinder u 1) = cylinder v 1) :
    f false '' Set.range (put u) = Set.range (put v) := by
  rw [← project_low, cylinder_project, cylinder_project, descend_project] at hl
  rw [← project_high, cylinder_project, cylinder_project, descend_project] at hr
  exact image_put_of_values hf false (project_eq.mp hl) (project_eq.mp hr)
theorem lift_call (hf : Valid f) (hg : Valid g)
    (h : ∀ t, descend hf (cylinder u t) = cylinder v (descend hg t)) (x : X) :
    f false (put u x) = put v (g false x) := by
  have vals : ∀ z, value (f false (put u z)) = value (put v (g false z)) := by
    intro z
    have hz := h (project z)
    rw [cylinder_project, descend_project, descend_project, cylinder_project] at hz
    exact project_eq.mp hz
  have lowVal := vals low
  have highVal := vals high
  rw [low_fixed hg] at lowVal
  rw [high_fixed hg] at highVal
  obtain ⟨y, hy⟩ := (maps_cylinder_iff hf false lowVal highVal (put u x)).mpr ⟨x, rfl⟩
  let z := g true y
  have gz : g false z = y := hg.undo true y
  have ez : value (f false (put u z)) = value (f false (put u x)) := by
    rw [vals z, gz, hy]
  by_contra hn
  rcases earlier_total hn with he | he
  · have hl : Earlier z x := (earlier_iff_map hg false).mp (by
      rw [gz]
      exact (earlier_put v _ _).mp (by rwa [hy]))
    have hs := hf.inc false _ _ ((earlier_put u z x).mpr hl)
    exact no_middle (earlier_trans hs he) (ez.trans (vals x)) hs he
  · have hr : Earlier x z := (earlier_iff_map hg false).mp (by
      rw [gz]
      exact (earlier_put v _ _).mp (by rwa [hy]))
    have hs := hf.inc false _ _ ((earlier_put u x z).mpr hr)
    exact no_middle (earlier_trans he hs) ((vals x).symm.trans ez.symm) he hs
theorem image_put_on_line (p : orderPerm)
    (hl : toLine p (origin u) = origin v)
    (hr : toLine p (origin u + scale u) = origin v + scale v) :
    p.val '' Set.range (put u) = Set.range (put v) := by
  apply image_put_of_values (fromPerm_valid p) false
  · change value (p.val (put u low)) = value (put v low)
    rw [← toLine_value, put_low_value, put_low_value, hl]
  · change value (p.val (put u high)) = value (put v high)
    rw [← toLine_value, put_high_value, put_high_value, hr]
theorem lift_call_on_line (p q : orderPerm)
    (h : ∀ t : unitInterval, toLine p (origin u + scale u * (t : ℝ)) =
      origin v + scale v * toLine q (t : ℝ)) (x : X) :
    p.val (put u x) = put v (q.val x) := by
  apply lift_call (fromPerm_valid p) (fromPerm_valid q) _ x
  intro t
  apply Subtype.ext
  change (toUnit p (cylinder u t) : ℝ) = (cylinder v (toUnit q t) : ℝ)
  rw [cylinder_affine, ← extend_in, ← extend_in, cylinder_affine]
  exact h t
end
end K2179.Split
end

-- K2179.DyadicPL
section
namespace K2179.DyadicPL
open K2179.Insert K2179.Charts K2179.Split
noncomputable section
inductive PL (f : ℝ → ℝ) : ℝ → ℝ → Prop
  | affine {a b : ℝ} (k : ℤ) (c : ℝ) (hc : c ∈ dyad)
      (eq : ∀ x ∈ Set.Icc a b, f x = (2 : ℝ)^k * x + c) : PL f a b
  | glue {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) (hm : m ∈ dyad)
      (left : PL f a m) (right : PL f m b) : PL f a b
def Global (f : ℝ → ℝ) : Prop := ∀ a b, PL f a b
variable {a b c d u v x : ℝ} {f g : ℝ → ℝ}
theorem PL.preserves (h : PL f a b) (hx : x ∈ Set.Icc a b) : f x ∈ dyad ↔ x ∈ dyad := by
  induction h with
  | affine k w hw eq =>
    rw [eq _ hx]
    constructor
    · intro hy
      have h' := dyad.mul_mem (two_pow (-k)) (dyad.sub_mem hy hw)
      rw [add_sub_cancel_right, zpow_neg, inv_mul_cancel_left₀ (by positivity)] at h'
      exact h'
    · exact fun hy => dyad.add_mem (dyad.mul_mem (two_pow k) hy) hw
  | @glue a m b ham hmb hm l r ih₁ ih₂ =>
    rcases le_total x m with h'|h'
    · exact ih₁ ⟨hx.1, h'⟩
    · exact ih₂ ⟨h', hx.2⟩
theorem PL.congr (h : PL f a b) (he : Set.EqOn f g (Set.Icc a b)) : PL g a b := by
  induction h with
  | affine k w hw eq =>
    exact .affine k w hw fun x hx => (he hx).symm.trans (eq x hx)
  | glue ham hmb hm l r ih₁ ih₂ =>
    exact .glue ham hmb hm (ih₁ fun _ hx => he ⟨hx.1, hx.2.trans hmb⟩)
      (ih₂ fun _ hx => he ⟨ham.trans hx.1, hx.2⟩)
theorem PL.restrict (h : PL f a b) (hau : a ≤ u) (hvb : v ≤ b) : PL f u v := by
  induction h generalizing u v with
  | affine k w hw eq =>
    exact .affine k w hw fun x hx => eq x ⟨hau.trans hx.1, hx.2.trans hvb⟩
  | @glue a m b ham hmb hm l r ih₁ ih₂ =>
    rcases le_total v m with e|e
    · exact ih₁ hau e
    rcases le_total m u with h'|h'
    · exact ih₂ h' hvb
    exact .glue h' e hm (ih₁ hau le_rfl) (ih₂ le_rfl hvb)
theorem PL.fixed (he : ∀ x ∈ Set.Icc a b, f x = x) : PL f a b :=
  .affine 0 0 dyad.zero_mem fun x hx => by simpa using he x hx
theorem PL.post (h : PL f a b) (k : ℤ) (w : ℝ) (hw : w ∈ dyad) :
    PL (fun x => (2 : ℝ)^k * f x + w) a b := by
  induction h with
  | affine i z hz eq =>
    refine .affine (k + i) (2^k * z + w) (dyad.add_mem (dyad.mul_mem (two_pow k) hz) hw) ?_
    intro x hx
    rw [eq _ hx, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  | glue ham hmb hm l r ih₁ ih₂ => exact .glue ham hmb hm ih₁ ih₂
variable {j k : Line}
theorem PL.pull (hg : PL g c d) (j : Line) (hj : PL j (j.symm c) (j.symm d)) :
    PL (g ∘ j) (j.symm c) (j.symm d) := by
  induction hg with
  | @affine c d i w hw eq =>
    apply (hj.post i w hw).congr
    intro x hx
    exact (eq (j x) ⟨by simpa using j.monotone hx.1, by simpa using j.monotone hx.2⟩).symm
  | @glue c m d hcm hmd hm l r ih₁ ih₂ =>
    have h₁ := j.symm.monotone hcm
    have h₂ := j.symm.monotone hmd
    have hm' : j.symm m ∈ dyad := (hj.preserves ⟨h₁,h₂⟩).mp (by simpa using hm)
    exact .glue h₁ h₂ hm' (ih₁ (hj.restrict le_rfl h₂)) (ih₂ (hj.restrict h₁ le_rfl))
theorem PL.comp (hg : PL g (j a) (j b)) (hj : PL j a b) : PL (g ∘ j) a b := by
  simpa only [OrderIso.symm_apply_apply] using
    hg.pull j (by simpa only [OrderIso.symm_apply_apply] using hj)
theorem PL.inverse (hj : PL j a b) : PL j.symm (j a) (j b) := by
  induction hj with
  | @affine a b i w hw eq =>
    refine .affine (-i) (-(2^(-i) * w)) (dyad.neg_mem (dyad.mul_mem (two_pow _) hw)) ?_
    intro x hx
    have h' := eq (j.symm x) ⟨by simpa using j.symm.monotone hx.1,
      by simpa using j.symm.monotone hx.2⟩
    rw [OrderIso.apply_symm_apply] at h'
    calc
      _ = (2 : ℝ)^(-i) * (2^i * j.symm x) := by
        rw [zpow_neg, inv_mul_cancel_left₀ (by positivity)]
      _ = _ := by rw [← sub_eq_of_eq_add h']; ring
  | glue ham hmb hm l r ih₁ ih₂ =>
    exact .glue (j.monotone ham) (j.monotone hmb)
      ((l.preserves ⟨ham,le_rfl⟩).mpr hm) ih₁ ih₂
theorem Global.preserves (h : Global f) (x : ℝ) : f x ∈ dyad ↔ x ∈ dyad :=
  (h x x).preserves ⟨le_rfl, le_rfl⟩
theorem Global.comp (hg : Global g) (hj : Global j) : Global (g ∘ j) :=
  fun a b => (hg (j a) (j b)).comp (hj a b)
theorem Global.inverse (hj : Global j) : Global j.symm := by
  intro a b
  simpa only [OrderIso.apply_symm_apply] using (hj (j.symm a) (j.symm b)).inverse
theorem Global.mul (hk : Global k) (hj : Global j) : Global ⇑(k * j) := hk.comp hj
theorem Global.inv (hj : Global j) : Global ⇑(j⁻¹) := hj.inverse
theorem twoPieces (h : TwoPieces j) : Global j := by
  obtain ⟨n, t, u, v, ht, hu, hv, hl, hr⟩ := h
  intro a b
  have left {x y : ℝ} (hy : y ≤ t) : PL j x y :=
    .affine (n+1) u hu fun z hz => hl _ (hz.2.trans hy)
  have right {x y : ℝ} (hx : t ≤ x) : PL j x y :=
    .affine n v hv fun z hz => hr _ (hx.trans hz.1)
  rcases le_total b t with hb|hb
  · exact left hb
  rcases le_total t a with ha|ha
  · exact right ha
  exact .glue ha hb ht (left le_rfl) (right le_rfl)
theorem PL.extend_fixed (h : PL f a b) (hab : a ≤ b) (ha : a ∈ dyad) (hb : b ∈ dyad)
    (hl : ∀ x, x ≤ a → f x = x) (hr : ∀ x, b ≤ x → f x = x) : Global f := by
  intro u v
  have h₁ : PL f (min u a) a := .fixed fun x hx => hl x hx.2
  have h₂ : PL f b (max b v) := .fixed fun x hx => hr x hx.1
  exact (PL.glue (min_le_right u a) (hab.trans (le_max_left b v)) ha h₁
    (.glue hab (le_max_left b v) hb h h₂)).restrict (min_le_left u a) (le_max_right b v)
def Grid (n : ℕ) (x : ℝ) : Prop := ∃ z : ℤ, (2 : ℝ)^n * x = z
theorem Grid.raise {m n : ℕ} (h : Grid n x) (e : n ≤ m) : Grid m x := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le e
  refine ⟨z * 2^i, ?_⟩
  push_cast
  rw [pow_add, ← hz]
  ring
theorem grid_origin (u : Word) : Grid u.length (origin u) := by
  induction u with
  | nil => exact ⟨0, by simp [origin, put]⟩
  | cons a u ih =>
    obtain ⟨z, hz⟩ := ih
    have h : origin (a :: u) = ((if a then 1 else 0) + origin u) / 2 :=
      value_cons a (put u low)
    cases a
    · refine ⟨z, ?_⟩
      rw [h, List.length_cons, pow_succ]
      norm_num
      linarith
    · refine ⟨z + 2^u.length, ?_⟩
      rw [h, List.length_cons, pow_succ]
      norm_num
      linarith
theorem grid_avoids (u : Word) (hx : Grid u.length x) :
    origin u + scale u ≤ x ∨ x ≤ origin u := by
  obtain ⟨z,hz⟩ := grid_origin u
  obtain ⟨w,hw⟩ := hx
  have hp : 0 < (2 : ℝ)^u.length := by positivity
  by_cases e : w ≤ z
  · right
    apply le_of_mul_le_mul_left _ hp
    rw [hw,hz]
    exact_mod_cast e
  left
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add, hz, hw, scale, mul_inv_cancel₀ hp.ne']
  exact_mod_cast (show z + 1 ≤ w by omega)
theorem grid_cell (n : ℕ) (hx : Grid n x) (h₀ : 0 ≤ x) (h₁ : x < 1) :
    ∃ u : Word, u.length = n ∧ origin u = x := by
  induction n generalizing x with
  | zero =>
    obtain ⟨z, hz⟩ := hx
    simp only [pow_zero, one_mul] at hz
    rw [hz] at h₀ h₁ ⊢
    have hz₀ : 0 ≤ z := by exact_mod_cast h₀
    have hz₁ : z < 1 := by exact_mod_cast h₁
    have : z = 0 := by omega
    exact ⟨[], rfl, by simp [this, origin, put]⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := hx
    rw [pow_succ] at hz
    rcases lt_or_ge (2 * x) 1 with h|h
    · have hc : Grid n (2*x) := ⟨z, by rw [← mul_assoc, hz]⟩
      obtain ⟨u,hu,eu⟩ := ih hc (by linarith) h
      refine ⟨false :: u, by simp [hu], ?_⟩
      rw [show origin (false :: u) = ((if false then 1 else 0) + origin u)/2 from
        value_cons false (put u low), eu]
      norm_num
    · have hc : Grid n (2*x-1) := by
        refine ⟨z - 2^n, ?_⟩
        push_cast
        rw [mul_sub, ← mul_assoc, hz, mul_one]
      obtain ⟨u,hu,eu⟩ := ih hc (by linarith) (by linarith)
      refine ⟨true :: u, by simp [hu], ?_⟩
      rw [show origin (true :: u) = ((if true then 1 else 0) + origin u)/2 from
        value_cons true (put u low), eu]
      norm_num
theorem scale_zpow (u : Word) : scale u = (2 : ℝ)^(-(u.length : ℤ)) := by
  rw [zpow_neg, zpow_natCast]
  rfl
theorem deep_affine (i : ℤ) (w : ℝ) (hw : w ∈ dyad)
    (eq : ∀ x ∈ Set.Icc a b, f x = (2 : ℝ)^i * x + w)
    (hr : Set.MapsTo f (Set.Icc a b) (Set.Icc 0 1)) :
    ∃ n : ℕ, ∀ u : Word, n ≤ u.length → cell u ⊆ Set.Icc a b →
      ∃ v : Word, ∀ t : unitInterval, f (origin u + scale u * (t : ℝ)) =
        origin v + scale v * (t : ℝ) := by
  obtain ⟨d,hd⟩ : ∃ d, Grid d w := denominator hw
  refine ⟨d + i.toNat, ?_⟩
  intro u hu hsub
  let m := ((u.length : ℤ) - i).toNat
  have hm : (m : ℤ) = (u.length : ℤ) - i := by unfold m; omega
  have hd' : d ≤ m := by omega
  have hpow : (2 : ℝ)^m * 2^i = 2^u.length := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hm, sub_add_cancel,
      zpow_natCast]
  have hs : (2 : ℝ)^i * scale u = ((2 : ℝ)^m)⁻¹ := by
    rw [scale_zpow, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show i + -(u.length : ℤ) = -(m : ℤ) by omega, zpow_neg, zpow_natCast]
  have grid : Grid m (f (origin u)) := by
    obtain ⟨z,hz⟩ := grid_origin u
    obtain ⟨z',hz'⟩ := hd.raise hd'
    refine ⟨z + z', ?_⟩
    rw [eq _ (hsub ⟨le_rfl, le_add_of_nonneg_right (scale_pos u).le⟩),
      mul_add, ← mul_assoc, hpow, hz, hz', Int.cast_add]
  have h₀ : origin u ∈ Set.Icc a b :=
    hsub ⟨le_rfl, le_add_of_nonneg_right (scale_pos u).le⟩
  have h₁ : origin u + scale u ∈ Set.Icc a b :=
    hsub ⟨le_add_of_nonneg_right (scale_pos u).le, le_rfl⟩
  have lt : f (origin u) < 1 := by
    apply lt_of_lt_of_le _ (hr h₁).2
    rw [eq _ h₀, eq _ h₁]
    linarith [mul_pos (show 0 < (2 : ℝ)^i by positivity) (scale_pos u)]
  obtain ⟨v, hv, ev⟩ := grid_cell m grid (hr h₀).1 lt
  refine ⟨v, fun t => ?_⟩
  have ht := cell_mem u t
  rw [cylinder_affine] at ht
  rw [ev, show scale v = ((2 : ℝ)^m)⁻¹ by rw [scale, hv], ← hs, eq _ h₀, eq _ (hsub ht)]
  ring
theorem PL.deep (h : PL f a b) (hr : Set.MapsTo f (Set.Icc a b) (Set.Icc 0 1)) :
    ∃ n : ℕ, ∀ u : Word, n ≤ u.length → cell u ⊆ Set.Icc a b →
      ∃ v : Word, ∀ t : unitInterval, f (origin u + scale u * (t : ℝ)) =
        origin v + scale v * (t : ℝ) := by
  induction h with
  | affine i w hw eq => exact deep_affine i w hw eq hr
  | @glue a m b ham hmb hm l r ih₁ ih₂ =>
    obtain ⟨d,hd⟩ : ∃ d, Grid d m := denominator hm
    obtain ⟨n₁,h₁⟩ := ih₁ fun _ hx => hr ⟨hx.1, hx.2.trans hmb⟩
    obtain ⟨n₂,h₂⟩ := ih₂ fun _ hx => hr ⟨ham.trans hx.1, hx.2⟩
    refine ⟨max d (max n₁ n₂), ?_⟩
    intro u hu hsub
    rcases grid_avoids u (hd.raise (by omega)) with h'|h'
    · exact h₁ u (by omega) fun _ hx => ⟨(hsub hx).1, hx.2.trans h'⟩
    · exact h₂ u (by omega) fun _ hx => ⟨h'.trans hx.1, (hsub hx).2⟩
theorem cell_in_unit (u : Word) : cell u ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  obtain ⟨t,rfl⟩ := cell_surj u hx
  exact (cylinder u t).property
theorem toLine_maps (p : orderPerm) :
    Set.MapsTo (toLine p) (Set.Icc 0 1) (Set.Icc 0 1) := by
  intro x hx
  obtain ⟨z,rfl⟩ := value_onto hx
  rw [toLine_value]
  exact value_bounds _
theorem mem_of_pl {p : orderPerm} (h : PL (toLine p) 0 1) : p.val ∈ Rotations.F := by
  obtain ⟨n,hn⟩ := h.deep (toLine_maps p)
  refine Perfect.mem_iff.mpr ⟨p.property, n, ?_⟩
  intro u hu
  obtain ⟨v,hv⟩ := hn u hu (cell_in_unit u)
  refine ⟨v, fun x => lift_call_on_line p 1 (u := u) (v := v) ?_ x⟩
  intro t
  rw [map_one]
  exact hv t
theorem keeps_of_pl {e : UnitIso} (h : PL (extend e) 0 1) : Keeps e := by
  intro t
  rw [← extend_in]
  exact h.preserves t.property
theorem lift_mem {e : UnitIso} (h : PL (extend e) 0 1) :
    perm (lift_valid (keeps_of_pl h)) ∈ Rotations.F := by
  apply mem_of_pl (p := asPerm (lift_valid (keeps_of_pl h)))
  change PL (extend (toUnit (asPerm (lift_valid (keeps_of_pl h))))) 0 1
  rw [toUnit_asPerm, descend_lift]
  exact h
theorem pl_of_affine {p : orderPerm} {u : Word} (h : Perfect.Affine p.val u) :
    PL (toLine p) (origin u) (origin u + scale u) := by
  obtain ⟨v,hv⟩ := h
  let i := (u.length : ℤ) - v.length
  have hs : (2 : ℝ)^i * scale u = scale v := by
    rw [scale_zpow, scale_zpow, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    unfold i
    ring
  refine .affine i (origin v - 2^i * origin u)
    (dyad.sub_mem (origin_mem v) (dyad.mul_mem (two_pow i) (origin_mem u))) ?_
  intro t ht
  obtain ⟨s,rfl⟩ := cell_surj u ht
  obtain ⟨x,rfl⟩ := project_onto s
  rw [cylinder_project]
  change toLine p (value (put u x)) = 2^i * value (put u x) + (origin v - 2^i * origin u)
  rw [toLine_value, hv, value_put, value_put, ← hs]
  ring
theorem scale_append (u : Word) (b : Bool) : scale (u ++ [b]) = scale u / 2 := by
  simp only [scale, List.length_append, List.length_singleton, pow_succ, mul_inv]
  ring
theorem origin_left (u : Word) : origin (u ++ [false]) = origin u := by
  change value (put (u ++ [false]) low) = _
  rw [put_append, value_put]
  change origin u + scale u * value (cons false low) = _
  norm_num [value_cons]
theorem origin_right (u : Word) : origin (u ++ [true]) = origin u + scale u / 2 := by
  change value (put (u ++ [true]) low) = _
  rw [put_append, value_put]
  change origin u + scale u * value (cons true low) = _
  norm_num [value_cons]
  ring
theorem pl_of_mem {p : orderPerm} (hp : p.val ∈ Rotations.F) : PL (toLine p) 0 1 := by
  obtain ⟨n,hn⟩ := (Perfect.mem_iff.mp hp).2
  have cells (i : ℕ) (u : Word) (hi : n ≤ u.length + i) :
      PL (toLine p) (origin u) (origin u + scale u) := by
    induction i generalizing u with
    | zero => exact pl_of_affine (hn u hi)
    | succ i ih =>
      have l := ih (u ++ [false]) (by simp only [List.length_append, List.length_singleton]; omega)
      have r := ih (u ++ [true]) (by simp only [List.length_append, List.length_singleton]; omega)
      have hm := origin_mem (u ++ [true])
      rw [origin_right] at hm
      rw [origin_left, scale_append] at l
      rw [origin_right, scale_append,
        show origin u + scale u / 2 + scale u / 2 = origin u + scale u by ring] at r
      exact .glue (by linarith [scale_pos u]) (by linarith [scale_pos u]) hm l r
  simpa [origin, put, scale] using cells n [] (by simp)
theorem mem_iff {p : orderPerm} : p.val ∈ Rotations.F ↔ PL (toLine p) 0 1 :=
  ⟨pl_of_mem, mem_of_pl⟩
theorem toLine_global {p : orderPerm} (hp : p.val ∈ Rotations.F) : Global (toLine p) := by
  apply (pl_of_mem hp).extend_fixed zero_le_one dyad.zero_mem dyad.one_mem
  · intro x hx
    rcases hx.eq_or_lt with rfl|hx
    · exact onChart_lo (1 : Line) p
    · exact toLine_out p fun h => hx.not_ge h.1
  · intro x hx
    rcases hx.eq_or_lt with e|hx
    · rw [← e]
      exact onChart_hi (1 : Line) p
    · exact toLine_out p fun h => hx.not_ge h.2
theorem onChart_global (hj : Global j) {p : orderPerm} (hp : p.val ∈ Rotations.F) :
    Global (onChart j p) := (hj.mul (toLine_global hp)).mul hj.inv
theorem j_global : Global Static.j := by
  intro a b
  refine .affine 2 (-2) (dyad.neg_mem (by norm_num)) ?_
  intro x _
  rw [Static.j_apply]
  norm_num
  ring
theorem realF_global (f : Rotations.F) : Global (Static.realF f) :=
  onChart_global j_global (p := Subgroup.inclusion Static.increasing f) f.property
theorem exists_unit {k : Line} (hs : ∀ x : ℝ, x ∉ Set.Ioo (0 : ℝ) 1 → k x = x) :
    ∃ e : UnitIso, extend e = k := by
  have h₀ : k 0 = 0 := hs _ fun h => lt_irrefl _ h.1
  have h₁ : k 1 = 1 := hs _ fun h => lt_irrefl _ h.2
  let e : UnitIso :=
    { toFun := fun x => ⟨k x, by
        have l := k.monotone x.property.1
        have r := k.monotone x.property.2
        rw [h₀] at l
        rw [h₁] at r
        exact ⟨l, r⟩⟩
      invFun := fun x => ⟨k.symm x, by
        exact ⟨k.le_symm_apply.mpr (h₀.symm ▸ x.property.1),
          k.symm_apply_le.mpr (h₁.symm ▸ x.property.2)⟩⟩
      left_inv := fun x => Subtype.ext (k.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (k.apply_symm_apply x)
      map_rel_iff' := fun {_ _} => k.le_iff_le }
  refine ⟨e, ?_⟩
  apply OrderIso.ext
  funext x
  by_cases hx : x ∈ unitInterval
  · exact extend_in e ⟨x,hx⟩
  · rw [extend_out e hx, hs _ fun h => hx ⟨h.1.le,h.2.le⟩]
theorem unit_realization {k : Line} (hp : PL k 0 1)
    (hs : ∀ x : ℝ, x ∉ Set.Ioo (0 : ℝ) 1 → k x = x) :
    ∃ p : orderPerm, p.val ∈ Rotations.F ∧ toLine p = k := by
  obtain ⟨e,rfl⟩ := exists_unit hs
  refine ⟨asPerm (lift_valid (keeps_of_pl hp)), lift_mem hp, ?_⟩
  change extend (toUnit (asPerm (lift_valid (keeps_of_pl hp)))) = _
  rw [toUnit_asPerm, descend_lift]
theorem chart_realization (hj : Global j) (hk : PL k (j 0) (j 1))
    (hs : ∀ x : ℝ, x ∉ Set.Ioo (j 0) (j 1) → k x = x) :
    ∃ p : orderPerm, p.val ∈ Rotations.F ∧ onChart j p = k := by
  let q := j⁻¹ * k * j
  have hq : PL q 0 1 := ((hj.inverse (k (j 0)) (k (j 1))).comp hk).comp (hj 0 1)
  have hqs (x : ℝ) (hx : x ∉ Set.Ioo (0 : ℝ) 1) : q x = x := by
    change j.symm (k (j x)) = x
    rw [hs _ fun h => hx ⟨j.lt_iff_lt.mp h.1, j.lt_iff_lt.mp h.2⟩, j.symm_apply_apply]
  obtain ⟨p,hp,he⟩ := unit_realization hq hqs
  refine ⟨p, hp, ?_⟩
  apply OrderIso.ext
  funext x
  rw [onChart_apply, he]
  change j (j.symm (k (j (j.symm x)))) = k x
  rw [j.apply_symm_apply, j.apply_symm_apply]
theorem realF_iff {g : Line} :
    (∃ f : Rotations.F, Static.realF f = g) ↔
      PL g (-2) 2 ∧ (∀ x : ℝ, x ∉ Set.Ioo (-2 : ℝ) 2 → g x = x) := by
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨realF_global f _ _, Static.realF_supp f⟩
  · rintro ⟨h,hs⟩
    obtain ⟨p,hp,he⟩ := chart_realization (k := g) j_global
      (by rw [Static.j_zero, Static.j_one]; exact h)
      (by rw [Static.j_zero, Static.j_one]; exact hs)
    exact ⟨⟨p.val,hp⟩,he⟩
theorem run_out (b : Bool) (t : unitInterval) :
    Static.j (origin (Perfect.run b 2) + scale (Perfect.run b 2) * (t : ℝ)) ∉
      Set.Ioo (-1 : ℝ) 1 := by
  have h₀ : (0 : ℝ) ≤ t := t.property.1
  have h₁ : (t : ℝ) ≤ 1 := t.property.2
  cases b
  · intro h
    have h' := h.1
    norm_num [Static.j_apply, origin, put, Perfect.run, scale, value_cons] at h'
    linarith
  · intro h
    have h' := h.2
    norm_num [Static.j_apply, origin, put, Perfect.run, scale, value_cons] at h'
    linarith
theorem fixes_run (p : orderPerm)
    (hs : ∀ x : ℝ, x ∉ Set.Ioo (-1 : ℝ) 1 → onChart Static.j p x = x) (b : Bool) :
    Perfect.Fixes p.val b 2 := by
  intro x
  refine lift_call_on_line p 1 (u := Perfect.run b 2) (v := Perfect.run b 2) ?_ x
  intro t
  rw [map_one]
  have h := hs _ (run_out b t)
  rw [onChart_apply, OrderIso.symm_apply_apply] at h
  exact Static.j.injective h
theorem mem_H {g : Line} (hg : Global g)
    (hs : ∀ x : ℝ, x ∉ Set.Ioo (-1 : ℝ) 1 → g x = x) : g ∈ Static.H := by
  have hs' : ∀ x : ℝ, x ∉ Set.Ioo (Static.j 0) (Static.j 1) → g x = x := by
    rw [Static.j_zero, Static.j_one]
    intro x hx
    exact hs _ fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨p,hp,rfl⟩ := chart_realization j_global (hg _ _) hs'
  have he : p.val ∈ Perfect.E := ⟨hp, fun b => ⟨2, fixes_run p hs b⟩⟩
  exact Static.mem_H _ he
end
end K2179.DyadicPL
end

-- K2179.LongWindow
section
namespace K2179.LongWindow
open K2179.Localized K2179.LocalRules K2179.Static
open K2179.Recurrence K2179.Selectors K2179.DyadicPL
open K2179.Insert (Word X put)
noncomputable section
variable {ρ : Labels} {r n : ℕ} {B : Window r × Bool → Line}
variable {C : Set Site} {I U : Set ℝ} {f g : Line}
def moved (k : ℤ) (C : Set Site) : Set Site := shift (-k) ⁻¹' C
def tile (k : ℤ) : Set ℝ := {t | t - k ∈ I₀}
def box (s : ℝ) : Set ℝ := Set.Ioo (-s) s
theorem moved_rule (hw : WindowRule ρ n C) (k : ℤ) :
    WindowRule ρ (2 * k.natAbs + n) (moved k C) := by
  intro p q he
  apply hw (shift (-k) p) (shift (-k) q)
  rw [doubled_shift, doubled_shift]
  exact word_move he (by simp)
theorem moved_separated {k : ℤ} (sep : Separated C I) (sub : tile k ⊆ I) :
    Separated (moved k C) I₀ := by
  intro p hp q hq t ht u hu e
  have hi (v : ℝ) (hv : v ∈ I₀) : v - (↑(-k) : ℝ) ∈ I := by
    apply sub
    change v - (↑(-k) : ℝ) - k ∈ I₀
    simpa using hv
  have he := sep (shift (-k) p) hp (shift (-k) q) hq _ (hi _ ht) _ (hi _ hu)
    (by rw [chart_shift, chart_shift, e])
  simpa only [shift_cancel] using congrArg (shift k) he
theorem translated (hB : GeneratorFamily ρ r H basic B)
    (hw : WindowRule ρ n C) (sep : Separated C I)
    (k : ℤ) (sub : tile k ⊆ I) (hg : g ∈ H) :
    Localized.translate (-k) g ∈ realized (Subgroup.closure (Set.range B)) C I := by
  obtain ⟨G, hG, h⟩ := mem_realized.mp
    (hB.window (moved_rule hw k) (moved_separated sep sub) hg)
  have e : Localized.translate k (Localized.translate (-k) g) = g := by
    apply OrderIso.ext
    funext x
    change g (x + k + (↑(-k) : ℝ)) - (↑(-k) : ℝ) - k = g x
    simp
  have supp : Supported (tile k) (Localized.translate (-k) g) := by
    intro x hx
    change g (x + (↑(-k) : ℝ)) - (↑(-k) : ℝ) = x
    rw [h.supp _ (by simpa [tile, sub_eq_add_neg] using hx)]
    simp
  have h' : Placed (moved k C) I₀ (Localized.translate k (Localized.translate (-k) g)) G :=
    e.symm ▸ h
  have pl := h'.shifted (fun _ ht => ht) supp
  have back : shift k ⁻¹' moved k C = C := by
    ext p
    change (shift (-k) (shift k p) ∈ C ↔ p ∈ C)
    rw [show shift (-k) (shift k p) = p by simpa using shift_cancel p (-k)]
  rw [back] at pl
  exact ⟨G, hG, pl.enlarge sub sep⟩
theorem translate_global (k : ℤ) (hg : Global g) : Global (Localized.translate k g) := by
  let s : Line := {
    toFun := fun x => x + k
    invFun := fun x => x - k
    left_inv := fun x => by simp
    right_inv := fun x => by simp
    map_rel_iff' := by
      intro x y
      change x + k ≤ y + k ↔ x ≤ y
      simp }
  have hs : Global s := by
    intro a b
    exact PL.affine 0 k (by simp) fun x _ => by change x + k = _; simp
  intro a b
  apply (((hg.comp hs) a b).post 0 (-(k : ℝ)) (by simp)).congr
  intro x _
  change (2 : ℝ)^(0 : ℤ) * g (x + k) + -(k : ℝ) = g (x + k) - k
  simp [sub_eq_add_neg]
theorem move_cylinder {u v : Word} (hu : Rotations.Interior u) (hv : Rotations.Interior v) :
    ∃ f ∈ H, f (position u Split.low) = position v Split.low := by
  obtain ⟨g, hg, he⟩ := Perfect.transitive_E hu hv
  refine ⟨realE ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩, ?_⟩
  unfold position
  exact (realF_value (incl ⟨g,hg⟩) _).trans (congrArg (fun x => j (Split.value x)) (he _))
theorem move_pos : ∃ f ∈ H, f 1 = 0 := by
  obtain ⟨g, hg, he⟩ := move_cylinder (u := [true,true,false]) (v := [true,false])
    (by simp [Rotations.Interior]) (by simp [Rotations.Interior])
  norm_num [position, j_apply, put, Split.value_cons] at he
  exact ⟨g, hg, he⟩
theorem move_neg : ∃ f ∈ H, f (-1) = 0 := by
  obtain ⟨g, hg, he⟩ := move_cylinder (u := [false,true]) (v := [true,false])
    (by simp [Rotations.Interior]) (by simp [Rotations.Interior])
  norm_num [position, j_apply, put, Split.value_cons] at he
  exact ⟨g, hg, he⟩
theorem H_supp (hg : g ∈ H) : Supported I₀ g := by
  obtain ⟨z, rfl⟩ := hg
  exact realF_supp (incl z)
theorem conjugate_supp {s t : ℝ} (hf : Supported (box s) f)
    (hl : g (-s) = -t) (hr : g s = t) : Supported (box t) (g * f * g⁻¹) := by
  intro x hx
  have hn : g.symm x ∉ box s := by
    intro h
    have h₁ := g.strictMono h.1
    have h₂ := g.strictMono h.2
    rw [hl, g.apply_symm_apply] at h₁
    rw [hr, g.apply_symm_apply] at h₂
    exact hx ⟨h₁, h₂⟩
  change g (f (g.symm x)) = x
  rw [hf _ hn, g.apply_symm_apply]
theorem H_global (g : Line) (hg : g ∈ H) : Global g := by
  obtain ⟨z, rfl⟩ := hg
  exact realF_global (incl z)
theorem box_mono {s t : ℝ} (h : s ≤ t) : box s ⊆ box t :=
  Set.Ioo_subset_Ioo (neg_le_neg h) h
theorem squeeze (hB : GeneratorFamily ρ r H basic B)
    (hw : WindowRule ρ n C) (sep : Separated C I)
    (k : ℤ) (hk : 1 ≤ k) (sub : box (k + 2 : ℝ) ⊆ I) :
    ∃ a ∈ realized (Subgroup.closure (Set.range B)) C I, Global a ∧
      a (-(k + 1 : ℝ)) = -(k : ℝ) ∧ a (k + 1 : ℝ) = (k : ℝ) := by
  obtain ⟨p, hp, ep⟩ := move_pos
  obtain ⟨m, hm, em⟩ := move_neg
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have sp : tile k ⊆ I := by
    intro x hx
    apply sub
    change -2 < x - k ∧ x - k < 2 at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have sm : tile (-k) ⊆ I := by
    intro x hx
    apply sub
    change -2 < x - (↑(-k) : ℝ) ∧ x - (↑(-k) : ℝ) < 2 at hx
    rw [Int.cast_neg] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let P := Localized.translate (-k) p
  let M := Localized.translate k m
  let R := realized (Subgroup.closure (Set.range B)) C I
  have hP : P ∈ R := translated hB hw sep k sp hp
  have hM : M ∈ R := by
    simpa only [neg_neg] using translated hB hw sep (-k) sm hm
  have h₁ : P (-(k + 1 : ℝ)) = -(k + 1 : ℝ) := by
    change p (-(k + 1 : ℝ) + (↑(-k) : ℝ)) - (↑(-k) : ℝ) = _
    rw [Int.cast_neg, H_supp hp]
    · ring
    · intro h
      linarith [h.1]
  have h₂ : M (-(k + 1 : ℝ)) = -(k : ℝ) := by
    change m (-(k + 1 : ℝ) + k) - k = _
    rw [show -(k + 1 : ℝ) + k = -1 by ring, em, zero_sub]
  have h₃ : P (k + 1 : ℝ) = (k : ℝ) := by
    change p ((k + 1 : ℝ) + (↑(-k) : ℝ)) - (↑(-k) : ℝ) = _
    rw [Int.cast_neg, show (k + 1 : ℝ) + -(k : ℝ) = 1 by ring, ep]
    ring
  have h₄ : M k = (k : ℝ) := by
    change m ((k : ℝ) + k) - k = _
    rw [H_supp hm]
    · ring
    · intro h
      linarith [h.2]
  refine ⟨M * P, R.mul_mem hM hP, ?_, ?_, ?_⟩
  · exact (translate_global k (H_global m hm)).mul (translate_global (-k) (H_global p hp))
  · exact (congrArg M h₁).trans h₂
  · exact (congrArg M h₃).trans h₄
theorem within (hB : GeneratorFamily ρ r H basic B) (hw : WindowRule ρ n C)
    (sep : Separated C I) (N : ℕ) (sub : box (N + 2 : ℝ) ⊆ I)
    (hf : Global f) (sf : Supported (box (N + 1 : ℝ)) f) :
    f ∈ realized (Subgroup.closure (Set.range B)) C I := by
  induction N generalizing f with
  | zero =>
    have hi : tile 0 ⊆ I := by
      intro t ht
      apply sub
      simpa [tile, I₀, box] using ht
    have h := translated hB hw sep 0 hi (DyadicPL.mem_H hf (by simpa [box, Supported] using sf))
    have e : Localized.translate (-0) f = f := by
      apply OrderIso.ext
      funext t
      change f (t + (↑(-0 : ℤ) : ℝ)) - (↑(-0 : ℤ) : ℝ) = f t
      simp
    rwa [e] at h
  | succ N ih =>
    let k : ℤ := (N : ℤ) + 1
    have hk : (k : ℝ) = (N : ℝ) + 1 := by simp [k]
    have hi : box (k + 2 : ℝ) ⊆ I := by
      rw [hk]
      simpa only [Nat.cast_succ] using sub
    obtain ⟨a, ha, hpa, hl, hr⟩ := squeeze hB hw sep k (by unfold k; omega) hi
    rw [hk] at hl hr
    rw [Nat.cast_succ] at sf sub
    have hr' := ih (Set.Subset.trans (box_mono (by linarith)) sub)
      ((hpa.mul hf).mul hpa.inv) (conjugate_supp sf hl hr)
    let R := realized (Subgroup.closure (Set.range B)) C I
    have h := R.mul_mem (R.mul_mem (R.inv_mem ha) hr') ha
    rwa [show a⁻¹ * (a * f * a⁻¹) * a = f by group] at h
theorem atom_rule (hw : WindowRule ρ n C) (a : Window r) :
    WindowRule ρ (r + n) (locations ρ a ∩ C) := by
  intro p q e
  change (word ρ r (doubled p) = a ∧ p ∈ C) ↔ (word ρ r (doubled q) = a ∧ q ∈ C)
  rw [word_shrink e (s := r) (by omega), hw p q (word_shrink e (by omega))]
theorem atom_separated {N : ℕ} (hs : Spaced ρ r (4 * (N + 2))) (a : Window r) :
    Separated (locations ρ a) (box (N + 2 : ℝ)) := by
  intro p hp q hq t ht u hu e
  change -(N + 2 : ℝ) < t ∧ t < N + 2 at ht
  change -(N + 2 : ℝ) < u ∧ u < N + 2 at hu
  have hdist : (p.1 : ℝ) - q.1 < 2 * (N + 2 : ℝ) ∧
      (q.1 : ℝ) - p.1 < 2 * (N + 2 : ℝ) := by
    unfold chart at e
    split_ifs at e <;> constructor <;> linarith [ht.1, ht.2, hu.1, hu.2]
  have hd : p.1 - q.1 < 2 * (N + 2 : ℤ) ∧ q.1 - p.1 < 2 * (N + 2 : ℤ) := by
    exact_mod_cast hdist
  apply doubled_injective
  apply hs _ _ (Eq.trans hp (Eq.symm hq))
  change (2 * p.1 - 2 * q.1).natAbs ≤ 4 * (N + 2)
  omega
theorem rewindow {Γ : Subgroup Line} (h : f ∈ realized Γ C U)
    (sf : Supported I f) (sep : Separated C I) : f ∈ realized Γ C I := by
  obtain ⟨g, hg, pl⟩ := mem_realized.mp h
  have small : Supported (U ∩ I) f := by
    intro x hx
    by_cases h : x ∈ U
    · exact sf _ (fun hi => hx ⟨h, hi⟩)
    · exact pl.supp _ h
  exact ⟨g, hg, (pl.shrink Set.inter_subset_left small).enlarge Set.inter_subset_right sep⟩
theorem join_atoms {Γ : Subgroup Line} (sep : Separated C I)
    (pieces : ∀ a : Window r, f ∈ realized Γ (locations ρ a ∩ C) I) :
    f ∈ realized Γ C I := by
  have hs (a : Window r) : Subgroup.closure ({f} : Set Line) ≤
      realized Γ (locations ρ a ∩ C) I := by
    rw [Subgroup.closure_le, Set.singleton_subset_iff]
    exact pieces a
  exact realized_by_atoms sep hs (Subgroup.subset_closure (Set.mem_singleton f))
theorem localize (hρ : QuasiPeriodic ρ) (hB : GeneratorFamily ρ r H basic B)
    (hw : WindowRule ρ n C) (sep : Separated C I)
    (hf : Global f) (sf : Supported I f)
    (N : ℕ) (sN : Supported (box (N + 1 : ℝ)) f) :
    f ∈ realized (Subgroup.closure (Set.range B)) C I := by
  obtain ⟨s, _, _, hs⟩ := basic_partition hρ (4 * (N + 2))
  apply join_atoms (ρ := ρ) (r := s) sep
  intro a
  have sep' : Separated (locations ρ a ∩ C) (box (N + 2 : ℝ)) :=
    (atom_separated hs a).mono Set.inter_subset_left
  exact rewindow (within hB (atom_rule hw a) sep' N Set.Subset.rfl hf sN)
    sf (sep.mono Set.inter_subset_right)
theorem bounded (hρ : QuasiPeriodic ρ) (hB : GeneratorFamily ρ r H basic B)
    (hw : WindowRule ρ n C) (sep : Separated C I)
    (hf : Global f) (sf : Supported I f) {a b : ℝ} (bd : Supported (Set.Icc a b) f) :
    f ∈ realized (Subgroup.closure (Set.range B)) C I := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (-a) b)
  apply localize hρ hB hw sep hf sf N
  intro x hx
  apply bd
  intro h
  exact hx ⟨by linarith [h.1, le_max_left (-a) b], by linarith [h.2, le_max_right (-a) b]⟩
theorem on_interval (hρ : QuasiPeriodic ρ) (hB : GeneratorFamily ρ r H basic B)
    (hw : WindowRule ρ n C) {a b : ℝ} (sep : Separated C (Set.Ioo a b))
    (hf : Global f) (sf : Supported (Set.Ioo a b) f) :
    f ∈ realized (Subgroup.closure (Set.range B)) C (Set.Ioo a b) :=
  bounded hρ hB hw sep hf sf (a := a) (b := b)
    (fun x hx => sf x (fun h => hx ⟨h.1.le, h.2.le⟩))
end
end K2179.LongWindow
end

-- K2179.ChartExtension
section
namespace K2179.DyadicPL
open K2179.Charts K2179.Split
open Set
noncomputable section
variable {a b c d l r u v : ℝ} {f g : ℝ → ℝ} {j k q : Line}
theorem Global.splice (hj : Global j) (hk : Global k) (hc : c ∈ dyad) (he : j c = k c) :
    ∃ q : Line, Global q ∧ (∀ x, x ≤ c → q x = j x) ∧ (∀ x, c ≤ x → q x = k x) := by
  obtain ⟨q,hl,hr⟩ := Barriers.splice he
  refine ⟨q, ?_, hl, hr⟩
  intro a b
  have left {x y : ℝ} (hy : y ≤ c) : PL q x y :=
    (hj x y).congr fun _ hz => (hl _ (hz.2.trans hy)).symm
  have right {x y : ℝ} (hx : c ≤ x) : PL q x y :=
    (hk x y).congr fun _ hz => (hr _ (hx.trans hz.1)).symm
  rcases le_total b c with hb|hb
  · exact left hb
  rcases le_total c a with ha|ha
  · exact right ha
  exact .glue ha hb hc (left le_rfl) (right le_rfl)
theorem PL.realize (h : PL f a b) : ∃ j : Line, Global j ∧ EqOn j f (Icc a b) := by
  induction h with
  | affine i w hw eq =>
    let p (x : ℝ) := (2 : ℝ)^i * x + w
    have mono : StrictMono p :=
      fun _ _ h => add_lt_add_left (mul_lt_mul_of_pos_left h (by positivity)) _
    have onto : Function.Surjective p := by
      intro y
      exact ⟨(y-w) / (2 : ℝ)^i, by
        unfold p
        rw [mul_div_cancel₀ _ (by positivity)]
        ring⟩
    refine ⟨StrictMono.orderIsoOfSurjective p mono onto, fun _ _ => ?_, fun x hx => (eq x hx).symm⟩
    exact .affine i w hw fun _ _ => rfl
  | @glue a c b hac hcb hc l r ih₁ ih₂ =>
    obtain ⟨j,hj,ej⟩ := ih₁
    obtain ⟨k,hk,ek⟩ := ih₂
    have he : j c = k c := (ej ⟨hac,le_rfl⟩).trans (ek ⟨le_rfl,hcb⟩).symm
    obtain ⟨q,hq,hl,hr⟩ := hj.splice hk hc he
    refine ⟨q,hq,?_⟩
    intro x hx
    rcases le_total x c with h|h
    · exact (hl x h).trans (ej ⟨hx.1,h⟩)
    · exact (hr x h).trans (ek ⟨h,hx.2⟩)
theorem PL.strictMonoOn (h : PL f a b) : StrictMonoOn f (Icc a b) := by
  obtain ⟨j,_,he⟩ := h.realize
  intro x hx y hy lt
  rw [← he hx, ← he hy]
  exact j.strictMono lt
theorem PL.fragment (h : PL f a b) (ha : a ∈ dyad) (hb : b ∈ dyad)
    (hab : a ≤ b) (hl : f a = a) (hr : f b = b) :
    ∃ k : Line, Global k ∧ Localized.Supported (Ioo a b) k ∧ EqOn k f (Icc a b) := by
  obtain ⟨j,_,he⟩ := h.realize
  have h₁ : j a = a := (he ⟨le_rfl,hab⟩).trans hl
  have h₂ : j b = b := (he ⟨hab,le_rfl⟩).trans hr
  obtain ⟨k,hk,out⟩ := Barriers.fragment (t := ⟨a,b,hab⟩) h₁ h₂
  have eq : EqOn k f (Icc a b) := fun x hx => (hk x hx).trans (he hx)
  have supp : Localized.Supported (Ioo a b) k := by
    intro x hx
    by_cases h' : x ∈ Icc a b
    · rw [eq h']
      rcases h'.1.eq_or_lt with rfl|e
      · exact hl
      rcases h'.2.eq_or_lt with rfl|e'
      · exact hr
      exact (hx ⟨e,e'⟩).elim
    · exact out x h'
  refine ⟨k, ?_, supp, eq⟩
  exact (h.congr eq.symm).extend_fixed hab ha hb
    (fun x hx => supp x fun hx' => hx.not_gt hx'.1)
    (fun x hx => supp x fun hx' => hx.not_gt hx'.2)
theorem PL.extend_dyadic_window (h : PL f a b) (ha : a ∈ dyad) (hb : b ∈ dyad)
    (hl : l ∈ dyad) (hr : r ∈ dyad) (hab : a ≤ b)
    (la : l < a) (br : b < r) (lc : l < f a) (dr : f b < r) :
    ∃ k : Line, Global k ∧ Localized.Supported (Ioo l r) k ∧ EqOn k f (Icc a b) := by
  have hc := (h.preserves ⟨le_rfl,hab⟩).mpr ha
  have hd := (h.preserves ⟨hab,le_rfl⟩).mpr hb
  obtain ⟨p,hp,pl,pa⟩ := interpolate hl ha hl hc la lc
  obtain ⟨q,hq,qb,qr⟩ := interpolate hb hr hd hr br dr
  obtain ⟨j,hj,ej⟩ := h.realize
  obtain ⟨t,ht,tl,tr⟩ := (twoPieces hp).splice hj ha (pa.trans (ej ⟨le_rfl,hab⟩).symm)
  obtain ⟨s,hs,sl,sr⟩ := ht.splice (twoPieces hq) hb
    ((tr _ hab).trans ((ej ⟨hab,le_rfl⟩).trans qb.symm))
  have el : s l = l := (sl _ (la.le.trans hab)).trans ((tl _ la.le).trans pl)
  have er : s r = r := (sr _ br.le).trans qr
  obtain ⟨k,hk,supp,ek⟩ := (hs l r).fragment hl hr (la.le.trans (hab.trans br.le)) el er
  refine ⟨k,hk,supp,?_⟩
  intro x hx
  exact (ek ⟨la.le.trans hx.1,hx.2.trans br.le⟩).trans
    ((sl _ hx.2).trans ((tr _ hx.1).trans (ej hx)))
theorem small_dyadic {ε : ℝ} (he : 0 < ε) : ∃ δ ∈ dyad, 0 < δ ∧ δ < ε := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he (show (2 : ℝ)⁻¹ < 1 by norm_num)
  refine ⟨(2 : ℝ)⁻¹ ^ n, ?_, by positivity, hn⟩
  rw [inv_pow, ← zpow_natCast, ← zpow_neg]
  exact two_pow _
theorem PL.supported_extension (h : PL f a b) (ha : a ∈ dyad) (hb : b ∈ dyad)
    (hab : a ≤ b) (la : l < a) (br : b < r) (lc : l < f a) (dr : f b < r) :
    ∃ k : Line, Global k ∧ Localized.Supported (Ioo l r) k ∧ EqOn k f (Icc a b) := by
  have hc := (h.preserves ⟨le_rfl,hab⟩).mpr ha
  have hd := (h.preserves ⟨hab,le_rfl⟩).mpr hb
  have hm : min a (f a) ∈ dyad := by
    rcases min_choice a (f a) with e|e <;> rw [e] <;> assumption
  have hn : max b (f b) ∈ dyad := by
    rcases max_choice b (f b) with e|e <;> rw [e] <;> assumption
  obtain ⟨δ,hδ,pδ,sδ⟩ := small_dyadic (sub_pos.mpr (lt_min la lc))
  obtain ⟨ε,hε,pε,sε⟩ := small_dyadic (sub_pos.mpr (max_lt br dr))
  obtain ⟨k,hk,supp,eq⟩ := h.extend_dyadic_window ha hb (dyad.sub_mem hm hδ)
    (dyad.add_mem hn hε) hab (by linarith [min_le_left a (f a)])
    (by linarith [le_max_left b (f b)]) (by linarith [min_le_right a (f a)])
    (by linarith [le_max_right b (f b)])
  exact ⟨k,hk,fun x hx => supp x fun h' => hx ⟨by linarith [h'.1],by linarith [h'.2]⟩,eq⟩
structure Chart (j : Line) (a b c d : ℝ) : Prop where
  pl : PL j a b
  left : j a = c
  right : j b = d
theorem chart_exists (ha : a ∈ dyad) (hb : b ∈ dyad) (hc : c ∈ dyad) (hd : d ∈ dyad)
    (hab : a < b) (hcd : c < d) : ∃ j : Line, Global j ∧ Chart j a b c d := by
  obtain ⟨j,hj,e₁,e₂⟩ := interpolate ha hb hc hd hab hcd
  exact ⟨j,twoPieces hj,twoPieces hj a b,e₁,e₂⟩
theorem Chart.symm (h : Chart j a b c d) : Chart j.symm c d a b := by
  rw [← h.left, ← h.right]
  exact ⟨h.pl.inverse,j.symm_apply_apply _,j.symm_apply_apply _⟩
theorem Chart.comp (h₂ : Chart k c d u v) (h₁ : Chart j a b c d) :
    Chart (k * j) a b u v := by
  refine ⟨?_, (congrArg k h₁.left).trans h₂.left, (congrArg k h₁.right).trans h₂.right⟩
  have h' : PL k (j a) (j b) := by rw [h₁.left, h₁.right]; exact h₂.pl
  exact h'.comp h₁.pl
theorem Chart.id (a b : ℝ) : Chart (1 : Line) a b a b :=
  ⟨.fixed fun _ _ => rfl,rfl,rfl⟩
theorem Chart.maps (h : Chart j a b c d) : MapsTo j (Icc a b) (Icc c d) := by
  intro x hx
  rw [← h.left, ← h.right]
  exact ⟨j.monotone hx.1,j.monotone hx.2⟩
theorem Chart.mem (h : Chart j a b c d) (x : ℝ) : j x ∈ Icc c d ↔ x ∈ Icc a b := by
  refine ⟨fun hx => ?_,fun hx => h.maps hx⟩
  simpa only [j.symm_apply_apply] using h.symm.maps hx
theorem Chart.image (h : Chart j a b c d) : j '' (Icc a b) = Icc c d := by
  refine Set.Subset.antisymm h.maps.image_subset ?_
  intro x hx
  exact ⟨j.symm x,h.symm.maps hx,j.apply_symm_apply x⟩
def Chart.iso (h : Chart j a b c d) : Icc a b ≃o Icc c d where
  toFun x := ⟨j x, h.maps x.property⟩
  invFun x := ⟨j.symm x, h.symm.maps x.property⟩
  left_inv x := Subtype.ext (j.symm_apply_apply x)
  right_inv x := Subtype.ext (j.apply_symm_apply x)
  map_rel_iff' := j.le_iff_le
@[simp] theorem Chart.iso_apply (h : Chart j a b c d) (x : Icc a b) :
    (h.iso x : ℝ) = j x := rfl
@[simp] theorem Chart.iso_symm (h : Chart j a b c d) : h.symm.iso = h.iso.symm := rfl
theorem Chart.iso_comp (h₂ : Chart k c d u v) (h₁ : Chart j a b c d) :
    (h₂.comp h₁).iso = h₁.iso.trans h₂.iso := rfl
theorem Chart.congr (h : Chart j a b c d) (hab : a ≤ b) (he : EqOn k j (Icc a b)) :
    Chart k a b c d :=
  ⟨h.pl.congr he.symm,(he ⟨le_rfl,hab⟩).trans h.left,(he ⟨hab,le_rfl⟩).trans h.right⟩
theorem Chart.eqOn_symm (h : Chart j a b c d) (he : EqOn k j (Icc a b)) :
    EqOn k.symm j.symm (Icc c d) := by
  intro x hx
  apply k.injective
  rw [k.apply_symm_apply,he (h.symm.maps hx),j.apply_symm_apply]
theorem Chart.supported_extension (h : Chart j a b c d)
    (ha : a ∈ dyad) (hb : b ∈ dyad) (hab : a ≤ b)
    (la : l < a) (br : b < r) (lc : l < c) (dr : d < r) :
    ∃ k : Line, Global k ∧ Localized.Supported (Ioo l r) k ∧ Chart k a b c d ∧
      EqOn k j (Icc a b) ∧ EqOn k.symm j.symm (Icc c d) := by
  obtain ⟨k,hk,supp,he⟩ := h.pl.supported_extension ha hb hab la br
    (by rw [h.left]; exact lc) (by rw [h.right]; exact dr)
  exact ⟨k,hk,supp,h.congr hab he,he,h.eqOn_symm he⟩
theorem supported_chart (ha : a ∈ dyad) (hb : b ∈ dyad) (hc : c ∈ dyad) (hd : d ∈ dyad)
    (hab : a < b) (hcd : c < d) (la : l < a) (br : b < r) (lc : l < c) (dr : d < r) :
    ∃ k : Line, Global k ∧ Localized.Supported (Ioo l r) k ∧ Chart k a b c d := by
  obtain ⟨j,_,hj⟩ := chart_exists ha hb hc hd hab hcd
  obtain ⟨k,hk,hs,he,_⟩ := hj.supported_extension ha hb hab.le la br lc dr
  exact ⟨k,hk,hs,he⟩
end
end K2179.DyadicPL
end

open K2179 K2179.Recurrence K2179.Localized K2179.LocalRules K2179.Selectors Set
open OMA.R_Kourovka_8_8_kourovka_8_8a_R3
theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R3.H1 := by
  classical
  intro ρ plus minus
  have recurs : QuasiPeriodic ρ := ⟨plus,minus⟩
  obtain ⟨r,_,_,B,hB⟩ := Static.static_generators recurs
  let _ := Fintype.ofFinite (Window r × Bool)
  let m := Fintype.card (Window r × Bool)
  let e : Window r × Bool ≃ Fin m := Fintype.equivFin _
  let b := B ∘ e.symm
  refine ⟨m,b,e (Static.marked ρ r),((localTables ρ m).choose_spec _ _).mpr ⟨?_,?_⟩,
    ((transfers ρ).choose_spec _).mpr ?_⟩
  · simpa [b] using Static.generator_ne_one hB
  · intro i
    have h := Baseline.generator_rule hB (e.symm i)
    exact ⟨h.bounded,h.windows⟩
  intro D c w T n rule l u sep a ha b' hb d hd z hz ab dz la bu ld zu
  have hw : WindowRule ρ n T := by
    intro p q h
    exact rule p q (word_eq.mp h).2
  obtain ⟨f,hf,hs,hc⟩ := DyadicPL.supported_chart ha hb hd hz ab dz la bu ld zu
  have hs' : Separated T (Ioo l u) := sep
  obtain ⟨F,hF,pl⟩ := mem_realized.mp (LongWindow.on_interval recurs hB hw hs' hf hs)
  have le : range B ⊆ range b := by
    rintro _ ⟨i,rfl⟩
    exact ⟨e i,by simp [b]⟩
  exact ⟨f,F,Subgroup.closure_mono le hF,hc.left,hc.right,hs,pl.inside,pl.outside⟩
