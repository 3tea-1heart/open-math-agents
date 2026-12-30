import OMAStatements.S_mo_515044

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category

namespace OMA.S_mo_515044

variable {C : Type*} [Category* C]

private def iterateMap (T : C ⥤ C) {X : C} (v : T.obj X ⟶ X) :
    (n : ℕ) → ((power T n).obj X ⟶ X)
  | 0 => 𝟙 X
  | n + 1 => T.map (iterateMap T v n) ≫ v

private theorem splitEntry (T : C ⥤ C) {X A B : C}
    (v : T.obj X ⟶ X) (g : X ⟶ B) (f : A ⟶ X) (m n : ℕ) :
    entry T v g (m + n) f =
      entry T v g n ((power T m).map f ≫ iterateMap T v m) := by
  induction m generalizing n with
  | zero => simp [power, iterateMap]
  | succ m ih =>
    rw [Nat.succ_add, ← Nat.add_succ, ih (n + 1)]
    simp only [entry, power, iterateMap, Functor.comp_map, Functor.map_comp, assoc]

private theorem stride (T : C ⥤ C) {X A B : C}
    (v : T.obj X ⟶ X) (g : X ⟶ B) (f : A ⟶ X) (k n : ℕ) :
    entry T v g (k * n) f = entry (power T k) (iterateMap T v k) g n f := by
  induction n generalizing A with
  | zero => simp [entry]
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm, splitEntry, ih, entry]

private theorem power_add (T : C ⥤ C) (m n : ℕ) :
    power T (m + n) = power T m ⋙ power T n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, power, ih]
    rfl

private theorem power_comm (T : C ⥤ C) (k i : ℕ) :
    power T k ⋙ power T i = power T i ⋙ power T k := by
  rw [← power_add, ← power_add, Nat.add_comm]

private theorem power_equiv (T : C ⥤ C) [T.IsEquivalence] (n : ℕ) :
    (power T n).IsEquivalence := by
  induction n with
  | zero => exact inferInstanceAs (𝟭 C).IsEquivalence
  | succ n ih =>
    rw [power]
    infer_instance

-- 同时提升所有剩余类的输入。Z 是把各 X i 反向悬挂 i 次后的积。
private theorem jointLift [HasFiniteProducts C] {k : ℕ}
    (F : Fin k → C ⥤ C) [∀ i, (F i).IsEquivalence] (X : Fin k → C) :
    ∃ (Z : C) (q : ∀ i, (F i).obj Z ⟶ X i),
      ∀ (D : C) (b : ∀ i, (F i).obj D ⟶ X i),
        ∃ p : D ⟶ Z, ∀ i, (F i).map p ≫ q i = b i := by
  let R := fun i => (F i).inv.obj (X i)
  let adj := fun i => (F i).adjunction
  refine ⟨∏ᶜ R, fun i => ((adj i).homEquiv _ _).symm (Pi.π R i), ?_⟩
  intro D b
  refine ⟨Pi.lift (f := R) (fun i => (adj i).homEquiv D (X i) (b i)), ?_⟩
  intro i
  rw [← Adjunction.homEquiv_naturality_left_symm, Pi.lift_π, Equiv.symm_apply_apply]

-- 在悬挂前后交换两段迭代时，随同源对象一起传送态射。
private theorem entry_transport {L R : C ⥤ C} (h : L = R) (U : C ⥤ C)
    {X A B Z : C} (u : U.obj X ⟶ X) (g : X ⟶ B) (n : ℕ)
    (f : A ⟶ Z) (b : R.obj Z ⟶ X) :
    entry U u g n (L.map f ≫ eqToHom (Functor.congr_obj h Z) ≫ b) =
      entry U u g n (R.map f ≫ b) := by
  subst R
  simp

private theorem projectStep (U F : C ⥤ C) (h : U ⋙ F = F ⋙ U)
    {X A B Z : C} (u : U.obj X ⟶ X) (g : X ⟶ B)
    (w : U.obj Z ⟶ Z) (q : F.obj Z ⟶ X)
    (hw : F.map w ≫ q = eqToHom (Functor.congr_obj h Z) ≫ U.map q ≫ u)
    (n : ℕ) (f : A ⟶ Z) :
    entry U u g n (F.map (U.map f ≫ w) ≫ q) =
      entry U u g (n + 1) (F.map f ≫ q) := by
  rw [entry, F.map_comp, assoc, hw, U.map_comp, assoc]
  exact entry_transport h U u g n f (U.map q ≫ u)

-- 利用 T 的伴随，将每个余积项上的映射拼成一个自映射。
private theorem glue [HasFiniteCoproducts C] (T : C ⥤ C) [T.IsEquivalence]
    {k : ℕ} (D : Fin k → C) {Y : C} (d : ∀ i, T.obj (D i) ⟶ Y) :
    ∃ v : T.obj (∐ D) ⟶ Y, ∀ i, T.map (Sigma.ι D i) ≫ v = d i := by
  let a := T.adjunction
  refine ⟨(a.homEquiv _ _).symm (Sigma.desc (f := D)
    (fun i => a.homEquiv (D i) Y (d i))), ?_⟩
  intro i
  rw [← Adjunction.homEquiv_naturality_left_symm, Sigma.ι_desc, Equiv.symm_apply_apply]

-- Y 为 Z, TZ, …, TˡZ 的余积。前 l 步移到下一项，最后一步以 w 回到 Z。
private theorem cycleObject [HasFiniteCoproducts C] (T : C ⥤ C) [T.IsEquivalence]
    {Z B : C} (l : ℕ) (w : (power T (l + 1)).obj Z ⟶ Z)
    (b : ∀ i : Fin (l + 1), (power T i.val).obj Z ⟶ B) :
    ∃ (Y : C) (j : ∀ i : Fin (l + 1), (power T i.val).obj Z ⟶ Y)
      (v : T.obj Y ⟶ Y) (g : Y ⟶ B),
      (∀ i : Fin l, T.map (j i.castSucc) ≫ v = j i.succ) ∧
      T.map (j (Fin.last l)) ≫ v = w ≫ j 0 ∧
      ∀ i, j i ≫ g = b i := by
  let D := fun i : Fin (l + 1) => (power T i.val).obj Z
  let M := fun i => T.obj (D i) ⟶ ∐ D
  let wrap : M (Fin.last l) := w ≫ Sigma.ι D 0
  let move : ∀ i : Fin l, M i.castSucc := fun i => Sigma.ι D i.succ
  let d : ∀ i, M i := Fin.lastCases (motive := M) wrap move
  obtain ⟨v, hv⟩ := glue T D d
  refine ⟨∐ D, Sigma.ι D, v, Sigma.desc (f := D) b, ?_, ?_, ?_⟩
  · intro i
    rw [hv]
    exact Fin.lastCases_castSucc (motive := M) (last := wrap) (cast := move) i
  · rw [hv]
    exact Fin.lastCases_last (motive := M) (last := wrap) (cast := move)
  · exact fun i => Sigma.ι_desc _ i

private theorem walk (T : C ⥤ C) {Z Y A B : C} {l : ℕ}
    (j : ∀ i : Fin (l + 1), (power T i.val).obj Z ⟶ Y)
    (v : T.obj Y ⟶ Y) (g : Y ⟶ B)
    (hj : ∀ i : Fin l, T.map (j i.castSucc) ≫ v = j i.succ)
    (p : A ⟶ Z) (i : Fin (l + 1)) (n : ℕ) :
    entry T v g (i.val + n) (p ≫ j 0) =
      entry T v g n ((power T i.val).map p ≫ j i) := by
  induction i using Fin.induction generalizing n with
  | zero =>
    exact congrArg (fun r => entry T v g r (p ≫ j 0)) (Nat.zero_add n)
  | succ i ih =>
    have h := ih (n + 1)
    rw [entry, T.map_comp, assoc, hj] at h
    rw [show i.succ.val + n = i.castSucc.val + (n + 1) from Nat.succ_add i.val n]
    exact h

private theorem fullCycle (T : C ⥤ C) {Z Y A B : C} {l : ℕ}
    (j : ∀ i : Fin (l + 1), (power T i.val).obj Z ⟶ Y)
    (v : T.obj Y ⟶ Y) (g : Y ⟶ B)
    (w : (power T (l + 1)).obj Z ⟶ Z)
    (hj : ∀ i : Fin l, T.map (j i.castSucc) ≫ v = j i.succ)
    (hl : T.map (j (Fin.last l)) ≫ v = w ≫ j 0)
    (p : A ⟶ Z) (n : ℕ) :
    entry T v g (l + 1 + n) (p ≫ j 0) =
      entry T v g n (((power T (l + 1)).map p ≫ w) ≫ j 0) := by
  have h := walk T j v g hj p (Fin.last l) (n + 1)
  rw [entry, T.map_comp, assoc, hl] at h
  rw [Nat.succ_add, assoc ((power T (l + 1)).map p) w (j 0)]
  exact h

-- 一整圈恰好执行一次 w。在第 i 个位置读出第 i 个族的第 n 项。
private theorem readCycle (T : C ⥤ C) {Z X Y A B : C} {l : ℕ}
    (j : ∀ i : Fin (l + 1), (power T i.val).obj Z ⟶ Y)
    (v : T.obj Y ⟶ Y) (g : Y ⟶ B)
    (w : (power T (l + 1)).obj Z ⟶ Z)
    (hj : ∀ i : Fin l, T.map (j i.castSucc) ≫ v = j i.succ)
    (hl : T.map (j (Fin.last l)) ≫ v = w ≫ j 0)
    (i : Fin (l + 1)) (u : (power T (l + 1)).obj X ⟶ X) (a : X ⟶ B)
    (q : (power T i.val).obj Z ⟶ X)
    (hw : (power T i.val).map w ≫ q =
      eqToHom (Functor.congr_obj (power_comm T (l + 1) i.val) Z) ≫
        (power T (l + 1)).map q ≫ u)
    (hg : j i ≫ g = q ≫ a) (p : A ⟶ Z) (n : ℕ) :
    entry T v g ((l + 1) * n + i.val) (p ≫ j 0) =
      entry (power T (l + 1)) u a n ((power T i.val).map p ≫ q) := by
  induction n generalizing A with
  | zero =>
    have h := walk T j v g hj p i 0
    rw [Nat.add_zero, entry, assoc, hg, ← assoc] at h
    rw [Nat.mul_zero, Nat.zero_add]
    exact h
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm ((l + 1) * n), Nat.add_assoc,
      fullCycle T j v g w hj hl, ih]
    exact projectStep _ _ (power_comm T (l + 1) i.val) u a w q hw n p

private theorem interleave [HasZeroMorphisms C] [HasFiniteProducts C] [HasFiniteCoproducts C]
    (T : C ⥤ C) [T.IsEquivalence] (A B : C) (l : ℕ) (e : ℕ → (Σ Y : C, Y ⟶ B))
    (h : ∀ i : Fin (l + 1), StrictFamily (power T (l + 1)) ((power T i.val).obj A) B
      (fun n => e ((l + 1) * n + i.val))) :
    StrictFamily T A B e := by
  have decomp (m : ℕ) : ∃ (i : Fin (l + 1)) (n : ℕ), m = (l + 1) * n + i.val :=
    ⟨⟨m % (l + 1), Nat.mod_lt _ (Nat.succ_pos l)⟩, m / (l + 1),
      (Nat.div_add_mod m (l + 1)).symm⟩
  constructor
  · intro m
    obtain ⟨i, n, rfl⟩ := decomp m
    exact (h i).1 n
  choose X u f a he using fun i => (h i).2
  let F := fun i : Fin (l + 1) => power T i.val
  let U := power T (l + 1)
  let _ : ∀ i, (F i).IsEquivalence := fun i => power_equiv T i.val
  obtain ⟨Z, q, lift⟩ := jointLift F X
  obtain ⟨p, hp⟩ := lift A f
  obtain ⟨w, hw⟩ := lift (U.obj Z) (fun i =>
    eqToHom (Functor.congr_obj (power_comm T (l + 1) i.val) Z) ≫ U.map (q i) ≫ u i)
  obtain ⟨Y, j, v, g, hj, hl, hg⟩ := cycleObject T l w (fun i => q i ≫ a i)
  refine ⟨Y, v, p ≫ j 0, g, ?_⟩
  intro m
  obtain ⟨i, n, rfl⟩ := decomp m
  have hr := readCycle T j v g w hj hl i (u i) (a i) (q i) (hw i) (hg i) p n
  rw [hp i] at hr
  exact hr.trans (he i n)

end OMA.S_mo_515044

open OMA.S_mo_515044

theorem OMA.solution : type_of% @OMA.S_mo_515044.main := by
  intro C _ _ _ _ T _ A B k hk e
  constructor
  · rintro ⟨hne, X, v, f, g, he⟩ i
    refine ⟨fun n => hne (k * n + i.val), X, iterateMap T v k,
      (power T i.val).map f ≫ iterateMap T v i.val, g, ?_⟩
    intro n
    rw [← stride, ← splitEntry, Nat.add_comm i.val, he]
  · cases k with
    | zero => exact (Nat.lt_irrefl _ hk).elim
    | succ l => exact interleave T A B l e
