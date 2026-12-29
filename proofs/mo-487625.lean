import OMAStatements.S_mo_487625

namespace OMA.S_mo_487625

instance (R : CommRing0) : Std.Associative R.add := ⟨R.add_assoc⟩
instance (R : CommRing0) : Std.Commutative R.add := ⟨R.add_comm⟩
instance (R : CommRing0) : Std.Associative R.mul := ⟨R.mul_assoc⟩
instance (R : CommRing0) : Std.Commutative R.mul := ⟨R.mul_comm⟩

theorem cancel (A : AbGrp) {a b c : A.Carrier} (h : A.add a b = A.add a c) : b = c := by
  have := congrArg (A.add (A.neg a)) h
  rwa [← A.add_assoc, ← A.add_assoc, A.neg_add, A.zero_add, A.zero_add] at this

theorem idem (A : AbGrp) {a : A.Carrier} (h : A.add a a = a) : a = A.zero :=
  cancel A (h.trans ((A.add_comm _ _).trans (A.zero_add _)).symm)

def ab (R : CommRing0) : AbGrp := ⟨_, _, _, _, R.add_assoc, R.add_comm, R.zero_add, R.neg_add⟩

theorem mz (R : CommRing0) (a : R.Carrier) : R.mul a R.zero = R.zero :=
  idem (ab R) ((R.left_distrib a _ _).symm.trans (congrArg _ (R.zero_add _)))

theorem shift (R : CommRing0) (f : Nat → R.Carrier) : ∀ m, ringSum R (m+2) f = R.add (f 0) (R.add (ringSum R m fun i => f (i+1)) (f (m+1)))
  | 0 => congr (congrArg R.add (R.zero_add _)) (R.zero_add _).symm
  | m+1 => (congrArg (R.add · _) (shift R f m)).trans (R.add_assoc _ _ _)

theorem ext (R : CommRing0) (f g : Nat → R.Carrier) : ∀ m, (∀ i < m, f i = g i) → ringSum R m f = ringSum R m g
  | 0, _ => rfl
  | m+1, h => by
    simp only [ringSum, ext R f g m fun i hi => h i (Nat.lt_succ_of_lt hi), h m m.lt_succ_self]

theorem cong (R : CommRing0) (y z : FPS R) (P : PolyFPS R) : ∀ m, (∀ k ≤ m, y k = z k) → polyEvalFPS R P y m = polyEvalFPS R P z m := by
  induction P with
  | nil => intros; rfl
  | cons c cs ih =>
    exact fun m h => congrArg (R.add (c m)) (ext R _ _ _ fun i hi => by
      rw [h i (by omega), ih (m-i) fun k hk => h k (by omega)])

theorem eval0 (R : CommRing0) (y : FPS R) : ∀ P, polyEvalFPS R P y 0 = polyEval0 R P (y 0)
  | [] => rfl
  | c :: cs => congrArg (R.add (c 0)) ((R.zero_add _).trans (congrArg (R.mul (y 0)) (eval0 R y cs)))

theorem ds (R : CommRing0) (y0 : R.Carrier) (cs : PolyFPS R) : ∀ k, polyDeriv0Aux R (k+1) cs y0 =
    R.add (R.mul (ringPow R y0 k) (polyEval0 R cs y0)) (R.mul y0 (polyDeriv0Aux R k cs y0)) := by
  induction cs with
  | nil => simp [polyDeriv0Aux, polyEval0, mz, R.zero_add]
  | cons c cs ih =>
    intro k
    simp only [polyDeriv0Aux, polyEval0, ih]
    cases k <;> simp [ringNsmul, ringPow, R.mul_comm (R.add _ _), R.left_distrib, R.mul_comm _ R.one, R.zero_add, R.one_mul] <;> ac_rfl

theorem dc (R : CommRing0) (c : FPS R) (cs : PolyFPS R) (y0 : R.Carrier) :
    polyDeriv0 R (c :: cs) y0 = R.add (polyEval0 R cs y0) (R.mul y0 (polyDeriv0 R cs y0)) := by
  change polyDeriv0Aux R 1 cs y0 = _
  rw [ds R y0 cs 0, ringPow, R.one_mul]
  cases cs <;> simp [polyDeriv0, polyDeriv0Aux, ringNsmul, R.mul_comm R.zero, mz, R.zero_add]

def tr (R : CommRing0) (n : Nat) (y : FPS R) : FPS R := fun k => if k < n then y k else R.zero

theorem st (R : CommRing0) (y : FPS R) (m : Nat) (P : PolyFPS R) : polyEvalFPS R P y (m+1) =
    R.add (polyEvalFPS R P (tr R (m+1) y) (m+1)) (R.mul (polyDeriv0 R P (y 0)) (y (m+1))) := by
  induction P with
  | nil => simp [polyEvalFPS, fpsZero, polyDeriv0, R.mul_comm R.zero, mz, R.zero_add]
  | cons c cs ih =>
    have h : ringSum R m (fun i => R.mul (tr R (m+1) y (i+1)) (polyEvalFPS R cs (tr R (m+1) y) (m-i))) =
        ringSum R m (fun i => R.mul (y (i+1)) (polyEvalFPS R cs y (m-i))) :=
      ext R _ _ _ fun i hi => congr (congrArg R.mul (if_pos (by omega))) (cong R _ _ cs _ fun k _ => if_pos (by omega))
    simp only [polyEvalFPS, fpsAdd, fpsMul, shift, Nat.add_sub_add_right, Nat.sub_zero, Nat.sub_self, h, ih, dc R c cs (y 0), eval0 R y cs]
    simp [tr, R.mul_comm (R.add _ _), R.left_distrib, R.mul_comm R.zero, mz, R.add_comm _ R.zero, R.zero_add]
    ac_rfl

def H (R : CommRing0) (P : PolyFPS R) (y0 v : R.Carrier) : FPS R
  | 0 => y0
  | n+1 => R.mul v (R.neg (polyEvalFPS R P (fun k => if k < n+1 then H R P y0 v k else R.zero) (n+1)))

theorem hensel (R : CommRing0) (P : PolyFPS R) (y0 : R.Carrier) (h0 : polyEval0 R P y0 = R.zero)
    (hu : R.IsUnit (polyDeriv0 R P y0)) : ∃ y : FPS R, y 0 = y0 ∧ polyEvalFPS R P y = fpsZero R ∧
      ∀ y' : FPS R, y' 0 = y0 → polyEvalFPS R P y' = fpsZero R → y' = y := by
  obtain ⟨v, hv⟩ := hu
  have z : H R P y0 v 0 = y0 := by rw [H]
  have hy : polyEvalFPS R P (H R P y0 v) = fpsZero R := by
    funext n
    cases n with
    | zero => rwa [eval0, z]
    | succ n =>
      rw [st, z, H, ← R.mul_assoc, hv, R.one_mul, R.add_comm]
      exact R.neg_add _
  refine ⟨_, z, hy, fun y' h' e => funext fun n => ?_⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [h', z]
    | succ k =>
      have w : tr R (k+1) y' = tr R (k+1) (H R P y0 v) := funext fun j => ite_congr rfl (ih j) fun _ => rfl
      have a := (st R y' k P).symm.trans (congrFun e (k+1))
      have b := (st R (H R P y0 v) k P).symm.trans (congrFun hy (k+1))
      rw [w, h'] at a
      rw [z] at b
      have := congrArg (R.mul v) (cancel (ab R) (a.trans b.symm))
      rwa [← R.mul_assoc, ← R.mul_assoc, R.mul_comm v, hv, R.one_mul, R.one_mul] at this

end OMA.S_mo_487625

open OMA.S_mo_487625 in
theorem OMA.solution : type_of% @OMA.S_mo_487625.main :=
  ⟨⟨fun _ => ⟨Prod.ext (Int.sub_add_cancel _ _) rfl, Prod.ext (Int.add_sub_cancel _ _) rfl⟩,
      fun _ _ => congrArg Prod.fst,
      fun p => ⟨fun h => ⟨p.1, Prod.ext rfl (congrArg Prod.fst h).symm⟩, fun ⟨_, h⟩ => h ▸ rfl⟩,
      fun p => ⟨fun h => ⟨(0, p.1), Prod.ext rfl (Eq.symm h)⟩, fun ⟨_, h⟩ => (congrArg Prod.snd h).symm⟩,
      fun b => ⟨(0, b), rfl⟩⟩,
    fun M hs hU hB x => by
      obtain ⟨y, rfl⟩ := (M.exact_at_H2B x).mp ⟨hU _, hB _⟩
      obtain ⟨_, rfl⟩ := hs y
      exact M.delta_comp_res _,
    fun E h1 h2 => by
      have o {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := idem B (by rw [← f.map_add, A.zero_add])
      have k x (h : E.conn.toFun x = AbGrp.zero _) : x = AbGrp.zero _ := by
        obtain ⟨a, rfl⟩ := (E.exact_at_H1J x).mp h
        rw [h1 a, o]
      exact ⟨⟨fun x y h => cancel _ ((k _ (by rw [E.conn.map_add, h, ← E.conn.map_add, AbGrp.neg_add, o])).trans
          (AbGrp.neg_add _ y).symm), fun b => (E.exact_at_H2Lam b).mp (h2 _)⟩, fun h x => k x (h _)⟩,
    by
      let U : AbGrp := ⟨Unit, (), fun _ _ => (), fun _ => (), fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
      let o (A) : AbHom A U := ⟨fun _ => (), fun _ _ => rfl⟩
      exact ⟨U, U, U, U, U, U,
        ⟨⟨⟨id, fun _ _ => rfl⟩, o _, o _, o _, fun _ => ⟨fun _ => ⟨(0 : Int), rfl⟩, fun _ => ⟨rfl, rfl⟩⟩, fun _ => rfl⟩⟩,
        ⟨⟨o _, o _, o _, fun _ => ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩, fun _ => ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩⟩⟩,
        fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
    hensel,
    by
      obtain ⟨y, h0, hy, hu⟩ : ∃ y : Nat → Int, _ := hensel intRing nodalSlicePoly (0 : Int) rfl ⟨(-1 : Int), rfl⟩
      have e1 := congrFun hy 1
      have e2 := congrFun hy 2
      have e3 := congrFun hy 3
      simp [polyEvalFPS, nodalSlicePoly, fpsAdd, fpsMul, fpsNeg, fpsT, fpsConst, fpsOne, fpsZero,
        ringSum, intRing, h0] at e1 e2 e3
      refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, (-1 : Int), rfl⟩, y, h0, hy, ?_, ?_, ?_, hu⟩ <;> grind,
    fun m hm => ⟨fun ⟨a, ha⟩ => by
      obtain ⟨k, rfl⟩ : ∃ k, m = k+2 := ⟨m-2, by omega⟩
      let x : Nat → Int := a
      let b : Nat → Nat → Int := fun n i => fpsPow intRing a n i
      have hb n : b n 0 = x 0 ^ n := by
        induction n with
        | zero => exact (Int.pow_zero _).symm
        | succ n ih => rw [Int.pow_succ, ← ih]; exact Int.zero_add _
      have hx : x 0 = 0 :=
        Decidable.byContradiction fun h => Int.pow_ne_zero h ((hb _).symm.trans (congrFun ha 0))
      have h1 : 0 + b (k+1) 0 * x 1 + b (k+1) 1 * x 0 = 1 := congrFun ha 1
      simp [hb, hx, Int.pow_succ] at h1,
    fun ⟨_, h⟩ => by
      have := Nat.eq_one_of_mul_eq_one_right h
      omega⟩⟩
