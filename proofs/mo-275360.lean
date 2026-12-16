import OMAStatements.S_mo_275360
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

open OMA.S_mo_275360
namespace OMA

lemma pu_ext {p : ℕ} {u v : PadicUnit p} (h : ∀ k, u.digit k = v.digit k) : u = v := by
  cases u; cases v
  congr
  exact funext h

lemma pr_ext {p : ℕ} {x y : PadicRatNz p} (hv : x.val = y.val) (hu : x.unit = y.unit) : x = y := by
  cases x; cases y
  congr

lemma pu_cprime {p : ℕ} (hp : p.Prime) (u : PadicUnit p) (k : ℕ) : (u.digit k).Coprime (p ^ k) := by
  cases k with
  | zero => simp
  | succ k =>
    apply Nat.Coprime.pow_right
    induction k with
    | zero => exact u.coprime
    | succ k ih =>
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd] at ih ⊢
      intro hd
      apply ih
      rw [← u.compat (k + 1)]
      exact (Nat.dvd_mod_iff (dvd_pow_self p (by simp))).mpr hd

noncomputable def puAt {p : ℕ} (hp : p.Prime) (u : PadicUnit p) (k : ℕ) : (ZMod (p^k))ˣ :=
  ZMod.unitOfCoprime _ (pu_cprime hp u k)

lemma puAt_val {p : ℕ} (hp : p.Prime) (u : PadicUnit p) (k : ℕ) :
    (puAt hp u k : ZMod (p^k)).val = u.digit k :=
  ZMod.val_natCast_of_lt (u.lt k)

lemma puAt_inj {p : ℕ} (hp : p.Prime) {u v : PadicUnit p} (h : ∀ k, puAt hp u k = puAt hp v k) : u = v := by
  apply pu_ext
  intro k
  rw [← puAt_val hp u k, ← puAt_val hp v k, h k]

noncomputable def puRed (p k : ℕ) : (ZMod (p^(k+1)))ˣ →* (ZMod (p^k))ˣ :=
  Units.map (ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p^k))).toMonoidHom

lemma puRed_at {p : ℕ} (hp : p.Prime) (u : PadicUnit p) (k : ℕ) :
    puRed p k (puAt hp u (k+1)) = puAt hp u k := by
  apply Units.ext
  change (ZMod.castHom _ (ZMod (p^k))) (u.digit (k+1) : ZMod (p^(k+1))) = (u.digit k : ZMod (p^k))
  rw [map_natCast, ← u.compat k, ZMod.natCast_mod]

noncomputable def puMk {p : ℕ} (hp : p.Prime) (f : ∀ k : ℕ, (ZMod (p^k))ˣ)
    (hf : ∀ k, puRed p k (f (k+1)) = f k) : PadicUnit p where
  digit k := (f k : ZMod (p^k)).val
  lt k := by
    let : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
    exact ZMod.val_lt _
  compat k := by
    let : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have h := congrArg (fun v : (ZMod (p^k))ˣ => (v : ZMod (p^k)).val) (hf k)
    change ((ZMod.castHom _ (ZMod (p^k))) (f (k+1) : ZMod (p^(k+1)))).val = _ at h
    rw [← ZMod.natCast_zmod_val (f (k+1) : ZMod (p^(k+1))), map_natCast, ZMod.val_natCast] at h
    exact h
  coprime := by simpa only [pow_one] using ZMod.val_coe_unit_coprime (f 1)

@[simp] lemma puAt_mk {p : ℕ} (hp : p.Prime) (f : ∀ k : ℕ, (ZMod (p^k))ˣ)
    (hf : ∀ k, puRed p k (f (k+1)) = f k) (k : ℕ) : puAt hp (puMk hp f hf) k = f k := by
  let : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  apply Units.ext
  exact ZMod.natCast_zmod_val _

@[simp] lemma puAt_one {p : ℕ} (hp : p.Prime) (k : ℕ) : puAt hp (padicUnitOne hp) k = 1 := by
  apply Units.ext
  change ((1 % p^k : ℕ) : ZMod (p^k)) = 1
  rw [ZMod.natCast_mod, Nat.cast_one]

@[simp] lemma puAt_mul {p : ℕ} (hp : p.Prime) (u v : PadicUnit p) (k : ℕ) :
    puAt hp (padicUnitMul hp u v) k = puAt hp u k * puAt hp v k := by
  apply Units.ext
  change (((u.digit k * v.digit k) % p^k : ℕ) : ZMod (p^k)) = _
  rw [ZMod.natCast_mod, Nat.cast_mul]
  rfl

lemma zh_ext {x y : ZHat} (h : ∀ n hn, x.val n hn = y.val n hn) : x = y := by
  cases x; cases y
  congr
  exact funext fun n => funext (h n)

def zhAt (z : ZHat) (n : ℕ) (hn : 0 < n) : ZMod n := z.val n hn

lemma zhAt_val (z : ZHat) (n : ℕ) (hn : 0 < n) : (zhAt z n hn).val = z.val n hn :=
  ZMod.val_natCast_of_lt (z.lt n hn)

@[simp] lemma zhAt_zero (n : ℕ) (hn : 0 < n) : zhAt zhatZero n hn = 0 := by
  change ((0 : ℕ) : ZMod n) = 0
  simp

@[simp] lemma zhAt_add (x y : ZHat) (n : ℕ) (hn : 0 < n) :
    zhAt (zhatAdd x y) n hn = zhAt x n hn + zhAt y n hn := by
  change (((x.val n hn + y.val n hn) % n : ℕ) : ZMod n) = _
  rw [ZMod.natCast_mod, Nat.cast_add]
  rfl

@[simp] lemma zhAt_cast (a : ℤ) (n : ℕ) (hn : 0 < n) : zhAt (zhatIntCast a) n hn = (a : ZMod n) := by
  let : NeZero n := ⟨hn.ne'⟩
  change (((a % (n : ℤ)).toNat : ℕ) : ZMod n) = _
  rw [← ZMod.val_intCast a, Int.toNat_natCast, ZMod.natCast_zmod_val]

lemma zh_ofAt {x y : ZHat} (h : ∀ n hn, zhAt x n hn = zhAt y n hn) : x = y := by
  apply zh_ext
  intro n hn
  rw [← zhAt_val x n hn, ← zhAt_val y n hn, h n hn]

lemma zh_cast_zero : zhatIntCast 0 = zhatZero := by
  apply zh_ofAt
  intro n hn
  simp

lemma zh_cast_add (a b : ℤ) : zhatIntCast (a+b) = zhatAdd (zhatIntCast a) (zhatIntCast b) := by
  apply zh_ofAt
  intro n hn
  simp

lemma zh_split (z : ZHat) (r : ℤ) : zhatAdd (zhatIntCast r) (zhatAdd z (zhatIntCast (-r))) = z := by
  apply zh_ofAt
  intro n hn
  simp

lemma zh_split_kernel (z : ZHat) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hd : m ∣ n) :
    (zhatAdd z (zhatIntCast (-(z.val n hn : ℤ)))).val m hm = 0 := by
  rw [← zhAt_val _ m hm, ZMod.val_eq_zero, zhAt_add, zhAt_cast, Int.cast_neg, Int.cast_natCast]
  change (z.val m hm : ZMod m) + -(z.val n hn : ZMod m) = 0
  rw [← z.compat m n hm hn hd, ZMod.natCast_mod]
  simp

lemma zh_cast_mult (m : ℕ) (hm : 0 < m) : (zhatIntCast (-(m : ℤ))).val m hm = 0 := by
  rw [← zhAt_val _ m hm, ZMod.val_eq_zero, zhAt_cast]
  simp

lemma zh_pow_congr {G : Type} [Group G] (g : G) (a b : ℤ)
    (h : (a : ZMod (orderOf g)) = (b : ZMod (orderOf g))) : g ^ a = g ^ b := by
  rw [← zpow_mod_orderOf g a, ← zpow_mod_orderOf g b,
    (ZMod.intCast_eq_intCast_iff' a b _).mp h]

lemma zh_order_pos {p : ℕ} (hp : p.Prime) (k : ℕ) (g : (ZMod (p^k))ˣ) : 0 < orderOf g := by
  let : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  exact orderOf_pos g

noncomputable def zhExp {p k : ℕ} (hp : p.Prime) (g : (ZMod (p^k))ˣ) (z : ZHat) : (ZMod (p^k))ˣ :=
  g ^ (-(z.val (orderOf g) (zh_order_pos hp k g) : ℤ))

lemma zhExp_red {p : ℕ} (hp : p.Prime) (u : PadicUnit p) (z : ZHat) (k : ℕ) :
    puRed p k (zhExp hp (puAt hp u (k+1)) z) = zhExp hp (puAt hp u k) z := by
  have hd := orderOf_map_dvd (puRed p k) (puAt hp u (k+1))
  rw [puRed_at] at hd
  simp only [zhExp, map_zpow, puRed_at]
  apply zh_pow_congr
  simp only [Int.cast_neg, Int.cast_natCast]
  rw [← z.compat _ _ _ _ hd, ZMod.natCast_mod]

@[simp] lemma zhExp_cast {p k : ℕ} (hp : p.Prime) (g : (ZMod (p^k))ˣ) (a : ℤ) :
    zhExp hp g (zhatIntCast a) = g ^ (-a) := by
  unfold zhExp
  apply zh_pow_congr
  simp only [Int.cast_neg, Int.cast_natCast]
  change -(zhAt (zhatIntCast a) (orderOf g) (zh_order_pos hp k g)) = _
  rw [zhAt_cast]

@[simp] lemma zhExp_add {p k : ℕ} (hp : p.Prime) (g : (ZMod (p^k))ˣ) (x y : ZHat) :
    zhExp hp g (zhatAdd x y) = zhExp hp g x * zhExp hp g y := by
  simp only [zhExp, ← zpow_add]
  apply zh_pow_congr
  simp only [Int.cast_neg, Int.cast_natCast, Int.cast_add]
  let h := zh_order_pos hp k g
  change -(zhAt (zhatAdd x y) (orderOf g) h) = -zhAt x (orderOf g) h + -zhAt y (orderOf g) h
  rw [zhAt_add, neg_add]

noncomputable def cUnit {p : ℕ} (hp : p.Prime) (u : PadicUnit p) (z : ZHat) : PadicUnit p :=
  puMk hp (fun k => zhExp hp (puAt hp u k) z) (zhExp_red hp u z)

noncomputable def mkCont {p : ℕ} (hp : p.Prime) (u : PadicUnit p) : ContUnramChar p hp where
  toFun z := ⟨0, cUnit hp u z⟩
  map_zero := by
    apply pr_ext
    · rfl
    · apply puAt_inj hp
      intro k
      change puAt hp (cUnit hp u zhatZero) k = puAt hp (padicUnitOne hp) k
      simp [cUnit, ← zh_cast_zero]
  map_add x y := by
    apply pr_ext
    · rfl
    · apply puAt_inj hp
      intro k
      change puAt hp (cUnit hp u (zhatAdd x y)) k = puAt hp (padicUnitMul hp (cUnit hp u x) (cUnit hp u y)) k
      simp [cUnit]
  cont k := by
    refine ⟨orderOf (puAt hp u k), zh_order_pos hp k _, fun z hz => ⟨rfl, ?_⟩⟩
    change (zhExp hp (puAt hp u k) z : ZMod (p^k)).val = _
    simp [zhExp, hz, ZMod.val_one_eq_one_mod]

lemma mkCont_frob {p : ℕ} (hp : p.Prime) (u : PadicUnit p) : (mkCont hp u).toFun frobGeom = ⟨0,u⟩ := by
  apply pr_ext
  · rfl
  · apply puAt_inj hp
    intro k
    change puAt hp (cUnit hp u frobGeom) k = puAt hp u k
    simp [cUnit, frobGeom]

noncomputable def wUnit {p : ℕ} (hp : p.Prime) (u : PadicUnit p) (n : ℤ) : PadicUnit p :=
  puMk hp (fun k => puAt hp u k ^ (-n)) (by
    intro k
    rw [map_zpow, puRed_at])

noncomputable def mkWeil {p : ℕ} (hp : p.Prime) (x : PadicRatNz p) : WeilUnramChar p hp where
  toFun n := ⟨-n * x.val, wUnit hp x.unit n⟩
  map_zero := by
    apply pr_ext
    · change -(0 : ℤ) * x.val = 0
      simp
    · apply puAt_inj hp
      intro k
      change puAt hp (wUnit hp x.unit 0) k = puAt hp (padicUnitOne hp) k
      simp [wUnit]
  map_add a b := by
    apply pr_ext
    · change -(a+b) * x.val = -a * x.val + -b * x.val
      rw [neg_add, add_mul]
    · apply puAt_inj hp
      intro k
      change puAt hp (wUnit hp x.unit (a+b)) k = puAt hp (padicUnitMul hp (wUnit hp x.unit a) (wUnit hp x.unit b)) k
      simp only [wUnit, puAt_mk, puAt_mul, neg_add, zpow_add]

lemma mkWeil_frob {p : ℕ} (hp : p.Prime) (x : PadicRatNz p) : (mkWeil hp x).toFun (-1) = x := by
  apply pr_ext
  · change -(-1 : ℤ) * x.val = x.val
    simp
  · apply puAt_inj hp
    intro k
    change puAt hp (wUnit hp x.unit (-1)) k = puAt hp x.unit k
    simp [wUnit]

noncomputable def wHom {p : ℕ} {hp : p.Prime} (w : WeilUnramChar p hp) :
    Multiplicative ℤ →* (Multiplicative ℤ × (∀ k : ℕ, (ZMod (p^k))ˣ)) where
  toFun a := (Multiplicative.ofAdd (w.toFun a.toAdd).val, fun k => puAt hp (w.toFun a.toAdd).unit k)
  map_one' := by
    change (Multiplicative.ofAdd (w.toFun 0).val, fun k => puAt hp (w.toFun 0).unit k) = _
    rw [w.map_zero]
    apply Prod.ext
    · rfl
    · funext k
      exact puAt_one hp k
  map_mul' a b := by
    change (Multiplicative.ofAdd (w.toFun (a.toAdd + b.toAdd)).val, fun k => puAt hp (w.toFun (a.toAdd + b.toAdd)).unit k) = _
    rw [w.map_add]
    apply Prod.ext
    · rfl
    · funext k
      exact puAt_mul hp _ _ k

lemma weil_unique {p : ℕ} {hp : p.Prime} {w w' : WeilUnramChar p hp}
    (h : w.toFun (-1) = w'.toFun (-1)) (a : ℤ) : w.toFun a = w'.toFun a := by
  let b := Multiplicative.ofAdd (-1 : ℤ)
  have hb : b ^ (-a) = Multiplicative.ofAdd a := by
    apply Multiplicative.toAdd.injective
    change (-a) • (-1 : ℤ) = a
    simp
  have he : wHom w b = wHom w' b := by
    dsimp [wHom, b]
    rw [h]
  have ha : wHom w (Multiplicative.ofAdd a) = wHom w' (Multiplicative.ofAdd a) := by
    rw [← hb, map_zpow, map_zpow, he]
  apply pr_ext
  · exact congrArg (fun x => Multiplicative.toAdd x.1) ha
  · apply puAt_inj hp
    exact fun k => congrArg (fun x => x.2 k) ha

def restrictWeil {p : ℕ} {hp : p.Prime} (χ : ContUnramChar p hp) : WeilUnramChar p hp where
  toFun n := χ.toFun (zhatIntCast n)
  map_zero := zh_cast_zero ▸ χ.map_zero
  map_add a b := by rw [zh_cast_add, χ.map_add]

lemma cont_frob_val {p : ℕ} {hp : p.Prime} (χ : ContUnramChar p hp) : (χ.toFun frobGeom).val = 0 := by
  obtain ⟨m, hm, h⟩ := χ.cont 0
  have hv := (h _ (zh_cast_mult m hm)).1
  have he := weil_unique (w := restrictWeil χ) (w' := mkWeil hp (χ.toFun frobGeom)) (mkWeil_frob hp _).symm (-(m : ℤ))
  change ((restrictWeil χ).toFun (-(m : ℤ))).val = 0 at hv
  rw [he] at hv
  change -(-(m : ℤ)) * (χ.toFun frobGeom).val = 0 at hv
  rw [neg_neg] at hv
  exact (mul_eq_zero.mp hv).resolve_left (by exact_mod_cast hm.ne')

lemma cont_approx {p : ℕ} {hp : p.Prime} (χ : ContUnramChar p hp) (z : ZHat) (k m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) (hd : m ∣ n)
    (h : ∀ y : ZHat, y.val m hm = 0 → (χ.toFun y).val = 0 ∧ (χ.toFun y).unit.digit k = 1 % p^k) :
    (χ.toFun z).val = (χ.toFun (zhatIntCast (z.val n hn))).val ∧
    puAt hp (χ.toFun z).unit k = puAt hp (χ.toFun (zhatIntCast (z.val n hn))).unit k := by
  let r : ℤ := z.val n hn
  let y := zhatAdd z (zhatIntCast (-r))
  obtain ⟨hv, hu⟩ := h y (zh_split_kernel z m n hm hn hd)
  have he := χ.map_add (zhatIntCast r) y
  change χ.toFun (zhatAdd (zhatIntCast r) (zhatAdd z (zhatIntCast (-r)))) = _ at he
  rw [zh_split] at he
  have hu' : puAt hp (χ.toFun y).unit k = 1 := by
    apply Units.ext
    change ((χ.toFun y).unit.digit k : ZMod (p^k)) = 1
    rw [hu, ZMod.natCast_mod, Nat.cast_one]
  constructor
  · rw [he]
    change (χ.toFun (zhatIntCast r)).val + (χ.toFun y).val = _
    rw [hv, add_zero]
  · rw [he]
    change puAt hp (padicUnitMul hp _ _) k = _
    rw [puAt_mul, hu', mul_one]

lemma cont_unique {p : ℕ} {hp : p.Prime} {χ χ' : ContUnramChar p hp}
    (h : χ.toFun frobGeom = χ'.toFun frobGeom) (z : ZHat) : χ.toFun z = χ'.toFun z := by
  have hi (a : ℤ) : χ.toFun (zhatIntCast a) = χ'.toFun (zhatIntCast a) :=
    weil_unique (w := restrictWeil χ) (w' := restrictWeil χ') h a
  have H (k : ℕ) : (χ.toFun z).val = (χ'.toFun z).val ∧ puAt hp (χ.toFun z).unit k = puAt hp (χ'.toFun z).unit k := by
    obtain ⟨m, hm, hχ⟩ := χ.cont k
    obtain ⟨m', hm', hχ'⟩ := χ'.cont k
    have h1 := cont_approx χ z k m (m*m') hm (Nat.mul_pos hm hm') (dvd_mul_right m m') hχ
    have h2 := cont_approx χ' z k m' (m*m') hm' (Nat.mul_pos hm hm') (dvd_mul_left m' m) hχ'
    rw [hi] at h1
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
  exact pr_ext (H 0).1 (puAt_inj hp (fun k => (H k).2))

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_275360.main := by
  refine ⟨fun p hp => ⟨cont_frob_val, ?_⟩, ?_, ?_⟩
  · intro u
    refine ⟨mkCont hp u, mkCont_frob hp u, fun χ' h => cont_unique (h.trans (mkCont_frob hp u).symm)⟩
  · intro p hp x
    refine ⟨⟨mkWeil hp x, mkWeil_frob hp x, fun w h => weil_unique (h.trans (mkWeil_frob hp x).symm)⟩, ?_⟩
    intro w hw
    constructor
    · rintro ⟨χ, hχ⟩
      rw [← hw, ← hχ (-1)]
      exact cont_frob_val χ
    · intro hv
      have hx : x = ⟨0,x.unit⟩ := pr_ext hv rfl
      exact ⟨mkCont hp x.unit, weil_unique (w := restrictWeil (mkCont hp x.unit)) (w' := w)
        ((mkCont_frob hp x.unit).trans (hx.symm.trans hw.symm))⟩
  · intro p hp
    refine ⟨⟨mkWeil hp _, mkWeil_frob hp _⟩, ?_⟩
    rintro ⟨χ, hχ⟩
    have h := cont_frob_val χ
    rw [hχ] at h
    exact Int.one_ne_zero h
