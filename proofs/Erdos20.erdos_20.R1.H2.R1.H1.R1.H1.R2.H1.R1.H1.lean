import OMAReductions.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R2_H1_R1

/-!
# Proof of `Erdos20.erdos_20.R1.H2.R1.H1.R1.H1.R2.H1.R1.H1`

Proves the crossing-rank bound `r + s ≤ C * 2 ^ n * (2 ^ k) ^ n` for the four-site matching source
tensor. `Cut a b c e X r` says that `X` is a sum of `r` products across the cut `(ab|ce)`.

- `V = wire 0 2 ⊗ wire 1 3` has `(02|13)`-rank `1`, hence `(03|12)`-rank at most the dimension
  `4` of the sites `0, 3`; symmetrically for `W = wire 0 3 ⊗ wire 1 2`.
- Cut ranks multiply under tensor products and add under direct sums.
- Expanding `(V^k ⊕ W^k)^n` over all binary choices, each branch has ranks `4^(k l)` and `4^(k m)`
  with `l + m = n`, so one of the two is at most `(2^k)^n`.
- Summing the `2^n` branches and then the `C` direct-sum copies gives the bound.
-/

namespace Erdos20CrossingAux

open Finset

abbrev T4 := Σ d : Fin 4 → ℕ, (∀ j, Fin (d j)) → ℂ

def tMul (X Y : T4) : T4 :=
  ⟨fun j => X.1 j * Y.1 j, fun z => X.2 (fun j => (finProdFinEquiv.symm (z j)).1) *
    Y.2 (fun j => (finProdFinEquiv.symm (z j)).2)⟩

def tAdd {J : Type} [Fintype J] (X Y : Σ d : J → ℕ, (∀ j, Fin (d j)) → ℂ) :
    Σ d : J → ℕ, (∀ j, Fin (d j)) → ℂ :=
  ⟨fun j => X.1 j + Y.1 j, fun z =>
    if h : ∀ j, (z j : ℕ) < X.1 j then X.2 (fun j => ⟨z j, h j⟩)
    else if h' : ∀ j, X.1 j ≤ z j then
      Y.2 (fun j => ⟨z j - X.1 j, Nat.sub_lt_left_of_lt_add (h' j) (z j).2⟩) else 0⟩

def tWire (a b : Fin 4) : T4 :=
  ⟨fun j => if j = a ∨ j = b then 2 else 1, fun z => if (z a : ℕ) = z b then 1 else 0⟩

def tPow (X : T4) (n : ℕ) : T4 := Nat.rec ⟨fun _ => 1, fun _ => 1⟩ (fun _ Z => tMul Z X) n

def tCopies (X : T4) (c : ℕ) : T4 := Nat.rec ⟨fun _ => 1, fun _ => 0⟩ (fun _ Z => tAdd Z X) c

def Cut (a b c e : Fin 4) (X : T4) (r : ℕ) : Prop :=
  ∃ (f : Fin r → Fin (X.1 a) → Fin (X.1 b) → ℂ) (g : Fin r → Fin (X.1 c) → Fin (X.1 e) → ℂ),
    ∀ z, X.2 z = ∑ i, f i (z a) (z b) * g i (z c) (z e)

def Cr (X : T4) (N : ℕ) : Prop :=
  ∃ r s, r + s ≤ N ∧ ∃ G H, Cut 0 2 1 3 ⟨X.1, G⟩ r ∧ Cut 0 3 1 2 ⟨X.1, H⟩ s ∧ ∀ z, X.2 z = G z + H z

variable {a b c e : Fin 4} {r s : ℕ} {d : Fin 4 → ℕ}

lemma cut_zero : Cut a b c e ⟨d, 0⟩ 0 := ⟨0, 0, fun _ => by simp⟩

lemma cut_sum {ι : Type} [Fintype ι] {F : ι → (∀ j, Fin (d j)) → ℂ} {r : ι → ℕ}
    (h : ∀ x, Cut a b c e ⟨d, F x⟩ (r x)) : Cut a b c e ⟨d, fun z => ∑ x, F x z⟩ (∑ x, r x) := by
  choose f g h using h
  let u := (Fintype.equivFinOfCardEq (show Fintype.card (Σ x, Fin (r x)) = ∑ x, r x by simp)).symm
  refine ⟨fun i => f _ (u i).2, fun i => g _ (u i).2, fun z => ?_⟩
  rw [u.sum_comp fun i => f i.1 i.2 (z a) (z b) * g i.1 i.2 (z c) (z e), Fintype.sum_sigma]
  exact sum_congr rfl fun x _ => h x z

lemma cut_add {F G : (∀ j, Fin (d j)) → ℂ} (h : Cut a b c e ⟨d, F⟩ r) (h' : Cut a b c e ⟨d, G⟩ s) :
    Cut a b c e ⟨d, fun z => F z + G z⟩ (r + s) := by
  simpa [Fin.sum_univ_two] using cut_sum (F := ![F, G]) (r := ![r, s]) (Fin.forall_fin_two.2 ⟨h, h'⟩)

lemma cut_mul {X Y : T4} (h : Cut a b c e X r) (h' : Cut a b c e Y s) :
    Cut a b c e (tMul X Y) (r * s) := by
  obtain ⟨f, g, h⟩ := h
  obtain ⟨f', g', h'⟩ := h'
  refine ⟨fun i x y => f i.divNat x.divNat y.divNat * f' i.modNat x.modNat y.modNat,
    fun i x y => g i.divNat x.divNat y.divNat * g' i.modNat x.modNat y.modNat, fun z => ?_⟩
  change X.2 _ * Y.2 _ = _
  rw [h, h', sum_mul_sum, ← Fintype.sum_prod_type', ← finProdFinEquiv.symm.sum_comp]
  exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

lemma cut_pow {X : T4} (h : Cut a b c e X r) : ∀ k, Cut a b c e (tPow X k) (r ^ k)
  | 0 => show Cut a b c e (tPow X 0) 1 from ⟨1, 1, fun _ => by simp [tPow]⟩
  | k + 1 => cut_mul (cut_pow h k) h

lemma cut_pair : Cut a b c e (tMul (tWire a b) (tWire c e)) 1 :=
  ⟨fun _ x y => if (x.divNat : ℕ) = y.divNat then 1 else 0,
    fun _ x y => if (x.modNat : ℕ) = y.modNat then 1 else 0, fun _ => by rw [Fin.sum_univ_one]; rfl⟩

lemma cut_swap {X : T4} (h : Cut a b c e X 1) : Cut a e c b X (X.1 a * X.1 e) := by
  obtain ⟨f, g, h⟩ := h
  exact ⟨fun i x y => if i = finProdFinEquiv (x, y) then 1 else 0,
    fun i x y => f 0 (finProdFinEquiv.symm i).1 y * g 0 x (finProdFinEquiv.symm i).2,
    fun _ => by simp [h, -finProdFinEquiv_symm_apply]⟩

lemma cut_pad (hc : ∀ j, j = a ∨ j = b ∨ j = c ∨ j = e) {d' : Fin 4 → ℕ} {F : (∀ j, Fin (d j)) → ℂ}
    (h : Cut a b c e ⟨d, F⟩ r) (p : ∀ j, Fin (d' j) → Prop) [∀ j, DecidablePred (p j)]
    (φ : ∀ j x, p j x → Fin (d j)) :
    Cut a b c e ⟨d', fun z => if h : ∀ j, p j (z j) then F fun j => φ j _ (h j) else 0⟩ r := by
  obtain ⟨f, g, h⟩ := h
  refine ⟨fun i x y => if q : p a x ∧ p b y then f i (φ a x q.1) (φ b y q.2) else 0,
    fun i x y => if q : p c x ∧ p e y then g i (φ c x q.1) (φ e y q.2) else 0, fun z => ?_⟩
  by_cases q : ∀ j, p j (z j)
  · simp [q]
    exact h _
  · have : ¬((p a (z a) ∧ p b (z b)) ∧ p c (z c) ∧ p e (z e)) := fun w =>
      q fun j => by obtain rfl | rfl | rfl | rfl := hc j <;> simp [w]
    obtain w | w := not_and_or.1 this <;> simp [q, w]

lemma cut_tAdd (hc : ∀ j, j = a ∨ j = b ∨ j = c ∨ j = e) {X Y : T4} (h : Cut a b c e X r)
    (h' : Cut a b c e Y s) : Cut a b c e (tAdd X Y) (r + s) := by
  obtain ⟨f, g, k⟩ := cut_add
    (cut_pad hc h (d' := (tAdd X Y).1) (fun j x => (x : ℕ) < X.1 j) fun _ x q => ⟨x, q⟩)
    (cut_pad hc h' (fun j x => X.1 j ≤ (x : ℕ))
      fun _ x q => ⟨x - X.1 _, Nat.sub_lt_left_of_lt_add q x.2⟩)
  refine ⟨f, g, fun z => Eq.trans ?_ (k z)⟩
  have : (∀ j, (z j : ℕ) < X.1 j) → ¬∀ j, X.1 j ≤ (z j : ℕ) := fun q w => (w 0).not_gt (q 0)
  by_cases q : ∀ j, (z j : ℕ) < X.1 j <;> simp [tAdd, q, this]
  congr

lemma cr_tAdd {X Y : T4} {M N : ℕ} (h : Cr X M) (h' : Cr Y N) : Cr (tAdd X Y) (M + N) := by
  obtain ⟨r, s, h, G, H, hG, hH, hX⟩ := h
  obtain ⟨r', s', h', G', H', hG', hH', hY⟩ := h'
  refine ⟨r + r', s + s', by omega, (tAdd ⟨X.1, G⟩ ⟨Y.1, G'⟩).2, (tAdd ⟨X.1, H⟩ ⟨Y.1, H'⟩).2,
    cut_tAdd (by decide) hG hG', cut_tAdd (by decide) hH hH', fun z => ?_⟩
  simp only [tAdd, hX, hY]
  split_ifs <;> simp

lemma cr_copies {X : T4} {N : ℕ} (h : Cr X N) : ∀ C, Cr (tCopies X C) (C * N)
  | 0 => ⟨0, 0, by simp, 0, 0, cut_zero, cut_zero, fun _ => by simp [tCopies]⟩
  | C + 1 => Nat.succ_mul C N ▸ cr_tAdd (cr_copies h C) h

lemma branches (A : T4) (F G : (∀ j, Fin (A.1 j)) → ℂ) (K : ℕ) (hA : ∀ z, A.2 z = F z + G z)
    (h1 : Cut 0 2 1 3 ⟨A.1, F⟩ 1) (h2 : Cut 0 3 1 2 ⟨A.1, F⟩ K) (h3 : Cut 0 2 1 3 ⟨A.1, G⟩ K)
    (h4 : Cut 0 3 1 2 ⟨A.1, G⟩ 1) (n : ℕ) :
    ∃ H : (Fin n → Bool) → (∀ j, Fin ((tPow A n).1 j)) → ℂ, (∀ z, (tPow A n).2 z = ∑ σ, H σ z) ∧
      ∀ σ, ∃ l m, l + m = n ∧ Cut 0 2 1 3 ⟨_, H σ⟩ (K ^ l) ∧ Cut 0 3 1 2 ⟨_, H σ⟩ (K ^ m) := by
  induction n with
  | zero =>
    exact ⟨fun _ _ => 1, fun _ => by simp [tPow], fun _ => ⟨0, 0, rfl, cut_pow h1 0, cut_pow h2 0⟩⟩
  | succ n ih =>
    obtain ⟨H, hH, hc⟩ := ih
    refine ⟨fun σ => (tMul ⟨_, H (Fin.init σ)⟩ ⟨A.1, cond (σ (Fin.last n)) G F⟩).2, fun z => ?_,
      fun σ => ?_⟩
    · refine (congr_arg₂ (· * ·) (hH _) (hA _)).trans ?_
      rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
      simp [tMul, Fin.snocEquiv, sum_mul, mul_add]
      exact add_comm _ _
    · obtain ⟨l, m, e, hl, hm⟩ := hc (Fin.init σ)
      dsimp only
      cases σ (Fin.last n)
      · exact ⟨l, m + 1, by omega, mul_one (K ^ l) ▸ cut_mul hl h1, cut_mul hm h2⟩
      · exact ⟨l + 1, m, by omega, cut_mul hl h3, mul_one (K ^ m) ▸ cut_mul hm h4⟩

lemma main_aux (k C n : ℕ) : Cr (tCopies (tPow (tAdd (tPow (tMul (tWire 0 2) (tWire 1 3)) k)
    (tPow (tMul (tWire 0 3) (tWire 1 2)) k)) n) C) (C * 2 ^ n * (2 ^ k) ^ n) := by
  set V := tMul (tWire 0 2) (tWire 1 3)
  set W := tMul (tWire 0 3) (tWire 1 2)
  have hVA : Cut 0 2 1 3 V 1 := cut_pair
  have hVB : Cut 0 3 1 2 V 4 := cut_swap hVA
  have hWB : Cut 0 3 1 2 W 1 := cut_pair
  have hWA : Cut 0 2 1 3 W 4 := cut_swap hWB
  set P := tPow V k
  set Q := tPow W k
  have hPA : Cut 0 2 1 3 P 1 := by simpa using cut_pow hVA k
  have hQB : Cut 0 3 1 2 Q 1 := by simpa using cut_pow hWB k
  obtain ⟨H, hH, hc⟩ := branches (tAdd P Q) (tAdd P ⟨Q.1, 0⟩).2 (tAdd ⟨P.1, 0⟩ Q).2 (4 ^ k)
    (fun z => by simp only [tAdd]; split_ifs <;> simp)
    (cut_tAdd (by decide) hPA cut_zero) (cut_tAdd (by decide) (cut_pow hVB k) cut_zero)
    (zero_add (4 ^ k) ▸ cut_tAdd (by decide) cut_zero (cut_pow hWA k))
    (zero_add 1 ▸ cut_tAdd (by decide) cut_zero hQB) n
  have hb (m : ℕ) (h : 2 * m ≤ n) : (4 ^ k) ^ m ≤ (2 ^ k) ^ n := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl]
    simp only [← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  have hbr (σ) : Cr ⟨_, H σ⟩ ((2 ^ k) ^ n) := by
    obtain ⟨l, m, e, hl, hm⟩ := hc σ
    by_cases q : 2 * l ≤ n
    · exact ⟨_, 0, hb l q, _, 0, hl, cut_zero, fun _ => (add_zero _).symm⟩
    · exact ⟨0, _, (zero_add _).trans_le (hb m (by omega)), 0, _, cut_zero, hm,
        fun _ => (zero_add _).symm⟩
  choose r s h G G' hG hG' e using hbr
  have : Cr (tPow (tAdd P Q) n) (2 ^ n * (2 ^ k) ^ n) := by
    refine ⟨∑ σ, r σ, ∑ σ, s σ, ?_, _, _, cut_sum hG, cut_sum hG',
      fun z => (hH z).trans ((sum_congr rfl fun σ _ => e σ z).trans sum_add_distrib)⟩
    rw [← sum_add_distrib]
    exact (sum_le_card_nsmul _ _ _ fun σ _ => h σ).trans (by simp)
  rw [mul_assoc]
  exact cr_copies this C

end Erdos20CrossingAux

theorem OMA.solution : OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R2_H1_R1.H1 := by
  intro k C n _ _ _
  obtain ⟨r, s, h, G, H, ⟨f, g, hf⟩, ⟨u, v, hu⟩, e⟩ := Erdos20CrossingAux.main_aux k C n
  exact ⟨r, s, h, f, g, u, v, fun z => (e z).trans (congrArg₂ (· + ·) (hf z) (hu z))⟩
