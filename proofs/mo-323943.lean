import OMAStatements.S_mo_323943
import Mathlib
-- Credit: @pankajarm
-- Existence proof follows the standard recursive construction of Laver tables (Laver; Drapal; Dehornoy, Braids and Self-Distributivity); argument reconstructed independently.

namespace OMA.S_mo_323943

/-- the table on `0 .. M-1`; row `M-1` is the identity -/
def T (M x : ℕ) : ℕ → ℕ
  | 0 => (x+1) % M
  | y+1 => if _ : x+1 < M ∧ x < T M x y then T M (T M x y) (x+1) else y+1
termination_by y => (M-x, y)

lemma top {M x : ℕ} (h : x+1 = M) (y : ℕ) : T M x y = y := by
  cases y <;> rw [T] <;> simp [h]

lemma bd (M x y : ℕ) (h : x+1 < M) : x < T M x y ∧ T M x y < M := by
  cases y with
  | zero => rw [T, Nat.mod_eq_of_lt h]; omega
  | succ y =>
    have := bd M x y h
    rw [T, dif_pos ⟨h, this.1⟩]
    rcases (Nat.succ_le_of_lt this.2).eq_or_lt with e | e
    · rw [top e]; omega
    · have := bd M _ (x+1) e; omega
termination_by (M-x, y)

lemma succ {M x : ℕ} (h : x+1 < M) (y : ℕ) : T M x (y+1) = T M (T M x y) (x+1) := by
  rw [T, dif_pos ⟨h, (bd M x y h).1⟩]

lemma zero {M x : ℕ} (h : x+1 < M) : T M x 0 = x+1 := by
  rw [T, Nat.mod_eq_of_lt h]

lemma iter {M x : ℕ} (h : x+1 < M) : ∀ y, (T M · (x+1))^[y+1] (M-1) = T M x y
  | 0 => (top (by omega) _).trans (zero h).symm
  | y+1 => by rw [Function.iterate_succ_apply', iter h y, succ h]

def Per (M : ℕ) : Prop := ∀ x < M, T M x (M-1) = M-1

theorem ld {M : ℕ} (hP : Per M) (x y z : ℕ) (hx : x < M) (hy : y < M) :
    T M x (T M y z) = T M (T M x y) (T M x z) := by
  rcases (Nat.succ_le_of_lt hx).eq_or_lt with h | h
  · simp only [top h]
  rcases (Nat.succ_le_of_lt hy).eq_or_lt with e | e
  · have : T M x y = y := by rw [show y = M-1 by omega, hP x hx]
    rw [top e, this, top e]
  have hb := bd M x y h
  cases z with
  | zero => rw [zero e, zero h, succ h]
  | succ z =>
    have := bd M y z e
    rw [succ e, ld hP x _ (y+1) hx this.2, ld hP x y z hx hy, succ h y, succ h z]
    exact (ld hP _ _ (x+1) hb.2 (bd M x z h).2).symm
termination_by (M-x, M-y, z)

lemma top_mod {N : ℕ} (h : 0 < N) : (N*2-1) % N = N-1 := by
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem dH {N : ℕ} (hP : Per N) (x y : ℕ) (hx : x < N*2) :
    T (N*2) x y % N = T N (x % N) (y % N) := by
  have hN : 0 < N := by omega
  have S (v : ℕ) : T N (v % N) 0 = (v+1) % N := by rw [T, Nat.mod_add_mod]
  rcases (Nat.succ_le_of_lt hx).eq_or_lt with h | h
  · rw [top h, show x = N*2-1 by omega, top_mod hN, top (by omega)]
  cases y with
  | zero => rw [zero h, Nat.zero_mod, S]
  | succ y =>
    have := bd _ x y h
    rw [succ h, dH hP _ _ this.2, dH hP x y hx, ← S, ← S,
      ← ld hP _ _ 0 (Nat.mod_lt x hN) (Nat.mod_lt y hN)]
termination_by (N*2-x, y)

lemma per_double {N : ℕ} (hP : Per N) : Per (N*2) := by
  intro x hx
  rcases (Nat.succ_le_of_lt hx).eq_or_lt with h | h
  · rw [top h]
  have hN : 0 < N := by omega
  have two : ∀ v < N*2, v % N = N-1 → v = N-1 ∨ v = N*2-1 := by
    intro v h1 h2
    rcases Nat.lt_or_ge v N with h | h
    · rw [Nat.mod_eq_of_lt h] at h2; omega
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at h2; omega
  rcases Nat.lt_or_ge (x+1) N with hxN | hxN
  swap
  · have := bd _ x (N*2-1) h
    have := two _ this.2 (by rw [dH hP x _ hx, top_mod hN, hP _ (Nat.mod_lt _ hN)])
    omega
  set f := (T N · (x+1))
  set g := (T (N*2) · (x+1))
  have hf : Function.IsPeriodicPt f N (N-1) := by
    have := iter hxN (N-1)
    rwa [Nat.sub_add_cancel hN, hP x (by omega)] at this
  set p := Function.minimalPeriod f (N-1) with hp
  have hp0 : 0 < p := hf.minimalPeriod_pos hN
  have π : ∀ n, 0 < n → g^[n] (N*2-1) < N*2 ∧ g^[n] (N*2-1) % N = f^[n] (N-1) := by
    intro n hn
    obtain ⟨y, rfl⟩ : ∃ y, n = y+1 := ⟨n-1, by omega⟩
    rw [iter h, ← hf.iterate_mod_apply, ← Nat.mod_add_mod, hf.iterate_mod_apply, iter hxN,
      dH hP x y hx, Nat.mod_eq_of_lt (by omega : x < N)]
    exact ⟨(bd _ _ _ h).2, rfl⟩
  have hFp : Function.IsPeriodicPt f p (N-1) := Function.isPeriodicPt_minimalPeriod _ _
  suffices Function.IsPeriodicPt g (p*2) (N*2-1) by
    have e := iter h (N*2-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N*2),
      (this.trans_dvd (mul_dvd_mul_right hf.minimalPeriod_dvd 2)).eq] at e
    exact e.symm
  have hq := π p hp0
  rcases two _ hq.1 (hq.2.trans hFp.eq) with e | e
  swap
  · exact Function.IsPeriodicPt.mul_const e 2
  have claim : ∀ j ≤ p, N-1+j ≤ g^[p+j] (N*2-1) := by
    intro j
    induction j with
    | zero => intro _; exact e.ge
    | succ j ih =>
      intro hj
      have := ih (by omega)
      have ne : g^[p+j] (N*2-1) ≠ N*2-1 := by
        intro c
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · rw [Nat.add_zero, e] at c; omega
        apply Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod hj0.ne' (show j < p by omega)
        have := (π (p+j) (by omega)).2
        rw [c, top_mod hN, Nat.add_comm, Function.iterate_add_apply, hFp.eq] at this
        exact this.symm
      have := (π (p+j) (by omega)).1
      have := (bd (N*2) (g^[p+j] (N*2-1)) (x+1) (by omega)).1
      rw [← Nat.add_assoc p, Function.iterate_succ_apply']
      change N-1+(j+1) ≤ T (N*2) (g^[p+j] (N*2-1)) (x+1)
      omega
  have hq2 := π (p*2) (by omega)
  have := claim p le_rfl
  rw [← mul_two] at this
  rcases two _ hq2.1 (hq2.2.trans (hFp.mul_const 2).eq) with c | c
  · omega
  · exact c

lemma per_pow : ∀ n, Per (2 ^ n)
  | 0 => fun x h => top (by simp at h ⊢; omega) _
  | n+1 => per_double (per_pow n)

lemma lt_ {M x y : ℕ} (hx : x < M) (hy : y < M) : T M x y < M := by
  rcases (Nat.succ_le_of_lt hx).eq_or_lt with h | h
  · rwa [top h]
  · exact (bd M x y h).2

def A (n : ℕ) : LaverAlg where
  size := 2 ^ n
  size_pos := Nat.two_pow_pos n
  op x y := ⟨T (2 ^ n) x y, lt_ x.isLt y.isLt⟩
  one := ⟨0, Nat.two_pow_pos n⟩
  abs := ⟨2 ^ n - 1, Nat.sub_one_lt (Nat.two_pow_pos n).ne'⟩
  left_distrib x y z := Fin.ext (ld (per_pow n) x y z x.isLt y.isLt)
  abs_left _ := Fin.ext (top (Nat.sub_add_cancel Nat.one_le_two_pow) _)
  abs_right x := Fin.ext (per_pow n x x.isLt)

theorem uniq {M : ℕ} {hM : 0 < M} (op : Fin M → Fin M → Fin M)
    (hld : ∀ x y z, op x (op y z) = op (op x y) (op x z))
    (h1 : ∀ x : Fin M, (op x ⟨0, hM⟩).val = (x.val + 1) % M) (x : Fin M) (y : ℕ) (hy : y < M) :
    (op x ⟨y, hy⟩).val = T M x y := by
  cases y with
  | zero => rw [h1, T]
  | succ y =>
    have e : (⟨y+1, hy⟩ : Fin M) = op ⟨y, by omega⟩ ⟨0, hM⟩ :=
      Fin.ext (by rw [h1, Nat.mod_eq_of_lt hy])
    have ih := uniq op hld h1 x y (by omega)
    rw [e, hld]
    rcases (Nat.succ_le_of_lt x.isLt).eq_or_lt with h | h
    · rw [top h] at ih ⊢
      rw [show op x ⟨y, _⟩ = ⟨y, by omega⟩ from Fin.ext ih,
        show op x ⟨0, hM⟩ = ⟨0, hM⟩ from Fin.ext (by rw [h1, show x.val+1 = M from h, Nat.mod_self]),
        h1, Nat.mod_eq_of_lt hy]
    · have := bd M x y h
      rw [succ h, ← ih, uniq op hld h1 (op x ⟨y, by omega⟩) _ (op x ⟨0, hM⟩).isLt, h1,
        Nat.mod_eq_of_lt h]
termination_by (M - x.val, y)

lemma quot (n : ℕ) : IsQuotient (A n) (A (n + 1)) :=
  ⟨⟨fun x => ⟨x.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩,
    fun x y => Fin.ext (dH (per_pow n) x y x.isLt),
    Fin.ext (Nat.zero_mod _),
    Fin.ext (top_mod (Nat.two_pow_pos n))⟩,
   fun y => ⟨⟨y.val, y.isLt.trans_le (Nat.pow_le_pow_right two_pos n.le_succ)⟩,
     Fin.ext (Nat.mod_eq_of_lt y.isLt)⟩⟩

lemma fin0 (a b : Fin (A 0).size) : a = b := Subsingleton.elim (α := Fin 1) a b

lemma quot0 (X : LaverAlg) : IsQuotient (A 0) X :=
  ⟨⟨fun _ => ⟨0, Nat.two_pow_pos 0⟩, fun _ _ => fin0 _ _, fin0 _ _, fin0 _ _⟩,
    fun _ => ⟨X.one, fin0 _ _⟩⟩

lemma inA (n : ℕ) : InClassA A (A n) :=
  let i : LaverHom (A n) (A n) := ⟨id, fun _ _ => rfl, rfl, rfl⟩
  ⟨n, _, ⟨i, Function.injective_id⟩, i, Function.surjective_id⟩

lemma eff {k : ℕ} (φ : LaverAlg → Fin k) : IsEfficient φ :=
  ⟨1, 0, fun _ _ => 1, fun X Y => decide ((φ X).val < (φ Y).val), fun _ _ => by simp,
    fun _ _ => le_rfl, fun _ _ => decide_eq_true_iff⟩

theorem solution_aux : type_of% @main := by
  refine ⟨A, fun n => ⟨rfl, rfl, rfl, fun _ => T.eq_1 _ _⟩,
    fun n op₁ op₂ h1 h2 h3 h4 => funext fun x => funext fun y =>
      Fin.ext ((uniq op₁ h1 h3 x y y.isLt).trans (uniq op₂ h2 h4 x y y.isLt).symm),
    quot, fun _ ⟨x, y, h, _⟩ => absurd (fin0 x y) h, fun X _ => quot0 X,
    fun _ _ h => ⟨fun X hX => h.2.2.1 _ _ (inA 0) hX (quot0 X),
      fun n => h.2.2.1 _ _ (inA n) (inA (n + 1)) (quot n)⟩,
    ⟨fun _ => 0, ⟨fun _ => ⟨_, inA 0, Subsingleton.elim _ _⟩, fun _ _ _ _ _ => le_rfl,
      fun _ _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl⟩, eff _⟩,
    ⟨fun X => ⟨min (X.size - 1) 1, by omega⟩,
      ⟨fun k => ⟨_, inA k, by fin_cases k <;> rfl⟩, ?_, ?_, ?_⟩, eff _⟩⟩
  all_goals intro X Y _ _ ⟨f, hf⟩; show min _ _ ≤ min _ _
  · have := Fin.le_of_injective _ hf; omega
  · have := Fin.le_of_surjective _ hf; omega
  · by_cases h : Y.size ≤ 1
    · have := Fin.subsingleton_iff_le_one.2 h
      have := Fin.le_of_injective f.toFun fun _ _ _ =>
        (hf _ (Subsingleton.elim _ _)).trans (hf _ (Subsingleton.elim _ _)).symm
      omega
    · omega

end OMA.S_mo_323943

theorem OMA.solution : type_of% @OMA.S_mo_323943.main := OMA.S_mo_323943.solution_aux
