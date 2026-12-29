import OMAStatements.S_mo_43201_c2

namespace OMA.P_mo_43201_c2
open OMA.S_mo_43201_c2

variable {G A : Type} [AddCommGroup G] [AddCommGroup A]

/-- signed insertion of `g` in all places -/
def ins (g : G) : (List G → A) → List G → A
  | F, [] => F [g]
  | F, h :: t => F (g :: h :: t) - ins g (fun s => F (h :: s)) t

/-- signed sum of merges of neighbours; the last term drops the last entry -/
def mer : (List G → A) → List G → A
  | _, [] => 0
  | F, [_] => F []
  | F, h :: k :: t => F ((h + k) :: t) - mer (fun s => F (h :: s)) (k :: t)

/-- the coboundary -/
def cob (F : List G → A) : List G → A
  | [] => 0
  | h :: t => F t - mer F (h :: t)

def sk : List G → (List G → A) → A
  | [], F => F []
  | g :: t, F => sk t (ins g F)

lemma ins_sub (g : G) (L : List G) : ∀ F F' : List G → A,
    ins g (fun s => F s - F' s) L = ins g F L - ins g F' L := by
  induction L with
  | nil => intro F F'; rfl
  | cons h t ih => intro F F'; simp only [ins, ih]; abel

lemma ins_neg (g : G) (L : List G) : ∀ F : List G → A,
    ins g (fun s => - F s) L = - ins g F L := by
  induction L with
  | nil => intro F; rfl
  | cons h t ih => intro F; simp only [ins, ih]; abel

lemma mer_sub (L : List G) : ∀ F F' : List G → A,
    mer (fun s => F s - F' s) L = mer F L - mer F' L := by
  induction L with
  | nil => intro F F'; simp [mer]
  | cons h t ih =>
    intro F F'
    cases t with
    | nil => rfl
    | cons k t => simp only [mer, ih]; abel

lemma sk_neg (L : List G) : ∀ F : List G → A, sk L (fun s => - F s) = - sk L F := by
  induction L with
  | nil => intro F; rfl
  | cons h t ih =>
    intro F
    have : ins h (fun s => - F s) = fun s => - ins h F s := funext fun s => ins_neg h s F
    simp only [sk, this, ih]

lemma ins_congr (g : G) (L : List G) (F F' : List G → A)
    (H : ∀ s, s.length = L.length + 1 → F s = F' s) : ins g F L = ins g F' L := by
  induction L generalizing F F' with
  | nil => exact H _ rfl
  | cons h t ih =>
    simp only [ins]
    rw [H _ rfl, ih _ _ fun s hs => H _ (by simp [hs])]

lemma key (g : G) (t : List G) : ∀ (F : List G → A) (h : G),
    F (h :: t) - mer F (g :: h :: t) + ins g (fun s => mer F (h :: s)) t
      = mer (ins g F) (h :: t) := by
  induction t with
  | nil => intro F h; simp only [ins, mer, add_comm h g]; abel
  | cons k t ih =>
    intro F h
    have e := ih (fun s => F (h :: s)) k
    have e2 := ins_sub g t (fun s => F ((h + k) :: s)) (fun s => mer (fun s => F (h :: s)) (k :: s))
    have e3 := mer_sub (k :: t) (fun s => F (g :: h :: s)) (ins g (fun s => F (h :: s)))
    simp only [ins, mer, add_comm h g] at e e2 e3 ⊢
    rw [e2, e3, ← e]
    abel

lemma ins_cob (g : G) (F : List G → A) (L : List G) :
    ins g (cob F) L = - cob (ins g F) L := by
  cases L with
  | nil => simp [ins, cob, mer]
  | cons h t =>
    have e := key g t F h
    have e2 := ins_sub g t F (fun s => mer F (h :: s))
    simp only [ins, cob] at e2 ⊢
    rw [e2, ← e]
    abel

lemma ins_swap (a b : G) (L : List G) : ∀ F : List G → A,
    ins a (ins b F) L = - ins b (ins a F) L := by
  induction L with
  | nil => intro F; simp only [ins]; abel
  | cons h t ih =>
    intro F
    have e := ih (fun s => F (h :: s))
    have e1 := ins_sub a t (fun s => F (b :: h :: s)) (ins b (fun s => F (h :: s)))
    have e2 := ins_sub b t (fun s => F (a :: h :: s)) (ins a (fun s => F (h :: s)))
    simp only [ins] at e1 e2 ⊢
    rw [e1, e2, e]
    abel

/-- cocycle on lists of length `n + 1` -/
def Coc (n : ℕ) (F : List G → A) : Prop := ∀ L : List G, L.length = n + 1 → cob F L = 0

lemma Coc.ins {n : ℕ} {F : List G → A} (h : Coc (n + 1) F) (g : G) : Coc n (ins g F) := by
  intro L hL
  have e := ins_cob g F L
  rw [ins_congr g L (cob F) (fun s => cob F s - cob F s)
    (fun s hs => by rw [h s (by omega)]; simp), ins_sub, sub_self] at e
  exact neg_eq_zero.mp e.symm

lemma sk_head (t : List G) : ∀ (F : List G → A), Coc (t.length + 1) F → ∀ a b : G,
    sk ((a + b) :: t) F = sk (a :: t) F + sk (b :: t) F := by
  induction t with
  | nil =>
    intro F hF a b
    have := hF [a, b] rfl
    simp only [cob, mer] at this
    simp only [sk, ins]
    rw [← sub_eq_zero, ← neg_eq_zero, ← this]; abel
  | cons c t ih =>
    intro F hF a b
    have sw : ∀ x : G, sk (x :: c :: t) F = - sk (x :: t) (ins c F) := by
      intro x
      have : ins c (ins x F) = fun s => - ins x (ins c F) s := funext fun s => ins_swap c x s F
      simp only [sk]
      rw [this, sk_neg]
    rw [sw, sw, sw, ih _ (hF.ins c)]
    abel

lemma sk_add (p t : List G) : ∀ (F : List G → A), Coc ((p ++ t).length + 1) F → ∀ a b : G,
    sk (p ++ (a + b) :: t) F = sk (p ++ a :: t) F + sk (p ++ b :: t) F := by
  induction p with
  | nil => intro F hF; exact sk_head t F hF
  | cons c p ih => intro F hF a b; exact ih _ (hF.ins c) a b

/-! Bridge -/

lemma ins_ofFn (x : G) {n : ℕ} : ∀ (F : List G → A) (h : Fin n → G),
    ins x F (List.ofFn h) =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • F (List.ofFn (Fin.insertNth i x h : Fin (n + 1) → G)) := by
  induction n with
  | zero => intro F h; simp [ins]
  | succ n ih =>
    intro F h
    obtain ⟨y, h, rfl⟩ : ∃ y h', h = Fin.cons y h' := ⟨h 0, Fin.tail h, (Fin.cons_self_tail h).symm⟩
    rw [Fin.sum_univ_succ, List.ofFn_cons]
    simp only [ins, ih]
    have : ∀ i : Fin (n + 1), (Fin.insertNth i.succ x (Fin.cons y h : Fin (n + 1) → G) :
        Fin (n + 2) → G) = Fin.cons y (Fin.insertNth i x h : Fin (n + 1) → G) := by
      intro i
      rw [Fin.insertNth_eq_iff]
      constructor
      · simp
      · funext j
        refine Fin.cases ?_ (fun j => ?_) j <;> simp [Fin.removeNth]
    simp only [this, List.ofFn_cons, Fin.val_succ, pow_succ, Fin.insertNth_zero']
    simp [sub_eq_add_neg]

lemma mer_ofFn {n : ℕ} : ∀ (F : List G → A) (g : Fin (n + 1) → G),
    mer F (List.ofFn g) =
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ j.val • F (List.ofFn (Fin.contractNth j (· + ·) g)) := by
  induction n with
  | zero => intro F g; simp [mer]
  | succ n ih =>
    intro F g
    obtain ⟨y, g, rfl⟩ : ∃ y h', g = Fin.cons y h' := ⟨g 0, Fin.tail g, (Fin.cons_self_tail g).symm⟩
    have e := ih (fun s => F (y :: s)) g
    obtain ⟨z, h, rfl⟩ : ∃ y h', g = Fin.cons y h' := ⟨g 0, Fin.tail g, (Fin.cons_self_tail g).symm⟩
    rw [Fin.sum_univ_succ, List.ofFn_cons, List.ofFn_cons]
    rw [List.ofFn_cons] at e
    simp only [mer, e]
    have h0 : Fin.contractNth (0 : Fin (n + 2)) (· + ·)
        (Fin.cons y (Fin.cons z h : Fin (n + 1) → G) : Fin (n + 2) → G) = Fin.cons (y + z) h := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [Fin.contractNth]
      · simp [Fin.contractNth]
    have h1 : ∀ i : Fin (n + 1), Fin.contractNth i.succ (· + ·)
        (Fin.cons y (Fin.cons z h : Fin (n + 1) → G) : Fin (n + 2) → G) =
          Fin.cons y (Fin.contractNth i (· + ·) (Fin.cons z h : Fin (n + 1) → G)) := by
      intro i
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [Fin.contractNth]
      · simp only [Fin.contractNth, Fin.cons_succ, Fin.val_succ, Nat.add_lt_add_iff_right,
          Nat.add_right_cancel_iff, Fin.castSucc_succ]
    simp only [h0, h1, List.ofFn_cons, Fin.val_succ, pow_succ]
    simp [sub_eq_add_neg]

/-- the arrangement that puts `0` in place `i` and the others according to `e` -/
def arr {n : ℕ} (p : Fin (n + 1) × Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, p.2) * p.1.cycleRange

lemma arr_self {n : ℕ} (p : Fin (n + 1) × Equiv.Perm (Fin n)) : arr p p.1 = 0 := by
  simp [arr]

lemma arr_succAbove {n : ℕ} (p : Fin (n + 1) × Equiv.Perm (Fin n)) (j : Fin n) :
    arr p (p.1.succAbove j) = (p.2 j).succ := by
  simp [arr]

lemma arr_sign {n : ℕ} (p : Fin (n + 1) × Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign (arr p) : ℤ) = Equiv.Perm.sign p.2 * (-1) ^ p.1.val := by
  simp [arr]

lemma arr_bij {n : ℕ} : Function.Bijective (arr (n := n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨i, e⟩ ⟨i', e'⟩ h
    have h1 : i = i' := by
      have a := arr_self (i, e)
      have b := arr_self (i', e')
      rw [h] at a
      exact (arr (i', e')).injective (a.trans b.symm)
    subst h1
    congr 1
    ext j
    have a := arr_succAbove (i, e) j
    rw [h, arr_succAbove] at a
    exact congrArg Fin.val (Fin.succ_injective _ a).symm
  · simp [Fintype.card_perm, Nat.factorial_succ]

lemma skew_ofFn {n : ℕ} : ∀ (F : List G → A) (g : Fin n → G),
    skew (fun h => F (List.ofFn h)) g = sk (List.ofFn g) F := by
  induction n with
  | zero => intro F g; simp [skew, sk]
  | succ n ih =>
    intro F g
    obtain ⟨x, h, rfl⟩ : ∃ y h', g = Fin.cons y h' := ⟨g 0, Fin.tail g, (Fin.cons_self_tail g).symm⟩
    rw [List.ofFn_cons]
    simp only [sk]
    rw [← ih]
    unfold skew
    rw [← arr_bij.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    beta_reduce
    rw [ins_ofFn, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [arr_sign, mul_smul]
    congr 4
    symm
    rw [Fin.insertNth_eq_iff]
    constructor
    · simp [arr_self (i, e)]
    · funext j
      simp [Fin.removeNth, arr_succAbove (i, e) j]

def lift {n : ℕ} (f : (Fin n → G) → A) (L : List G) : A :=
  if h : L.length = n then f (fun i => L.get (i.cast h.symm)) else 0

lemma lift_ofFn {n : ℕ} (f : (Fin n → G) → A) (g : Fin n → G) : lift f (List.ofFn g) = f g := by
  simp [lift]

lemma lift_coc {n : ℕ} (f : (Fin n → G) → A) (hf : IsCocycle f) : Coc n (lift f) := by
  intro L hL
  have ex : ∀ m : ℕ, L.length = m → ∃ g : Fin m → G, L = List.ofFn g := by
    rintro _ rfl
    exact ⟨L.get, (List.ofFn_get L).symm⟩
  obtain ⟨g, rfl⟩ := ex _ hL
  have e := mer_ofFn (lift f) g
  have := hf g
  rw [← this]
  rw [List.ofFn_succ] at e ⊢
  simp only [cob, e, lift_ofFn, pow_succ]
  simp [sub_eq_add_neg]

lemma skew_comp {n : ℕ} (f : (Fin n → G) → A) (g : Fin n → G) (τ : Equiv.Perm (Fin n)) :
    skew f (g ∘ τ) = (Equiv.Perm.sign τ : ℤ) • skew f g := by
  unfold skew
  rw [Finset.smul_sum]
  symm
  rw [← _root_.Equiv.sum_comp (Equiv.mulLeft τ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_smul]
  congr 1
  simp only [Equiv.coe_mulLeft, Equiv.Perm.sign_mul, Units.val_mul]
  rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self]
  simp

lemma skew_alt {n : ℕ} (f : (Fin n → G) → A) (g : Fin n → G) (i j : Fin n) (hij : i ≠ j)
    (h : g i = g j) : skew f g = 0 := by
  unfold skew
  refine Finset.sum_involution (fun σ _ => Equiv.swap i j * σ) ?_ ?_ ?_ ?_
  · intro σ _
    have : g ∘ (Equiv.swap i j * σ : Equiv.Perm (Fin n)) = g ∘ σ := by
      funext k
      simp only [Function.comp, Equiv.Perm.mul_apply]
      rcases eq_or_ne (σ k) i with e | e
      · rw [e, Equiv.swap_apply_left, h]
      · rcases eq_or_ne (σ k) j with e' | e'
        · rw [e', Equiv.swap_apply_right, h]
        · rw [Equiv.swap_apply_of_ne_of_ne e e']
    rw [this, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
    simp
  · intro σ _ _ e
    exact hij (Equiv.swap_eq_one_iff.mp (mul_eq_right.mp e))
  · intro σ _; exact Finset.mem_univ _
  · intro σ _; simp [← mul_assoc]

lemma skew_skew {n : ℕ} (f : (Fin n → G) → A) (g : Fin n → G) :
    skew (skew f) g = n.factorial • skew f g := by
  conv_lhs => unfold skew
  have : ∀ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • skew f (g ∘ σ) = skew f g := by
    intro σ
    rw [skew_comp, smul_smul, ← Units.val_mul, Int.units_mul_self]
    simp
  change ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • skew f (g ∘ σ) = _
  simp [this, Fintype.card_perm]

lemma ofFn_update {n : ℕ} (g : Fin n → G) (i : Fin n) (a : G) :
    List.ofFn (Function.update g i a) =
      (List.ofFn g).take i ++ a :: (List.ofFn g).drop (i + 1) := by
  have hi : (i : ℕ) < (List.ofFn g).length := by simp
  have e := List.set_eq_take_append_cons_drop (l := List.ofFn g) (i := i) (a := a)
  rw [if_pos hi] at e
  rw [← e]
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp [List.getElem_set, Function.update_apply, Fin.ext_iff, eq_comm]

end OMA.P_mo_43201_c2

open OMA.S_mo_43201_c2 OMA.P_mo_43201_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_43201_c2.main := by
  intro G A _ _
  refine ⟨?_, fun n f hf => ⟨?_, skew_alt f, skew_skew f⟩⟩
  · intro f a b
    have h1 : (![a, b] ∘ (Equiv.swap (0 : Fin 2) 1)) = ![b, a] := by
      funext i; fin_cases i <;> simp
    have h2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    unfold skew
    rw [h2, Finset.sum_pair (by decide), h1]
    simp [sub_eq_add_neg]
  · intro g i a b
    have e : f = fun h => lift f (List.ofFn h) := funext fun h => (lift_ofFn f h).symm
    rw [e, skew_ofFn, skew_ofFn, skew_ofFn, ofFn_update, ofFn_update, ofFn_update]
    apply sk_add
    have : ((List.ofFn g).take i ++ (List.ofFn g).drop (i + 1)).length + 1 = n := by
      have := i.isLt
      simp; omega
    rw [this]
    exact lift_coc f hf
