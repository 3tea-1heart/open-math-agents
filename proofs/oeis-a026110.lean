import OMAStatements.S_oeis_a026110

namespace WalkMotzkin
open OMA.S_oeis_a026110 PowerSeries

private def mot : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | n+2 => mot (n+1) + ∑ x : ↥(Finset.HasAntidiagonal.antidiagonal n), mot x.val.1 * mot x.val.2
termination_by n => n
decreasing_by all_goals first | omega | (have hx := Finset.HasAntidiagonal.mem_antidiagonal.mp x.property; omega)

private theorem shift_one (s : PowerSeries ℚ) (j : ℕ) :
    coeff (j+1) (X*s) = coeff j s := by simp

theorem exists_mot : ∃ M : PowerSeries ℚ, M = 1 + X*M + X^2*M^2 := by
  refine ⟨PowerSeries.mk mot, ?_⟩
  ext n
  rcases n with _|n
  · simp [coeff_zero_eq_constantCoeff_apply,constantCoeff_mk,mot]
  rcases n with _|n
  · simp [coeff_one,coeff_X_pow_mul',coeff_mk,mot]
  · simp only [map_add, coeff_one, if_neg (show n+2 ≠ 0 by omega), zero_add]
    rw [shift_one _ (n+1), coeff_X_pow_mul _ 2 n, pow_two, coeff_mul]
    simp only [coeff_mk]
    rw [mot]
    congr 1
    exact Finset.sum_attach _ (fun x : ℕ × ℕ => mot x.1 * mot x.2)


private def Valid (n : ℕ) (s : Fin (n+1)→ℕ) : Prop :=
  s 0 = 0 ∧ ∀ i : Fin n, if i.val = 0 then s i.succ = 1
    else |(s i.succ : ℤ) - (s i.castSucc : ℤ)| ≤ 1

private def sn {n : ℕ} (v : ℕ) : (Fin n → ℕ) ↪ (Fin (n+1) → ℕ) :=
  ⟨fun x => Fin.snoc x v, Fin.snoc_left_injective (α := fun _ => ℕ) _⟩

private def prev {α : Type} [DecidableEq α] (f : ℕ → Finset α) : ℕ → Finset α
  | 0 => f 0 ∪ f 1
  | h+1 => (f h ∪ f (h+1)) ∪ f (h+2)

private def paths : (n : ℕ) → ℕ → Finset (Fin (n+1) → ℕ)
  | 0,h => if h=0 then {fun _ => 0} else ∅
  | 1,h => if h=1 then {fun i => i.val} else ∅
  | n+2,h => (prev (paths (n+1)) h).map (sn h)

private theorem valid_snoc {n : ℕ} (x : Fin (n+2)→ℕ) (v : ℕ) :
    Valid (n+2) (sn v x) ↔ Valid (n+1) x ∧ |(v:ℤ)-x (Fin.last (n+1))| ≤ 1 := by
  have hzero : (sn v x) 0 = x 0 := by
    exact Fin.snoc_castSucc (α := fun _ => ℕ) v x 0
  refine ⟨fun ⟨h0,h⟩ => ⟨⟨hzero ▸ h0,fun i => ?_⟩,?_⟩,fun ⟨⟨h0,h⟩,hv⟩ => ⟨hzero.trans h0,?_⟩⟩
  · simpa only [sn,Function.Embedding.coeFn_mk,Fin.val_castSucc,Fin.succ_castSucc,Fin.snoc_castSucc] using h i.castSucc
  · simpa [sn,Fin.succ_last] using h (Fin.last (n+1))
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [sn,Fin.succ_last] using hv
    · simpa only [sn,Function.Embedding.coeFn_mk,Fin.val_castSucc,Fin.succ_castSucc,Fin.snoc_castSucc] using h j


private theorem prev_iff {n : ℕ} (f : ℕ → Finset (Fin (n+1)→ℕ))
    (hf : ∀ h x, x ∈ f h ↔ Valid n x ∧ x (Fin.last n) = h) (h : ℕ) (x : Fin (n+1)→ℕ) :
    x ∈ prev f h ↔ Valid n x ∧ |(h:ℤ)-x (Fin.last n)| ≤ 1 := by
  cases h <;> simp only [prev, Finset.mem_union, hf, abs_le] <;> push_cast <;>
    by_cases hv : Valid n x <;> simp [hv] <;> omega

private theorem mem_paths (n h : ℕ) (s : Fin (n+1)→ℕ) :
    s ∈ paths n h ↔ Valid n s ∧ s (Fin.last n)=h := by
  induction n using Nat.twoStepInduction generalizing h with
  | zero =>
    change (s ∈ (if h=0 then {fun _ : Fin 1 => 0} else ∅)) ↔ (s 0 = 0 ∧ _) ∧ s 0 = h
    simp only [Fin.forall_fin_zero, and_true]
    split_ifs with hh
    · subst h; simp only [Finset.mem_singleton,and_self]
      exact ⟨fun e => congrFun e 0, fun h0 => funext fun i => by fin_cases i; exact h0⟩
    · simp; omega
  | one =>
    have v : Valid 1 s ↔ s 0 = 0 ∧ s 1 = 1 := by simp [Valid, Fin.forall_fin_one]
    rw [v]
    simp only [paths]; split_ifs with hh
    · subst h
      simp only [Finset.mem_singleton]
      constructor
      · rintro rfl; decide
      · rintro ⟨⟨h0,h1⟩,_⟩; funext i; fin_cases i <;> assumption
    · simp; omega
  | more n _ ih =>
    simp only [paths,Finset.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(valid_snoc x h).mpr ((prev_iff _ ih h x).mp hx), by simp [sn]⟩
    · rintro ⟨vs,hs⟩
      have e : sn h (Fin.init s)=s := by rw [← hs]; exact Fin.snoc_init_self s
      refine ⟨Fin.init s,(prev_iff _ ih h _).mpr ((valid_snoc _ _).mp (by rw [e]; exact vs)),e⟩


private theorem agrees (n : ℕ) (s : Fin (n+1)→ℕ) : s ∈ walks n ↔ s ∈ paths n 4 := by
  rw [mem_paths]
  constructor
  · rintro ⟨h0,he,h1,hd⟩
    refine ⟨⟨h0 0 rfl, fun i => ?_⟩,he _ rfl⟩
    split_ifs with hi
    · apply h1; simp [hi]
    · exact hd _ _ rfl (by change 1 < i.val+1; omega)
  · rintro ⟨⟨h0,hs⟩,he⟩
    refine ⟨fun i hi => ?_,fun i hi => ?_,fun j hj => ?_,fun i j hji hj => ?_⟩
    · exact (congrArg s (Fin.ext hi)).trans h0
    · exact (congrArg s (Fin.ext hi)).trans he
    · have hn : 0 < n := by have := j.isLt; omega
      let i : Fin n := ⟨0,hn⟩
      have e : j=i.succ := Fin.ext hj
      rw [e]; simpa [i] using hs i
    · let k : Fin n := ⟨i.val,by have := j.isLt;omega⟩
      have ei : i=k.castSucc := Fin.ext rfl
      have ej : j=k.succ := Fin.ext hji
      have hk : k.val ≠ 0 := by dsimp [k];omega
      rw [ei,ej]; simpa [hk] using hs k

private theorem acard (n : ℕ) : a n = (paths n 4).card := by
  have e : walks n = (paths n 4 : Set (Fin (n+1)→ℕ)) := Set.ext (agrees n)
  simp [a,e]

private theorem disjoint_paths (n : ℕ) {i j : ℕ} (h : i≠j) : Disjoint (paths n i) (paths n j) := by
  apply Finset.disjoint_left.mpr
  intro s hs ht
  exact h (((mem_paths _ _ _).mp hs).2.symm.trans ((mem_paths _ _ _).mp ht).2)

private theorem count_zero (n : ℕ) : (paths (n+2) 0).card =
    (paths (n+1) 0).card + (paths (n+1) 1).card := by
  simp [paths,prev,Finset.card_union_of_disjoint (disjoint_paths _ (by decide : 0≠1))]

private theorem count_pos (n h : ℕ) : (paths (n+2) (h+1)).card =
    (paths (n+1) h).card + (paths (n+1) (h+1)).card + (paths (n+1) (h+2)).card := by
  have dh : Disjoint (paths (n+1) h) (paths (n+1) (h+1)) := disjoint_paths _ (by omega)
  have dl : Disjoint (paths (n+1) h ∪ paths (n+1) (h+1)) (paths (n+1) (h+2)) :=
    Finset.disjoint_union_left.mpr ⟨disjoint_paths _ (by omega),disjoint_paths _ (by omega)⟩
  simp only [paths, prev, Finset.card_map, Finset.card_union_of_disjoint dl,Finset.card_union_of_disjoint dh]


private noncomputable def row (M : PowerSeries ℚ) (h : ℕ) : PowerSeries ℚ :=
  X^h*((1-X)*M^(h+1))

private theorem row_zero (M : PowerSeries ℚ) (hm : M=1+X*M+X^2*M^2) :
    row M 0 = 1-X + X*(row M 0 + row M 1) := by
  simp only [row,pow_zero,pow_one,one_mul]
  linear_combination (1-X)*hm

private theorem row_pos (M : PowerSeries ℚ) (hm : M=1+X*M+X^2*M^2) (h : ℕ) :
    row M (h+1) = X*(row M h + row M (h+1) + row M (h+2)) := by
  simp only [row,pow_succ]
  linear_combination (X^h*X*(1-X)*M^h*M)*hm

private theorem row_base (M : PowerSeries ℚ) (hm : M=1+X*M+X^2*M^2) (h : ℕ) :
    coeff 0 (row M h) = if h=0 then 1 else 0 := by
  have m0 : constantCoeff M=1 := by
    simpa using congrArg constantCoeff hm
  cases h <;> simp [row,coeff_zero_eq_constantCoeff_apply,m0]

private theorem row_card (M : PowerSeries ℚ) (hm : M=1+X*M+X^2*M^2) (n h : ℕ) :
    coeff n (row M h) = ((paths n h).card : ℚ) := by
  induction n using Nat.twoStepInduction generalizing h with
  | zero =>
    rw [row_base _ hm]; simp only [paths]; split_ifs <;> simp
  | one =>
    cases h with
    | zero =>
      rw [row_zero M hm, map_add, shift_one _ 0, map_add, row_base M hm, row_base M hm]
      norm_num [paths,coeff_one]
    | succ h =>
      rw [row_pos M hm h,shift_one _ 0]
      simp only [map_add,row_base M hm,paths]
      split_ifs <;> simp_all
  | more n _ ih =>
    cases h with
    | zero =>
      rw [row_zero M hm, map_add,shift_one _ (n+1),map_add,ih,ih,count_zero]
      simp [coeff_one,coeff_X]
    | succ h =>
      rw [row_pos M hm h,shift_one _ (n+1),map_add,map_add,ih,ih,ih,count_pos]
      push_cast; rfl

theorem bridge (M : PowerSeries ℚ) (hm : M = 1+X*M+X^2*M^2) (n : ℕ) :
    (a n : ℚ) = coeff n (X^4*(1-X)*M^5) := by
  rw [acard]
  simpa [row,mul_assoc] using (row_card M hm n 4).symm

end WalkMotzkin
namespace WalkMotzkin
open OMA.S_oeis_a026110 PowerSeries

noncomputable def E (s : PowerSeries ℚ) : PowerSeries ℚ :=
  X * PowerSeries.derivative ℚ s

noncomputable def operator (G : PowerSeries ℚ) : PowerSeries ℚ :=
  -(E (E G)) - 2*E G + 24*G + X*(4*E (E G)+7*E G-48*G) +
  X^2*(-2*E (E G)+3*E G+32*G) + X^3*(-4*E (E G)-11*E G) +
  X^4*(3*E (E G)+3*E G)

private theorem coeff_E (s : PowerSeries ℚ) (n : ℕ) : coeff n (E s) = n * coeff n s := by
  cases n with
  | zero => simp [E]
  | succ n =>
    rw [E,shift_one,coeff_derivative,Nat.cast_succ,mul_comm]

private theorem extract (G : PowerSeries ℚ) (ha : ∀ n, (a n : ℚ) = coeff n G)
    (hd : operator G = 0) : type_of% @OMA.S_oeis_a026110.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  apply_fun coeff (k+8) at hd
  apply (Int.cast_inj (α := ℚ)).mp
  simp [operator, ← map_ofNat C, coeff_X_pow_mul', coeff_E, ← ha] at hd ⊢
  linear_combination hd

theorem from_operator (M : PowerSeries ℚ) (hm : M = 1+X*M+X^2*M^2)
    (hd : operator (X^4*(1-X)*M^5)=0) : type_of% @OMA.S_oeis_a026110.main :=
  extract _ (bridge M hm) hd

end WalkMotzkin
namespace WalkMotzkin
open PowerSeries
private abbrev PS := PowerSeries ℚ
private theorem e_mul (a b : PS) : E (a*b) = E a*b+a*E b := by
  simp only [E,Derivation.leibniz,smul_eq_mul]; ring
theorem motzkin_operator (M : PS) (hm : M=1+X*M+X^2*M^2) :
    operator (X^4*(1-X)*M^5)=0 := by
  let w : PS := X*M
  have hw : w=X*(1+w+w^2) := by dsimp [w]; linear_combination X*hm
  have hg : X^4*(1-X)*M^5 = w^4+w^6 := by
    dsimp [w]; linear_combination X^4*M^4*hm
  rw [hg]
  let v := E w
  let b := E v
  let d : PS := 1-X*(1+2*w)
  let L : PS := 4*w^3+6*w^5
  let J : PS := 12*w^2+30*w^4
  have hd : d ≠ 0 := fun h => by simpa [d] using congrArg constantCoeff h
  have h₁ : d*v=w := by
    have h := congrArg E hw
    simp [E, Derivation.leibniz] at h
    dsimp only [d, v, E]
    linear_combination X*h-hw
  have h₂ : d*b=(2-d)*v+2*X*v^2 := by
    have h := congrArg E h₁
    simp [E, d, Derivation.leibniz, ← map_ofNat C] at h
    simp only [map_ofNat] at h
    dsimp only [d, b, v, E] at h ⊢
    linear_combination X*h
  have h₃ : E (w^4+w^6)=L*v := by
    simp [L, E, v, ← map_ofNat C]
    simp only [map_ofNat]
    ring
  have hL : E L=J*v := by
    simp [L, J, E, v, Derivation.leibniz, ← map_ofNat C]
    simp only [map_ofNat]
    ring
  have h₄ : E (E (w^4+w^6)) = J*v^2+L*b := by
    rw [h₃,e_mul,hL]; dsimp only [b]; ring
  apply (mul_eq_zero.mp (show d^3 * operator (w^4+w^6) = 0 from ?_)).resolve_left (pow_ne_zero _ hd)
  unfold operator; rw [h₄,h₃]
  let A : PS := -1+4*X-2*X^2-4*X^3+3*X^4
  let B : PS := -2+7*X+3*X^2-11*X^3+3*X^4
  let Q : PS := 8*w^4*(-3*w + X^4*(32*w^3+37*w^2+35*w+15) +
    X^3*(-48*w^3-55*w^2-64*w-45) + X^2*(24*w^3+27*w^2+20*w+45) + X*(-9*w^2+12*w-15))
  linear_combination (norm := (dsimp only [A,B,Q,d,J,L]; ring))
    A*L*d^2*h₂ +
    (A*(d*J+2*X*L)*(d*v+w)+A*d*L*(2-d)+B*d^2*L)*h₁ + Q*hw
end WalkMotzkin

theorem OMA.solution : type_of% @OMA.S_oeis_a026110.main := by
  obtain ⟨M,hm⟩ := WalkMotzkin.exists_mot
  exact WalkMotzkin.from_operator M hm (WalkMotzkin.motzkin_operator M hm)
