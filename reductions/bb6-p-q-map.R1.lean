import OMAStatements.S_bb6_p_q_map
import Mathlib.Tactic

-- Q coordinate U from @csjune. The signed residue calculation is
-- reused from my reduction of bb6-sheep-map (#399963).
namespace OMA.R_bb6_p_q_map_R1
open OMA.S_bb6_p_q_map

-- At an ordinary odd exit, the next P is itself dangerous.
def H1 : Prop :=
  ∀ t u b a k : ℕ, run t = some (.Q (u-2) b) →
    5 ≤ u → u%2 = 1 → b+2*u = u*2^a+a → (a=1 ∨ a=2) →
    u*(2^(a+1)+1)+2*a+1 ≠ 2^(k+1)

-- A positive number of P-to-P moves intervenes.
def H2 : Prop :=
  ∀ t u b a j k : ℕ, run t = some (.Q (u-2) b) →
    5 ≤ u → u%2 = 1 → b+2*u = u*2^a+a → 0 < a → 0 < j →
    let c := 3^j*(2*a+3)-2^(j+1)
    2^a+1 ≤ c →
    3^j*u*(2^(a+1)+1)+c ≠ 2^(k+j+1)

theorem residue (a k : ℕ) : ∃ j ≤ a,
    2^k % (2^(a+1)+1) = 2^j ∨
    2^k % (2^(a+1)+1) + 2^j = 2^(a+1)+1 := by
  let M := 2^(a+1)+1
  have mp : 1 < M := by unfold M; exact Nat.succ_lt_succ (by positivity)
  change ∃ j ≤ a, 2^k % M = 2^j ∨ 2^k % M + 2^j = M
  induction k with
  | zero => exact ⟨0, Nat.zero_le _, .inl (Nat.mod_eq_of_lt mp)⟩
  | succ k ih =>
    obtain ⟨j,hj,h⟩ := ih
    have he : 2^(k+1) % M = (2^k % M * 2) % M := by
      rw [pow_succ, Nat.mod_mul_mod]
    rw [he]
    by_cases e : j = a
    · subst j
      refine ⟨0, by omega, ?_⟩
      have hm : M = 2^a*2+1 := by simp [M,pow_succ]
      rcases h with h|h
      · right
        rw [Nat.mod_eq_of_lt (by omega), pow_zero]
        omega
      · left
        rw [show 2^k % M * 2 = 1 + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt mp, pow_zero]
    · refine ⟨j+1, by omega, ?_⟩
      have hl : 2^(j+1) < M :=
        Nat.lt_succ_of_le (Nat.pow_le_pow_right (by decide) (by omega))
      have hp : 0 < 2^(j+1) := by positivity
      rw [pow_succ] at hl hp ⊢
      rcases h with h|h
      · left
        rw [h, Nat.mod_eq_of_lt hl]
      · right
        rw [show 2^k % M * 2 = (M - 2^j*2) + M by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega

theorem large (a k c q : ℕ) (hc : c%2=1) (hl : 3 ≤ c)
    (h : q*(2^(a+1)+1) + c = 2^k) : 2^a+1 ≤ c := by
  by_contra! he
  obtain ⟨j,hj,hp⟩ := residue a k
  have hu := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj
  have hb : c < 2^(a+1)+1 := by rw [pow_succ]; omega
  rw [← h, mul_comm q, Nat.mul_add_mod, Nat.mod_eq_of_lt hb] at hp
  rcases hp with hp|hp
  · cases j with
    | zero => norm_num at hp; omega
    | succ j => rw [pow_succ] at hp; omega
  · rw [pow_succ] at hp
    omega

set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → type_of% @OMA.S_bb6_p_q_map.main := by
  intro h1 h2
  let Safe := fun x : ℕ => ∀ j k : ℕ, 3^j*(x+1) ≠ 2^j*(2^k+1)

  have evenBase (x i : ℕ) (e : x%2=0) (lo : 2^i < x) (hi : x < 2^(i+1)) : Safe x := by
    intro j k h
    match j with
    | 0 =>
      simp at h
      by_cases hk : k ≤ i
      · have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk
        omega
      · have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show i+1 ≤ k by omega)
        omega
    | j+1 =>
      have ho : Odd (3^(j+1)*(x+1)) := Odd.mul (Odd.pow (by decide : Odd (3:ℕ))) (by
        exact ⟨x/2,by omega⟩)
      rw [h,pow_succ] at ho
      obtain ⟨v,hv⟩ := ho
      rw [mul_right_comm] at hv
      omega

  have pull (x y : ℕ) (e : 2*(y+1)=3*(x+1)) (s : Safe x) : Safe y := by
    intro j k h
    apply s (j+1) k
    rw [pow_succ,pow_succ]
    linear_combination 2 * h - 3^j * e

  have cubic (a : ℕ) (ha : 20 ≤ a) : (3*a+11)^3 < 2^a := by
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ a ha ih =>
      rw [pow_succ 2]
      have hx : (3*(a+1)+11)^3 ≤ 2*(3*a+11)^3 := by
        obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le ha
        ring_nf
        gcongr <;> omega
      omega

  have correction (a j : ℕ) (h : 3 ≤ a) : 2^(j+1)+1 ≤ 3^j*a := by
    have := Nat.pow_le_pow_left (show 2 ≤ 3 by decide) j
    have hp : 0 < 2^j := by positivity
    rw [pow_succ]
    nlinarith


  have big (a p c x : ℕ) (ha : 20 ≤ a) (hp : 1 ≤ p)
      (lo : 3 ≤ c) (hi : c ≤ 3*a+11) (e : 2*(x+1) = p*2^a+c) : Safe x := by
    intro j k h
    have small : c^3 < 2^a := lt_of_le_of_lt (Nat.pow_le_pow_left hi 3) (cubic a ha)
    have hc : c < 2^a := lt_of_le_of_lt (by simpa using
      (Nat.pow_le_pow_right (show 0 < c by omega) (show 1 ≤ 3 by decide))) small
    have eq : 3^j*(p*2^a+c) = 2^(j+1)*(2^k+1) := by
      rw [← e,pow_succ]
      linear_combination 2*h
    have cp : Nat.Coprime (2^(j+1)) (3^j) :=
      ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
    have dv := cp.dvd_of_dvd_mul_left (show 2^(j+1) ∣ 3^j*(p*2^a+c) from ⟨_,eq⟩)
    have ja : j+1 ≤ a := by
      by_contra! g
      have hd := (pow_dvd_pow 2 g.le).trans dv
      have : 2^a ∣ c := (Nat.dvd_add_right (dvd_mul_left _ p)).mp hd
      exact (Nat.le_of_dvd (by omega) this).not_gt hc
    have dv' : 2^(j+1) ∣ c := (Nat.dvd_add_right
      (dvd_mul_of_dvd_right (pow_dvd_pow _ ja) p)).mp dv
    have le := Nat.le_of_dvd (by omega) dv'
    have sq : 3^j ≤ c^2 := by
      calc
        _ ≤ (2^2)^j := Nat.pow_le_pow_left (by decide) _
        _ = (2^j)^2 := by rw [← pow_mul,mul_comm,pow_mul]
        _ ≤ c^2 := Nat.pow_le_pow_left (le_trans
          (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega)) le) _
    have ub : 3^j*c < 2^a := by rw [pow_succ] at small; exact lt_of_le_of_lt (Nat.mul_le_mul_right c sq) small
    have lb := correction c j lo
    have diff : 3^j*p*2^a + 3^j*c = 2^(j+1+k)+2^(j+1) := by
      rw [pow_add]
      linear_combination eq
    have gg : 2^a ≤ 3^j*p*2^a := Nat.le_mul_of_pos_left _ (by positivity)
    have ag : a ≤ j+1+k := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (by omega)
    have dn : 2^a ∣ 3^j*c-2^(j+1) := by
      rw [show 3^j*c-2^(j+1) = 2^(j+1+k)-3^j*p*2^a by omega]
      exact Nat.dvd_sub (pow_dvd_pow _ ag) (dvd_mul_left _ _)
    have := Nat.le_of_dvd (by omega) dn
    omega

  have oddBase (x y : ℕ) (e : 2*(y+1) = 3*(x+1)) (gt : 1 < x) (s : Safe y) : Safe x := by
    intro j k h
    cases j with
    | zero =>
      simp at h
      cases k with
      | zero => simp at h; omega
      | succ k => rw [pow_succ] at h; omega
    | succ j =>
      apply s j k
      rw [pow_succ,pow_succ] at h
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      linear_combination h + 3^j*e

  let test := fun x i => Nat.rec (motive := fun _ => ℕ → Bool)
    (fun _ => false)
    (fun _ f y => if y%2 = 0 then decide (2^y.log2 < y ∧ y < 2^(y.log2+1))
      else decide (1 < y) && f ((3*y+1)/2)) i x
  have pass (x i : ℕ) (h : test x i) : Safe x := by
    induction i generalizing x with
    | zero => contradiction
    | succ i ih =>
      change (if x%2 = 0 then decide (2^x.log2 < x ∧ x < 2^(x.log2+1))
        else decide (1 < x) && test ((3*x+1)/2) i) = true at h
      split at h
      · next e =>
        rw [decide_eq_true_eq] at h
        exact evenBase x _ e h.1 h.2
      · next e =>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        exact oddBase x _ (by omega) h.1 (ih _ h.2)

  let special := fun a : ℕ => if a%2 = 0 then 3*2^a+a+2 else 3*(3*2^a+a+3)/2

  have exc (a : ℕ) (ha : 3 ≤ a) : Safe (special a) := by
    have ev : 2^a%2=0 := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a by omega)
      rw [hj,pow_add]
      omega
    by_cases e : a < 20
    · have ht : ∀ n : Fin 20, 3 ≤ n.val → test (special n.val) 5 = true := by decide +kernel
      exact pass (special a) 5 (ht ⟨a,e⟩ ha)
    unfold special
    split
    · exact big a 6 (2*a+6) _ (by omega) (by decide) (by omega) (by omega) (by omega)
    · exact big a 9 (3*a+11) _ (by omega) (by decide) (by omega) (by omega) (by omega)

  have smallExp (a : ℕ) (ha : 1 ≤ a) (e : 2^a+1 ≤ 2*a+1) : a=1 ∨ a=2 := by
    by_contra! g
    have gt (n : ℕ) (hn : 3 ≤ n) : 2*n < 2^n := by
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ n hn ih => rw [pow_succ]; omega
    have := gt a (by omega)
    omega

  have regular (t u b a x : ℕ)
      (r : run t = some (.Q (u-2) b)) (hu : 5 ≤ u) (odd : u%2 = 1)
      (hb : b+2*u = u*2^a+a) (ha : 0 < a)
      (ex : 2*(x+1) = u*(2^(a+1)+1)+2*a+3) : Safe x := by
    intro j k h
    let c := 3^j*(2*a+3)-2^(j+1)
    have d : c+2^(j+1) = 3^j*(2*a+3) := Nat.sub_add_cancel (by
      have := correction (2*a+3) j (by omega)
      omega)
    have cp : c%2 = 1 ∧ 3 ≤ c := by
      have ho : Odd (3^j*(2*a+3)) := Odd.mul (Odd.pow (by decide : Odd (3:ℕ)))
        ⟨a+1,by omega⟩
      obtain ⟨v,hv⟩ := ho
      rw [pow_succ] at d
      have hh := correction (2*a+1) j (by omega)
      rw [pow_succ] at hh
      have hp : 0 < 3^j := by positivity
      rw [show 3^j*(2*a+3)=3^j*(2*a+1)+2*3^j by ring] at d hv
      omega
    have eq : 3^j*u*(2^(a+1)+1)+c = 2^(k+j+1) := by
      rw [pow_succ 2 (k+j),pow_add]
      rw [pow_succ] at d
      linear_combination 2*h - 3^j*ex + d
    have sz := large a _ _ _ cp.1 cp.2 eq
    cases j with
    | zero =>
      have hc : c = 2*a+1 := by norm_num at d; omega
      apply h1 t u b a k r hu odd hb (smallExp a ha (by omega))
      rw [hc] at eq
      simpa [add_assoc] using eq
    | succ j =>
      exact h2 t u b a (j+1) k r hu odd hb ha (by omega) sz eq

  let Live : Mode → Prop := fun
    | .P n => 14 ≤ n+7 ∧ Safe (n+7)
    | .Q n b => ∃ a : ℕ, 0 < a ∧ b+2*(n+2) = (n+2)*2^a+a ∧
      14 ≤ (n+2)*2^a ∧ Safe ((n+2)*2^a)

  have enter (m : ℕ) (hb : 14 ≤ 2*(m+2)) (s : Safe (2*(m+2))) : Live (.Q m 1) := by
    refine ⟨1, by decide, by omega, ?_, ?_⟩
    · omega
    · rwa [pow_one,mul_comm]

  have rare (a b : ℕ) (ha : 0 < a) (hb : b+6 = 3*2^a+a) (hx : 14 ≤ 3*2^a) :
      ∃ d, step (.Q 1 b) = some d ∧ Live d := by
    have h3 : 3 ≤ a := by
      by_contra! h
      have := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show a ≤ 2 by omega)
      omega
    have ev : 2^a%2=0 := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le ha
      rw [hj,pow_add]; omega
    have good := exc a h3
    unfold special at good
    rw [step]
    split
    · rw [if_neg (by omega)] at good
      refine ⟨_, rfl, ?_⟩
      change 14 ≤ 3*(b/2)+8+7 ∧ Safe (3*(b/2)+8+7)
      exact ⟨by omega, by rwa [show 3*(b/2)+8+7 = 3*(3*2^a+a+3)/2 by omega]⟩
    · rw [if_pos (by omega)] at good
      refine ⟨_, rfl, enter _ (by omega) ?_⟩
      rwa [show 2*(b/2+2+2) = 3*2^a+a+2 by omega]

  have advance (t : ℕ) (p : Mode) (r : run t = some p)
      (h : Live p) : ∃ d, step p = some d ∧ Live d := by
    cases p with
    | P n =>
      obtain ⟨hn,s⟩ := h
      rw [step]
      split
      · refine ⟨_,rfl,?_⟩
        change 14 ≤ 3*(n/2)+4+7 ∧ Safe (3*(n/2)+4+7)
        exact ⟨by omega,pull (n+7) _ (by omega) s⟩
      · refine ⟨_,rfl,enter _ (by omega) ?_⟩
        rwa [show 2*(n/2+2+2)=n+7 by omega]
    | Q n b =>
      obtain ⟨a,ha,hb,hx,s⟩ := h
      match n with
      | 0 =>
        exfalso
        apply s 0 (a+1)
        rw [pow_succ]
        simp [mul_comm]
      | 1 => exact rare a b ha hb hx
      | n+2 =>
        rw [step]
        split
        · refine ⟨_,rfl,?_⟩
          change 14 ≤ b+5*(n/2)+6+7 ∧ Safe (b+5*(n/2)+6+7)
          refine ⟨by omega,regular t (n+2+2) b a _ r (by omega) (by omega) hb ha ?_⟩
          rw [pow_succ, mul_add (n+2+2), ← mul_assoc]
          omega
        · have ep : (n/2+2)*2^(a+1) = (n+2+2)*2^a := by
            rw [pow_succ,← mul_assoc,mul_right_comm,show (n/2+2)*2=n+2+2 by omega]
          refine ⟨_,rfl,?_⟩
          exact ⟨a+1,by omega,by omega,by omega,by rwa [ep]⟩

  have inv (t : ℕ) : ∃ d, run (t+1) = some d ∧ Live d := by
    induction t with
    | zero =>
      refine ⟨.P 7,rfl,?_⟩
      exact ⟨by decide,evenBase 14 3 (by decide) (by decide) (by decide)⟩
    | succ t ih =>
      obtain ⟨p,r,h⟩ := ih
      obtain ⟨d,e,u⟩ := advance _ _ r h
      exact ⟨d,by rw [run,r]; exact e,u⟩
  intro n
  cases n with
  | zero => exact Option.some_ne_none _
  | succ t =>
    obtain ⟨d,r,_⟩ := inv t
    rw [r]
    exact Option.some_ne_none _

end OMA.R_bb6_p_q_map_R1
