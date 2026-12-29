import OMAStatements.S_bb6_sheep_map
import Mathlib.Tactic

-- Shift by three as in Daniel Yuan's analysis on the BBChallenge wiki.
-- The signed residue test extends the observation attributed there to Aristotle.
namespace OMA.R_bb6_sheep_map_R1
open OMA.S_bb6_sheep_map

-- A word lists successive inverse branches, starting at the hazard.
def H1 : Prop :=
  let f := fun (v : ℕ × ℕ) (b : Bool) =>
    if b then (5*v.1,3*v.1+4*v.2) else (3*v.1,2*v.2)
  ∀ (t a y k : ℕ) (w : List Bool),
    2 ≤ a → 5 ≤ y → y%2 = 1 → run t = some (y*2^a-3,2) →
    let v := w.foldl f (1,1)
    let c := v.1*(2*a-3) + 2*v.2
    2^a+1 ≤ c →
    v.1*y*(2^(a+1)+1) + c ≠ 2^(k+1)

-- The exceptional branch gives a separate arithmetic question.
def H2 : Prop :=
  let f := fun (v : ℕ × ℕ) (b : Bool) =>
    if b then (5*v.1,3*v.1+4*v.2) else (3*v.1,2*v.2)
  ∀ (a k : ℕ) (w : List Bool), 2 ≤ a →
    let v := w.foldl f (1,1)
    let c := v.1*(a+2) + v.2
    2^a ∣ c →
    v.1*3*2^a + c ≠ 2^k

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

theorem code :
    let f := fun (v : ℕ × ℕ) (b : Bool) =>
      if b then (5*v.1,3*v.1+4*v.2) else (3*v.1,2*v.2)
    ∀ w : List Bool, let v := w.foldl f (1,1)
      v.1%2 = 1 ∧ 0 < v.2 := by
  intro f w
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w b ih =>
    rw [List.foldl_append]
    cases b <;> simp only [List.foldl_cons,List.foldl_nil,f, Bool.false_eq_true, ↓reduceIte] at * <;> omega

theorem seed :
    let f := fun (v : ℕ × ℕ) (b : Bool) =>
      if b then (5*v.1,3*v.1+4*v.2) else (3*v.1,2*v.2)
    ∀ (w : List Bool) (k : ℕ), let v := w.foldl f (1,1)
      v.1 * (28-1) + v.2 ≠ 2^k := by
  intro f w k
  cases w using List.reverseRecOn with
  | nil =>
    change 28 ≠ 2^k
    by_cases h : k ≤ 4
    · have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h
      norm_num at this
      omega
    · have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 5 ≤ k by omega)
      norm_num at this
      omega
  | append_singleton w b =>
    have hc : (w.foldl f (1,1)).1%2 = 1 ∧ 0 < (w.foldl f (1,1)).2 := code w
    rw [List.foldl_append]
    have hk : 2^k ≤ 2 ∨ 2^k % 4 = 0 := by
      match k with
      | 0 | 1 => decide
      | k+2 => right; rw [pow_add]; omega
    cases b <;> simp only [List.foldl_cons,List.foldl_nil,f, Bool.false_eq_true, ↓reduceIte] at * <;> omega

theorem transfer (reg : H1) (ex : H2) :
    let f := fun (v : ℕ × ℕ) (b : Bool) =>
      if b then (5*v.1,3*v.1+4*v.2) else (3*v.1,2*v.2)
    let safe := fun X : ℕ => ∀ (w : List Bool) (k : ℕ),
      let v := w.foldl f (1,1)
      v.1*(X-1)+v.2 ≠ 2^k
    ∀ t a y X S : ℕ, 28 ≤ X → X = y*2^a → run t = some (X-3,2) →
      safe X → 3 ≤ y → y%2 = 1 →
      (if y = 3 then S = X+a+3 else 2*S+1 = 2*X+2*a+y) → safe S := by
  intro f safe t a y X S hx scale entry prev hy odd formula w k v0 bad
  let v := w.foldl f (1,1)
  have hv : v.1%2 = 1 ∧ 0 < v.2 := code w
  have hvp : 1 ≤ v.1 := by omega
  change v.1*(S-1)+v.2 = 2^k at bad
  by_cases e : y = 3
  · rw [if_pos e] at formula
    have ha : 2 ≤ a := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show a ≤ 1 by omega)
      rw [e] at scale
      omega
    have eq : v.1*3*2^a + (v.1*(a+2)+v.2) = 2^k := by
      rw [← bad, show S-1 = 3*2^a+(a+2) by rw [e] at scale; omega]
      ring
    have hak : a ≤ k := by
      have he : 2^a ≤ 2^k := by nlinarith [Nat.mul_le_mul_right (2^a) hvp]
      exact Nat.le_of_not_gt (fun he' => (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) he').not_ge he)
    have hd : 2^a ∣ v.1*(a+2)+v.2 := by
      have h := pow_dvd_pow (2:ℕ) hak
      rw [← eq] at h
      exact (Nat.dvd_add_right (dvd_mul_left _ _)).mp h
    exact ex a k w ha hd eq
  rw [if_neg e] at formula
  match a with
  | 0 =>
    have ph := prev (w ++ [false]) (k+1)
    rw [List.foldl_append] at ph
    change 3*v.1*(X-1)+2*v.2 ≠ 2^(k+1) at ph
    apply ph
    simp only [pow_zero, mul_one] at scale
    rw [pow_succ, ← bad]
    have h := congrArg (fun z => v.1*z) (show 3*(X-1) = 2*(S-1) by omega)
    nlinarith only [h]
  | 1 =>
    have ph := prev (w ++ [true]) (k+2)
    rw [List.foldl_append] at ph
    change 5*v.1*(X-1)+(3*v.1+4*v.2) ≠ 2^(k+2) at ph
    apply ph
    simp only [pow_one] at scale
    rw [pow_add, ← bad]
    have h := congrArg (fun z => v.1*z) (show 5*(X-1)+3 = 4*(S-1) by omega)
    nlinarith only [h]
  | j+2 =>
    let a := j+2
    let c := v.1*(2*a-3)+2*v.2
    have co : c%2 = 1 := by
      unfold c
      have : (2*a-3)%2 = 1 := by unfold a; omega
      rw [Nat.add_mod,Nat.mul_mod, hv.1,this]
      omega
    have cp : 3 ≤ c := by
      have hu : 1 ≤ 2*a-3 := by unfold a; omega
      have hm := Nat.mul_le_mul hvp hu
      unfold c
      omega
    have eq : v.1*y*(2^(a+1)+1)+c = 2^(k+1) := by
      rw [pow_succ 2 a, pow_succ 2 k, ← bad]
      have h := congrArg (fun z => v.1*z)
        (show 2*(S-1) = 2*X+y+(2*a-3) by unfold a; omega)
      change X = y*2^a at scale
      rw [scale] at h
      unfold c
      nlinarith only [h]
    subst X
    exact reg t a y k w (by unfold a; omega) (by omega) odd entry (large a _ _ _ co cp eq) eq

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → type_of% @OMA.S_bb6_sheep_map.main := by
  intro reg ex
  let f := fun (v : ℕ × ℕ) (b : Bool) =>
      if b then (5*v.1,3*v.1+4*v.2) else (3*v.1,2*v.2)
  let safe := fun X : ℕ => ∀ (w : List Bool) (k : ℕ),
      let v := w.foldl f (1,1)
      v.1*(X-1)+v.2 ≠ 2^k
  have live (n : ℕ) : ∀ i t m b X a : ℕ,
      run i = some (m,b) → run t = some (X-3,2) → 28 ≤ X → safe X →
      X = (m+3)*2^a → b+(m+3) = X+a+2 → run (i+n) ≠ none := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i t m b X a now entry hx good scale sum
      cases n with
      | zero => simp [now]
      | succ n =>
        rw [show i+(n+1) = i+1+n by omega]
        match m with
        | 0 =>
          have one : run (i+1) = some (2,b-1) := by
            rw [run, now]
            change step (0,b) = _
            cases b with
            | zero => omega
            | succ z => rfl
          cases n with
          | zero => simp [one]
          | succ r =>
            let S := X+a+3
            have hs : 28 ≤ S := by unfold S; omega
            have two : run (i+1+1) = some (S-3,2) := by
              rw [run, one]
              change some (0+(b-1)+2,2) = _
              rw [show 0+(b-1)+2 = S-3 by unfold S; omega]
            have ng : safe S := transfer reg ex t a 3 X S hx scale entry good
              (by decide) (by decide) (by simp [S])
            rw [show i+1+(r+1) = i+1+1+r by omega]
            exact ih r (by omega) _ _ _ _ S 0 two two hs ng (by simp; omega) (by omega)
        | 1 =>
          have g := good [] (a+2)
          change 1*(X-1)+1 ≠ 2^(a+2) at g
          rw [pow_add] at g
          norm_num at scale g
          omega
        | u+2 =>
          by_cases he : u%2 = 0
          · let S := 3*(u/2)+b+5
            have hs : 28 ≤ S := by unfold S; omega
            have one : run (i+1) = some (S-3,2) := by
              rw [run, now]
              change step (u+2,b) = _
              simp [step,he,S]
            have ng : safe S := transfer reg ex t a (u+2+3) X S hx scale entry good
              (by omega) (by omega) (by simp [S]; omega)
            exact ih n (by omega) _ _ _ _ S 0 one one hs ng (by simp; omega) (by omega)
          · have one : run (i+1) = some (u/2,u/2+b+4) := by
              rw [run, now]
              change step (u+2,b) = _
              simp [step,he]
            apply ih n (by omega) _ _ _ _ X (a+1) one entry hx good _ (by omega)
            rw [show u+2+3 = (u/2+3)*2 by omega] at scale
            rw [pow_succ]
            nlinarith only [scale]
  have init : run 6 = some (25,2) := by rfl
  intro j
  by_cases h : j < 6
  · interval_cases j <;> simp [run,step]
  rw [show j = 6+(j-6) by omega]
  exact live (j-6) 6 6 25 2 28 0 init init (by decide) seed rfl rfl

end OMA.R_bb6_sheep_map_R1
