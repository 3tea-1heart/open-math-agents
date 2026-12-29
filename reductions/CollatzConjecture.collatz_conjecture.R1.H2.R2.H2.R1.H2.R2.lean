import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R2.H2.R1.H2.R2 of step CollatzConjecture.collatz_conjecture.R1.H2.R2.H2.R1.H2
-- Credit: @everysinglething
-- The lone-1 case (no internal bs entry equal to 1) is proved via the cycle product inequality.
-- The remaining cases are split by whether bs contains exactly one or at least two 1s.

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R1_H2_R2

open Finset Function

private def bfactor (b : ℕ) : ℚ := if b = 1 then (5 : ℚ) / 3 else (5 : ℚ) / 6

private def B (bs : List ℕ) : ℚ := (5 : ℚ) / 3 * (bs.map bfactor).prod

private theorem bfactor_pos (b : ℕ) : 0 < bfactor b := by
  unfold bfactor
  split_ifs <;> norm_num

private theorem B_pos : ∀ bs : List ℕ, 0 < B bs
  | [] => by unfold B; norm_num
  | a :: bs => by
      unfold B
      rw [List.map_cons, List.prod_cons]
      exact mul_pos (by norm_num) (mul_pos (bfactor_pos a) (List.prod_pos (fun x hx => by
        rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
        exact bfactor_pos b)))

private theorem reach_back {f : ℕ → ℕ} (hf : f 1 = 1) {x t s : ℕ} (path : f^[s] x = t)
    (safe : ∀ j, f^[j] t ≠ 1) : ∀ j, f^[j] x ≠ 1 := by
  intro j hj
  apply safe j
  rw [← path, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hj]
  exact Function.iterate_fixed hf s

private theorem never {f : ℕ → ℕ} (hf : f 1 = 1) {t s : ℕ} (h : 1 < t)
    (hs : 0 < s) (cycle : f^[s] t = t) : ∀ j, f^[j] t ≠ 1 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro he
    by_cases hb : j < s
    · have : f^[s] t = 1 := by
        rw [← Nat.sub_add_cancel hb.le, Function.iterate_add_apply, he]
        exact Function.iterate_fixed hf _
      omega
    · apply ih (j-s) (by omega)
      rwa [← Nat.sub_add_cancel (Nat.le_of_not_lt hb), Function.iterate_add_apply, cycle] at he

private theorem edge {f : ℕ → ℕ} (hf : ∀ n, f n = (fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)
    {a x y : ℕ} (ha : 1 ≤ a) (he : 2^a*y = 3*x+1) :
    x % 2 = 1 ∧ (y % 2 = 1 → f^[a] x = y) := by
  have half : ∀ k z : ℕ, f^[k] (2^k * z) = z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply, pow_succ, mul_comm (2^k), mul_assoc, hf]
      simpa using ih z
  rcases a with _ | a
  · omega
  rw [pow_succ, mul_comm (2^a), mul_assoc] at he
  have hx : x % 2 = 1 := by omega
  refine ⟨hx, fun hy => ?_⟩
  rw [Function.iterate_succ_apply, hf]
  by_cases hx1 : x = 1
  · have hy1 : y = 1 := by
      have hle := Nat.le_mul_of_pos_left y (show 0 < (2:ℕ)^a from by positivity)
      omega
    have hfix : f 1 = 1 := by rw [hf]; decide
    simp [hx1, hy1, Function.iterate_fixed hfix]
  · simp only [hx, Nat.one_ne_zero, if_false, hx1, ← he, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact half a y

private theorem scaled {m x y t a s l : ℕ} (hx : m ≤ x) (hy : 0 < y)
    (step : 2^a*y = 3*x+1)
    (tail : 2^s*t*m^l ≤ (3*m+1)^l*y) :
    2^(a+s)*t*m^(l+1) ≤ (3*m+1)^(l+1)*x := by
  have hxy : 2^a*y*m ≤ (3*m+1)*x := by rw [step]; nlinarith
  apply Nat.le_of_mul_le_mul_left _ hy
  calc
    y * (2^(a+s)*t*m^(l+1)) = (2^a*y*m)*(2^s*t*m^l) := by rw [pow_add]; ring
    _ ≤ ((3*m+1)*x)*((3*m+1)^l*y) := Nat.mul_le_mul hxy tail
    _ = y * ((3*m+1)^(l+1)*x) := by ring

private theorem sums (ds : List ℕ) :
    (List.foldr (fun b (p : ℕ × ℕ) => (p.1 + 1, 3 ^ p.1 + 2 ^ b * p.2)) (0, 0) ds).1 = ds.length ∧
    (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) ds).1 = ds.length ∧
    (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) ds).2 = ((List.foldr (fun b (p : ℕ × ℕ) => (p.1 + 1, 3 ^ p.1 + 2 ^ b * p.2)) (0, 0) ds).2 : ℤ) := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    simp [ih.1, ih.2.1, ih.2.2]

private theorem walk {m : ℕ} {f : ℕ → ℕ} (hf : ∀ n, f n = (fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)
    (cut : ∀ n, 0 < n → n < m → ∃ j, f^[j] n = 1)
    (bs : List ℕ) (x t : ℕ) (hp : ∀ b ∈ bs, 1 ≤ b)
    (he : 2^(bs.sum+1)*t = 3^(bs.length+1)*x +
      (List.foldr (fun b (p : ℕ × ℕ) => (p.1 + 1, 3 ^ p.1 + 2 ^ b * p.2)) (0, 0) (bs ++ [1])).2) :
    x % 2 = 1 ∧ 1 < t ∧ (t % 2 = 1 →
      f^[bs.sum+1] x = t ∧ ((∀ j, f^[j] t ≠ 1) →
      2^(bs.sum+1)*t*m^(bs.length+1) ≤ (3*m+1)^(bs.length+1)*x)) := by
  have hf1 : f 1 = 1 := by rw [hf]; decide
  have floorx : ∀ z j, z % 2 = 1 → f^[j] z = t → (∀ i, f^[i] t ≠ 1) → m ≤ z := by
    intro z j hz hzt hs
    by_contra! h
    obtain ⟨k, hk⟩ := cut z (by omega) h
    exact reach_back hf1 hzt hs k hk
  induction bs generalizing x with
  | nil =>
    simp at he
    obtain ⟨hx,ht⟩ := edge hf (show 1 ≤ 1 by decide) (x := x) (y := t) (by simpa using he)
    refine ⟨hx, by omega, fun ho => ⟨ht ho, fun hs => ?_⟩⟩
    have h := floorx x 1 hx (ht ho) hs
    simp
    nlinarith
  | cons a bs ih =>
    have ha := hp a (by simp)
    rw [List.sum_cons, Nat.add_assoc, List.length_cons, List.cons_append,
        List.foldr_cons, pow_add, pow_succ 3] at he
    simp only [(sums (bs ++ [1])).1, List.length_append, List.length_cons, List.length_nil,
        zero_add] at he
    have hd : 2^a ∣ 3^(bs.length+1)*(3*x+1) := by
      refine ⟨2^(bs.sum+1)*t - (List.foldr (fun b (p : ℕ × ℕ) => (p.1 + 1, 3 ^ p.1 + 2 ^ b * p.2)) (0, 0) (bs ++ [1])).2, ?_⟩
      rw [Nat.mul_sub]
      rw [mul_assoc (2^a)] at he
      rw [he]
      ring_nf
      omega
    obtain ⟨y, hy⟩ := ((show Nat.Coprime 2 3 by decide).pow a (bs.length+1)).dvd_of_dvd_mul_left hd
    have tail : 2^(bs.sum+1)*t = 3^(bs.length+1)*y + (List.foldr (fun b (p : ℕ × ℕ) => (p.1 + 1, 3 ^ p.1 + 2 ^ b * p.2)) (0, 0) (bs ++ [1])).2 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < (2:ℕ)^a by positivity)
      rw [← mul_assoc, he, Nat.mul_add (2^a), mul_left_comm (2^a) _ y, ← hy]
      ring
    obtain ⟨hyo, ht, ih'⟩ := ih y (fun b hb => hp b (List.mem_cons_of_mem _ hb)) tail
    obtain ⟨hxo, step⟩ := edge hf ha hy.symm
    refine ⟨hxo, ht, fun ho => ?_⟩
    obtain ⟨path, bound⟩ := ih' ho
    rw [List.sum_cons, Nat.add_assoc, List.length_cons]
    have join : f^[a+(bs.sum+1)] x = t := by
      rw [Nat.add_comm a, Function.iterate_add_apply, step hyo, path]
    exact ⟨join, fun hs => scaled (floorx x _ hxo join hs) (by omega : 0 < y) hy.symm (bound hs)⟩


private theorem walk_bound (bs : List ℕ) (hp : ∀ b ∈ bs, 1 ≤ b) :
    ∀ x t : ℕ, 3 ≤ x → t % 2 = 1 →
      2^(bs.sum+1)*t = 3^(bs.length+1)*x +
        (List.foldr (fun b (p : ℕ × ℕ) => (p.1 + 1, 3 ^ p.1 + 2 ^ b * p.2)) (0, 0) (bs ++ [1])).2 →
      (t : ℚ) ≤ (x : ℚ) * B bs := by
  induction bs with
  | nil =>
      intro x t hx ht he
      simp at he
      have heq : (2 : ℚ) * (t : ℚ) = 3 * (x : ℚ) + 1 := by exact_mod_cast he
      have hxq : (3 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
      unfold B bfactor
      simp
      nlinarith
  | cons a bs ih =>
      intro x t hx ht he
      have ha := hp a (by simp)
      have hpt : ∀ b ∈ bs, 1 ≤ b := fun b hb => hp b (List.mem_cons_of_mem _ hb)
      rw [List.sum_cons, Nat.add_assoc, List.length_cons, List.cons_append,
          List.foldr_cons, pow_add, pow_succ 3] at he
      simp only [(sums (bs ++ [1])).1, List.length_append, List.length_cons, List.length_nil,
          zero_add] at he
      have hd : 2^a ∣ 3^(bs.length+1)*(3*x+1) := by
        refine ⟨2^(bs.sum+1)*t - (List.foldr (fun b (p : ℕ × ℕ) => (p.1 + 1, 3 ^ p.1 + 2 ^ b * p.2)) (0, 0) (bs ++ [1])).2, ?_⟩
        rw [Nat.mul_sub]
        rw [mul_assoc (2^a)] at he
        rw [he]
        ring_nf
        omega
      obtain ⟨y, hy⟩ := ((show Nat.Coprime 2 3 by decide).pow a (bs.length+1)).dvd_of_dvd_mul_left hd
      have tail : 2^(bs.sum+1)*t = 3^(bs.length+1)*y + (List.foldr (fun b (p : ℕ × ℕ) => (p.1 + 1, 3 ^ p.1 + 2 ^ b * p.2)) (0, 0) (bs ++ [1])).2 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < (2:ℕ)^a by positivity)
        rw [← mul_assoc, he, Nat.mul_add (2^a), mul_left_comm (2^a) _ y, ← hy]
        ring
      let f : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2
      have hf : ∀ n, f n = (fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n := fun _ => rfl
      have hwalk := walk (m := 0) (f := f) hf (fun n hn h => by omega) bs y t hpt tail
      obtain ⟨hyo, ht1, hpath⟩ := hwalk
      have hy3 : 3 ≤ y := by
        have hyne : y ≠ 1 := by
          intro h1
          have hp1 := (hpath ht).1
          have hf1 : f 1 = 1 := by rw [hf]; decide
          have : f^[bs.sum+1] 1 = 1 := Function.iterate_fixed hf1 _
          rw [h1] at hp1
          omega
        omega
      have ihb := ih hpt y t hy3 ht tail
      have hfac : (y : ℚ) ≤ (x : ℚ) * bfactor a := by
        unfold bfactor
        by_cases ha1 : a = 1
        · subst a
          rw [if_pos rfl]
          have hyq : 3 * (x : ℚ) + 1 = 2 * (y : ℚ) := by exact_mod_cast hy
          have hxq : (3 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
          nlinarith
        · rw [if_neg ha1]
          have ha2 : 2 ≤ a := by omega
          have h4 : (4 : ℕ) ≤ 2^a := by
            have h := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha2
            simpa using h
          have h4y : 4 * y ≤ 3 * x + 1 := by
            have hle : 4 * y ≤ 2^a * y := Nat.mul_le_mul_right y h4
            rw [← hy] at hle
            exact hle
          have h4q : (4 : ℚ) * (y : ℚ) ≤ 3 * (x : ℚ) + 1 := by exact_mod_cast h4y
          have hxq : (3 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
          nlinarith
      have hBpos : 0 < B bs := B_pos bs
      have hmul : (y : ℚ) * B bs ≤ ((x : ℚ) * bfactor a) * B bs :=
        mul_le_mul_of_nonneg_right hfac hBpos.le
      have hBsucc : ((x : ℚ) * bfactor a) * B bs = (x : ℚ) * B (a :: bs) := by
        unfold B
        rw [List.map_cons, List.prod_cons]
        ring
      calc
        (t : ℚ) ≤ (y : ℚ) * B bs := ihb
        _ ≤ ((x : ℚ) * bfactor a) * B bs := hmul
        _ = (x : ℚ) * B (a :: bs) := hBsucc


private theorem Cint_pos :
    ∀ bs : List ℕ, 0 < (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2
  | [] => by norm_num
  | a :: bs => by
      rw [List.cons_append, List.foldr_cons]
      have ih := Cint_pos bs
      positivity

private theorem B_no_one (bs : List ℕ) (h : (1 : ℕ) ∉ bs) :
    B bs = (5 : ℚ) / 3 * ((5 : ℚ) / 6) ^ bs.length := by
  induction bs with
  | nil => simp [B]
  | cons a bs ih =>
      have ha : a ≠ 1 := by intro h1; exact h (by simp [h1])
      have hbs : (1 : ℕ) ∉ bs := fun hb => h (List.mem_cons_of_mem a hb)
      have hbf : bfactor a = (5 : ℚ) / 6 := by simp [bfactor, ha]
      calc
        B (a :: bs) = (5 : ℚ) / 3 * (bfactor a * (List.map bfactor bs).prod) := by
          simp [B, List.map_cons, List.prod_cons]
        _ = (5 : ℚ) / 3 * ((5 : ℚ) / 6 * (List.map bfactor bs).prod) := by rw [hbf]
        _ = (5 : ℚ) / 6 * ((5 : ℚ) / 3 * (List.map bfactor bs).prod) := by ring
        _ = (5 : ℚ) / 6 * ((5 : ℚ) / 3 * ((5 : ℚ) / 6) ^ bs.length) := by
          rw [show (5 : ℚ) / 3 * (List.map bfactor bs).prod = B bs from rfl, ih hbs]
        _ = (5 : ℚ) / 3 * ((5 : ℚ) / 6) ^ (a :: bs).length := by
          rw [List.length_cons, pow_succ]; ring

private theorem lone_one (bs : List ℕ) (hlen : 3 ≤ bs.length)
    (hp : ∀ d ∈ bs, 1 ≤ d) (hcount : bs.count 1 = 0)
    (hd : 0 < (2 : ℤ) ^ (bs.sum + 1) - 3 ^ (bs.length + 1)) :
    ¬ ((2 : ℤ) ^ (bs.sum + 1) - 3 ^ (bs.length + 1)) ∣
      (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2 := by
  intro hdvd
  let Cint : ℤ := (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2
  let Cnat : ℕ := (List.foldr (fun b (p : ℕ × ℕ) => (p.1 + 1, 3 ^ p.1 + 2 ^ b * p.2)) (0, 0) (bs ++ [1])).2
  have hCint : Cint = (Cnat : ℤ) := (sums (bs ++ [1])).2.2
  have hCpos : 0 < Cint := Cint_pos bs
  have hd' : 0 < (2 : ℤ) ^ (bs.sum + 1) - 3 ^ (bs.length + 1) := hd
  obtain ⟨q, hq⟩ := hdvd
  have hqpos : 0 < q := by
    have hDq : 0 < ((2 : ℤ) ^ (bs.sum + 1) - 3 ^ (bs.length + 1)) * q := by
      rw [← hq]; exact hCpos
    by_contra hqle
    push_neg at hqle
    have : ((2 : ℤ) ^ (bs.sum + 1) - 3 ^ (bs.length + 1)) * q ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hd'.le hqle
    omega
  let qn : ℕ := q.toNat
  have hqn : (qn : ℤ) = q := Int.toNat_of_nonneg hqpos.le
  have hqC : Cint = ((2 : ℤ) ^ (bs.sum + 1) - 3 ^ (bs.length + 1)) * q := hq
  have hEqZ : ((2 : ℤ) ^ (bs.sum + 1)) * (qn : ℤ) =
      ((3 : ℤ) ^ (bs.length + 1)) * (qn : ℤ) + (Cnat : ℤ) := by
    rw [hqn, ← hCint, hqC]
    ring
  have hEqN : 2 ^ (bs.sum + 1) * qn = 3 ^ (bs.length + 1) * qn + Cnat := by
    exact_mod_cast hEqZ
  let f : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2
  have hf : ∀ n, f n = (fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n := fun _ => rfl
  have hwalk := walk (m := 0) (f := f) hf (fun n hn h => by omega) bs qn qn hp hEqN
  obtain ⟨hqodd, hqgt1, _⟩ := hwalk
  have hq3 : 3 ≤ qn := by omega
  have hbound := walk_bound bs hp qn qn hq3 hqodd hEqN
  have hno : (1 : ℕ) ∉ bs := List.count_eq_zero.mp hcount
  have hB := B_no_one bs hno
  have hpow : ((5 : ℚ) / 6) ^ bs.length ≤ ((5 : ℚ) / 6) ^ 3 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hlen
  have hBlt : B bs < 1 := by
    rw [hB]
    have : (5 : ℚ) / 3 * ((5 : ℚ) / 6) ^ bs.length ≤ (5 : ℚ) / 3 * ((5 : ℚ) / 6) ^ 3 :=
      mul_le_mul_of_nonneg_left hpow (by norm_num)
    norm_num at this ⊢
    linarith
  have hqnpos : 0 < qn := by omega
  have hqposQ : (0 : ℚ) < (qn : ℚ) := by exact_mod_cast hqnpos
  have hlt : (qn : ℚ) * B bs < (qn : ℚ) := by
    simpa using mul_lt_mul_of_pos_left hBlt hqposQ
  linarith



def H1 : Prop :=
  ∀ bs : List ℕ,
    let D : ℤ := (2 : ℤ) ^ (bs.sum + 1) - (3 : ℤ) ^ (bs.length + 1)
    let C : ℤ := (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2
    3 ≤ bs.length → (∀ d ∈ bs, 1 ≤ d) → bs.count 1 = 1 → 0 < D → ¬ D ∣ C

def H2 : Prop :=
  ∀ bs : List ℕ,
    let D : ℤ := (2 : ℤ) ^ (bs.sum + 1) - (3 : ℤ) ^ (bs.length + 1)
    let C : ℤ := (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2
    3 ≤ bs.length → (∀ d ∈ bs, 1 ≤ d) → 2 ≤ bs.count 1 → 0 < D → ¬ D ∣ C

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 bs
  dsimp only
  intro hlen hp hD hdvd
  by_cases hc0 : bs.count 1 = 0
  · exact lone_one bs hlen hp hc0 hD hdvd
  · by_cases hc1 : bs.count 1 = 1
    · exact h1 bs hlen hp hc1 hD hdvd
    · exact h2 bs hlen hp (by omega) hD hdvd

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R1_H2_R2
