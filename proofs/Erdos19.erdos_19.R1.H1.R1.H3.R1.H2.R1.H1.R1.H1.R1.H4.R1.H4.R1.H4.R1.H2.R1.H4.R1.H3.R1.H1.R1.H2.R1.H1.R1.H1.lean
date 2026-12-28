import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1` (`n = 13`, `n_4 = 6`, `|W_0| = 0`, `χ(L_3) ≤ 7`)

Completes the `k = 7` greedy pre-cover induction over `P_act` using the sparse Farkas
certificates and global/Q6/summed bounds in `E19W01K7`, closing via `extremal_close_k7_ebad`.
-/

namespace E19W01K7

private abbrev Block13 := Finset (Fin 13)

section
open Finset
open scoped Classical

noncomputable def colorBc {S : Finset (Finset (Fin 13))}
    (c3 : ↑S → Fin 7) (c : Fin 7) : Finset ↑S :=
  S.attach.filter fun A => c3 A = c

noncomputable def colorU {S : Finset (Finset (Fin 13))}
    (c3 : ↑S → Fin 7) (c : Fin 7) : Finset (Fin 13) :=
  (colorBc c3 c).biUnion fun A => A.1

def ValidOn (L : Finset Block13)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (N_base : Fin 7 → Finset Block13)
    (Q : Finset (Fin 13))
    (N : Fin 7 → Finset Block13) : Prop :=
  (∀ c, N c ⊆ L.filter fun e => e.card = 2) ∧
  (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
  (∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N (c3 A), Disjoint A.1 e) ∧
  (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
  (∀ c, N_base c ⊆ N c) ∧
  (∀ x ∈ Q, ((L.filter fun e => e.card = 2 ∧ x ∈ e) \ Finset.univ.biUnion N).card ≤ 6)

def remN (L : Finset Block13) (N : Fin 7 → Finset Block13) (x : Fin 13) : ℕ :=
  ((L.filter fun e => e.card = 2 ∧ x ∈ e) \ Finset.univ.biUnion N).card

def scoreN (L : Finset Block13) (v_i : Fin 13) (N : Fin 7 → Finset Block13) : ℕ :=
  100 * remN L N v_i + (Finset.univ.biUnion N).card

end

section
def ch2 : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 6 | 5 => 10
  | 6 => 15 | 7 => 21 | 8 => 28 | 9 => 36 | 10 => 45 | 11 => 55 | 12 => 66
  | n => n.choose 2

lemma choose_two_eq_ch2 (n : ℕ) (hn : n ≤ 12) : n.choose 2 = ch2 n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
  | n + 13 => omega

/-- Per-color integer tightness for `(W0=1, ¬is_s1, d3v=0, debv=0, r0=1, r1=0, u0c=0, u0q=1, s=4)`. -/
lemma per_color_ge7_tight (c4 c3 k4 k3 pr : ℕ)
    (hno11 : 2 * c4 + c3 ≤ 4)
    (hk4 : k4 ≤ 4 * c4) (hk3 : k3 ≤ 3 * c3) (h7 : 7 ≤ k4 + k3)
    (h1 : k4 + k3 ≤ pr + c4 + c3)
    (h2 : 2 * k4 + k3 ≤ pr + 3 * c4 + c3)
    (h3 : 2 * k4 + 2 * k3 ≤ pr + 3 * c4 + 3 * c3)
    (h4 : 3 * k4 + 2 * k3 ≤ pr + 6 * c4 + 3 * c3)
    (h5 : k4 + 2 * k3 ≤ pr + c4 + 3 * c3)
    (h6 : 3 * k4 + k3 ≤ pr + 6 * c4 + c3) :
    17 ≤ pr + 4 * c4 + 4 * c3 := by
  have hc4 : c4 ≤ 2 := by omega
  have hc3 : c3 ≤ 4 := by omega
  match c4, c3 with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 => omega
  | _ + 3, _ => omega
  | _, _ + 5 => omega

/-
## Sparse Kernel-Verified Farkas Engine
-/

def dotS (cs : List (ℕ × ℤ)) (x : ℕ → ℕ) : ℤ :=
  cs.foldl (fun acc p => acc + p.2 * (x p.1 : ℤ)) 0

def addAt : List ℤ → ℕ → ℤ → List ℤ
  | [], 0, v => [v]
  | [], n + 1, v => 0 :: addAt [] n v
  | c :: cs, 0, v => (c + v) :: cs
  | c :: cs, n + 1, v => c :: addAt cs n v

def dotDense : List ℤ → ℕ → (ℕ → ℕ) → ℤ
  | [], _, _ => 0
  | c :: cs, i, x => c * (x i : ℤ) + dotDense cs (i + 1) x

private lemma dotDense_addAt (ds : List ℤ) (n : ℕ) (v : ℤ) (i : ℕ) (x : ℕ → ℕ) :
    dotDense (addAt ds n v) i x = dotDense ds i x + v * (x (i + n) : ℤ) := by
  induction ds generalizing n i with
  | nil =>
    induction n generalizing i with
    | zero => simp [addAt, dotDense]
    | succ n ih =>
      simp only [addAt, dotDense, Int.zero_mul, Int.zero_add]
      rw [ih (i + 1), show i + 1 + n = i + (n + 1) by omega]; simp [dotDense]
  | cons c cs ih =>
    cases n with
    | zero =>
      simp only [addAt, dotDense, Nat.add_zero]
      have : (c + v) * (x i : ℤ) = c * (x i : ℤ) + v * (x i : ℤ) := Int.add_mul c v _
      omega
    | succ n =>
      simp only [addAt, dotDense]
      rw [ih n (i + 1), show i + 1 + n = i + (n + 1) by omega]; omega

private lemma dotDense_nonneg (ds : List ℤ) (i : ℕ) (x : ℕ → ℕ)
    (h : ds.all (fun c => decide (0 ≤ c)) = true) : 0 ≤ dotDense ds i x := by
  induction ds generalizing i with
  | nil => simp [dotDense]
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [dotDense]
    have h1 : (0 : ℤ) ≤ c * (x i : ℤ) := Int.mul_nonneg h.1 (Int.natCast_nonneg _)
    have h2 := ih (i + 1) h.2
    omega

def accumS (ds : List ℤ) (cs : List (ℕ × ℤ)) (w : ℕ) : List ℤ :=
  cs.foldl (fun acc p => addAt acc p.1 ((w : ℤ) * p.2)) ds

private lemma dotDense_accumS (ds : List ℤ) (cs : List (ℕ × ℤ)) (w : ℕ) (x : ℕ → ℕ) :
    dotDense (accumS ds cs w) 0 x = dotDense ds 0 x + (w : ℤ) * dotS cs x := by
  unfold accumS dotS
  have hgen : ∀ (l : List (ℕ × ℤ)) (d : List ℤ) (a : ℤ),
      dotDense (l.foldl (fun acc p => addAt acc p.1 ((w : ℤ) * p.2)) d) 0 x =
      dotDense d 0 x + (w : ℤ) * (l.foldl (fun acc p => acc + p.2 * (x p.1 : ℤ)) a - a) := by
    intro l; induction l with
    | nil => intro d a; simp
    | cons p l ih =>
      intro d a; simp only [List.foldl_cons]
      rw [ih (addAt d p.1 ((w : ℤ) * p.2)) (a + p.2 * (x p.1 : ℤ)), dotDense_addAt]
      simp only [Nat.zero_add]
      have h1 : (w : ℤ) * p.2 * (x p.1 : ℤ) = (w : ℤ) * (p.2 * (x p.1 : ℤ)) := Int.mul_assoc _ _ _
      have h2 : (w : ℤ) * (l.foldl (fun acc p => acc + p.2 * (x p.1 : ℤ)) (a + p.2 * (x p.1 : ℤ)) - a) =
          (w : ℤ) * (p.2 * (x p.1 : ℤ)) +
          (w : ℤ) * (l.foldl (fun acc p => acc + p.2 * (x p.1 : ℤ)) (a + p.2 * (x p.1 : ℤ)) - (a + p.2 * (x p.1 : ℤ))) := by
        rw [← Int.mul_add]; congr 1; omega
      omega
  simpa using hgen cs ds 0

def foldSorted : ℕ → List (List (ℕ × ℤ) × ℤ) → List (ℕ × ℕ) → List ℤ × ℤ → List ℤ × ℤ
  | _, _, [], acc => acc
  | _, [], _, acc => acc
  | idx, r :: rs, (i, w) :: ws, acc =>
    if idx == i then foldSorted (idx + 1) rs ws (accumS acc.1 r.1 w, acc.2 + (w : ℤ) * r.2)
    else foldSorted (idx + 1) rs ((i, w) :: ws) acc

def checkCertSorted (rows : List (List (ℕ × ℤ) × ℤ)) (ws : List (ℕ × ℕ)) : Bool :=
  let acc := foldSorted 0 rows ws ([], 0)
  acc.1.all (fun c => decide (0 ≤ c)) && decide (acc.2 < 0)

private lemma foldSorted_le (x : ℕ → ℕ) :
    ∀ (idx : ℕ) (rows : List (List (ℕ × ℤ) × ℤ)) (ws : List (ℕ × ℕ)) (acc : List ℤ × ℤ),
      (∀ r ∈ rows, dotS r.1 x ≤ r.2) →
      dotDense acc.1 0 x ≤ acc.2 →
      let res := foldSorted idx rows ws acc
      dotDense res.1 0 x ≤ res.2
  | _, [], _, acc, _, hacc => by cases ‹List (ℕ × ℕ)› <;> exact hacc
  | _, _ :: _, [], acc, _, hacc => hacc
  | idx, r :: rs, (i, w) :: ws, acc, hrows, hacc => by
    unfold foldSorted
    split
    · apply foldSorted_le x (idx + 1) rs ws _ (fun r' hr' => hrows r' (List.mem_cons_of_mem r hr'))
      dsimp only
      rw [dotDense_accumS]
      have hr : dotS r.1 x ≤ r.2 := hrows r (List.mem_cons_self ..)
      have hmul : (w : ℤ) * dotS r.1 x ≤ (w : ℤ) * r.2 :=
        Int.mul_le_mul_of_nonneg_left hr (Int.natCast_nonneg w)
      omega
    · exact foldSorted_le x (idx + 1) rs ((i, w) :: ws) acc (fun r' hr' => hrows r' (List.mem_cons_of_mem r hr')) hacc

lemma farkas_refute_sorted (x : ℕ → ℕ) (rows : List (List (ℕ × ℤ) × ℤ))
    (hrows : ∀ r ∈ rows, dotS r.1 x ≤ r.2)
    (ws : List (ℕ × ℕ)) (hcert : checkCertSorted rows ws = true) : False := by
  unfold checkCertSorted at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  have hle := foldSorted_le x 0 rows ws ([], 0) hrows (by simp [dotDense])
  have hnn := dotDense_nonneg (foldSorted 0 rows ws ([], 0)).1 0 x hcert.1
  omega

/-- Unified LP row table for all 4 `(W0, is_s1)` groups (100 rows, 31 nonnegative variables `0..30`). -/
def rowsOf (W0 : ℕ) (is_s1 : Bool) (W1 d3v debv r0 r1 u0c u0q s modeA modeB : ℕ) :
    List (List (ℕ × ℤ) × ℤ) :=
  let p : ℕ := W0 + W1
  let r_len : ℕ := if W0 == 1 then W1 else W1 - 1
  let dp_budget : ℕ := 6 - 3 * W0 - W1
  let m_sh : ℕ := if dp_budget == 0 || r_len ≤ 1 then 0 else if r_len ≤ 3 then 1 else 2
  let d4v : ℕ := if W0 == 1 && is_s1 then 0 else 1
  let d2v : ℕ := (if d4v == 0 then 12 else 9) - 2 * d3v
  let d2v_rem : ℕ := d2v - debv
  let av : ℕ := 7 - d4v - d3v - debv
  let q : ℕ := av - s
  let r2 : ℕ := r_len - r0 - r1
  let sh_w1 : ℕ := if dp_budget == 0 then 0 else if dp_budget ≤ 2 then 1 else 3
  let d3_u0_is0 : Bool := W0 == 1 && ((is_s1 && d3v == 0) || (!is_s1 && u0c == 0))
  let w1_d3_0_lb : ℕ := r0 + (if W0 == 0 && is_s1 && d3v == 0 then 1 else 0)
  let cnt_out_r2 : ℕ := (if d3_u0_is0 then 1 else 0) + (w1_d3_0_lb - sh_w1)
  let max_d3_r2 : ℕ := (9 - cnt_out_r2) / 2
  let max_eb_per_col : ℕ := if is_s1 then r_len / 2 else (r_len - 1) / 2
  let r_unadj : ℕ := if is_s1 then r_len else r_len - 1 - debv
  let has_lemA : Bool := d4v == 0 && d3v == 1
  let has_lemB : Bool := W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1
  let extra_blk_c0 : ℕ := if (has_lemA && modeA == 0) || (has_lemB && modeB == 3) then 1 else 0
  let drop_u0 : Bool := W0 == 1 && !is_s1 && d3v == 0
  let d2v_eff : ℕ := d2v_rem - (if drop_u0 then 1 else 0)
  let max_eb : ℕ := ch2 r0 + r0 * r1
  let rhs_S : ℤ := (12 * (13 - p) : ℤ) - (3 * (24 - W1) : ℤ) - (if d3_u0_is0 then (13 - p : ℤ) else 0)
  let r0_rem : ℕ := r0 - (if !is_s1 && d3v == 0 then 1 else 0)
  let r1_rem : ℕ := r1 - (if !is_s1 && d3v == 1 then 1 else 0)
  let q_r1_extra : ℕ := if !is_s1 && d3v == 1 then 1 else 0
  let debv_in_r0 : ℕ := if !is_s1 && d3v == 0 then debv else 0
  let ndv : ℕ := d2v_rem - 6
  let u0q_eff : ℕ := if W0 == 1 && !is_s1 && u0c ≤ 2 then u0q else 0
  let r_8_13 : List (List (ℕ × ℤ) × ℤ) :=
    if W0 == 1 && !is_s1 then
      let p_pos := (if 1 ≤ u0c then 1 else 0) + r1 + r2
      [ ([(6, 1)], if u0c ≤ 2 then (u0c : ℤ) else 6),
        ([(6, -1)], -(if u0c ≤ 2 then (u0c : ℤ) else 3)),
        ([(5, -1), (6, 1)], -((r1 + 2 * r2 : ℕ) : ℤ)),
        ([(5, 1), (6, -1)], ((r1 + max_d3_r2 * r2 : ℕ) : ℤ)),
        ([(0, -1), (1, 1), (6, 1)], 0),
        ([(3, 1), (4, 3)], (ch2 p_pos : ℤ)) ]
    else if is_s1 then
      let p_pos := (if 1 ≤ d3v then 1 else 0) + r1 + r2
      [ ([(6, 1)], 0), ([(6, -1)], 0),
        ([(5, -1)], -((d3v + r1 + 2 * r2 : ℕ) : ℤ)),
        ([(5, 1)], ((d3v + r1 + max_d3_r2 * r2 : ℕ) : ℤ)),
        ([(0, -1), (1, 1)], -(d3v : ℤ)),
        ([(3, 1), (4, 3)], (ch2 p_pos : ℤ)) ]
    else
      let s1_d3_max := if 1 ≤ r0 then 0 else min d3v (if 1 ≤ r1 then 1 else 4)
      let p_pos := (if 1 ≤ s1_d3_max then 1 else 0) + r1 + r2
      [ ([(6, 1)], 0), ([(6, -1)], 0),
        ([(5, -1)], -((r1 + 2 * r2 : ℕ) : ℤ)),
        ([(5, 1)], ((s1_d3_max + r1 + max_d3_r2 * r2 : ℕ) : ℤ)),
        ([(0, -1), (1, 1)], 0),
        ([(3, 1), (4, 3)], (ch2 p_pos : ℤ)) ]
  let r_22_24 : List (List (ℕ × ℤ) × ℤ) :=
    if is_s1 || 1 ≤ d3v then
      [([(9, 1)], 0), ([(9, 1)], 0), ([(9, -1)], 0)]
    else
      [([(9, 1)], (debv : ℤ)), ([(9, 1)], (r1 : ℤ)), ([(9, -1)], -((debv : ℤ) - ((r0 : ℤ) - 1)))]
  let r_30_42 : List (List (ℕ × ℤ) × ℤ) :=
    if W0 == 1 && is_s1 then
      [([(11, 1)], 0), ([(14, 1)], 0), ([(15, 1)], 0), ([(27, 1)], 0), ([(28, 1)], 0), ([(29, 1)], 0),
       ([], 0), ([], 0), ([], 0), ([], 0), ([], 0), ([], 0), ([], 0)]
    else
      let u0_in_Q6_lb : ℕ := if W0 == 1 && !is_s1 && u0c ≤ 1 then 1 else u0q_eff
      let u0_in_Q6_ub : ℕ := if W0 == 1 && !is_s1 && u0c ≤ 2 then 1 else 0
      let base30_37 : List (List (ℕ × ℤ) × ℤ) :=
        [ ([(12, -1)], -(u0q_eff : ℤ)),
          ([(12, 1)], ((r_unadj + u0q_eff : ℕ) : ℤ)),
          ([(13, -1)], -((u0_in_Q6_lb - u0q_eff : ℕ) : ℤ)),
          ([(14, 1), (12, -1)], -(u0q_eff : ℤ)),
          ([(15, 1), (13, -1)], -((u0_in_Q6_lb - u0q_eff : ℕ) : ℤ)),
          ([(14, 1), (15, 1)], (r1_rem : ℤ)),
          ([(11, 1), (14, -1), (15, -1)], ((u0_in_Q6_ub + r0_rem : ℕ) : ℤ)),
          ([(7, 1), (14, (r0 : ℤ)), (15, (r0 : ℤ))], ((ch2 r0 + r0 * (r1 - q_r1_extra) : ℕ) : ℤ)) ]
      if is_s1 then
        base30_37 ++
        [ ([(27, 1), (12, -2), (14, 2)], 0),
          ([(29, 1), (13, -3), (15, 2)], 0),
          if r0 + r1 ≤ 4 then ([(27, 1), (29, 1), (12, 1), (8, 1), (14, -1), (15, -1)], ((3 * r0 : ℕ) : ℤ))
          else if 1 ≤ r0 then ([(11, 1)], 0) else ([], 0),
          ([(28, -1), (12, ((s - 1 : ℕ) : ℤ)), (14, -(((s - 1 : ℕ) : ℤ) - ((s - 2 : ℕ) : ℤ)))], 0),
          if 3 < s then ([(12, 1)], 0) else if 2 < s then ([(14, 1)], 0) else ([], 0) ]
      else
        let u0_nd_eff : ℕ := if u0_in_Q6_ub == 1 then (6 - 2 * u0c) - (if has_lemB && modeB == 0 then 1 else 0) else 0
        let u0_deg_eff : ℕ := if u0_in_Q6_ub == 1 then u0c - (if has_lemB && modeB == 1 then 1 else 0) else 0
        let u0_cc : ℕ := if u0q_eff == 1 then min s (u0_nd_eff - 1) else 0
        let u0_co : ℕ := if u0_in_Q6_ub == 1 && u0q_eff == 0 then min s u0_nd_eff else 0
        let u0_mc : ℕ := if u0q_eff == 1 then s - u0_deg_eff else 0
        let c_r0_cov : ℕ := min 2 (ndv - 1)
        let c_r0_oth : ℕ := min 3 ndv
        base30_37 ++
        [ ([(27, 1), (12, -(c_r0_cov : ℤ)), (14, (c_r0_cov : ℤ))], (u0_cc : ℤ) - (u0q_eff * c_r0_cov : ℤ)),
          if W0 == 1 && u0c ≤ 1 then
            ([(29, 1), (13, -(c_r0_oth : ℤ)), (15, ((c_r0_oth - 1 : ℕ) : ℤ))], (u0_co : ℤ) - (((1 - u0q_eff) * c_r0_oth : ℕ) : ℤ))
          else
            ([(29, 1), (13, -(c_r0_oth : ℤ)), (15, ((c_r0_oth - 1 : ℕ) : ℤ))], ((u0_co - c_r0_oth : ℕ) : ℤ)),
          if r0 + r1 ≤ 4 then
            ([(27, 1), (29, 1), (12, 1), (8, 1), (14, -1), (15, -1)], ((u0_cc + u0_co + u0q_eff + 3 * r0_rem + debv_in_r0 : ℕ) : ℤ))
          else if 1 ≤ r0 then ([(11, 1)], 0) else ([], 0),
          ([(28, -1), (12, ((s - 1 : ℕ) : ℤ)), (14, -(((s - 1 : ℕ) : ℤ) - ((s - 2 : ℕ) : ℤ)))],
           -((u0_mc : ℤ) - ((u0q_eff * (s - 1) : ℕ) : ℤ))),
          if 3 < s then ([(12, 1)], (u0q_eff : ℤ)) else if 2 < s then ([(14, 1)], 0) else ([], 0) ]
  let r_44_46 : List (List (ℕ × ℤ) × ℤ) :=
    if has_lemB && modeB == 4 then
      [([(11, -1), (7, -1)], -((3 + debv : ℕ) : ℤ)),
       ([(11, -1)], -((3 : ℤ) - (max_eb_per_col : ℤ))),
       ([(7, -1)], -2)]
    else [([], 0), ([], 0), ([], 0)]
  let r_65_69 : List (List (ℕ × ℤ) × ℤ) :=
    if drop_u0 then
      [([(26, 1)], (s : ℤ)),
       ([(26, 1), (6, -1)], -(if has_lemB && modeB == 1 then 1 else 0)),
       ([(26, 1), (17, -1)], 0),
       ([(17, 1), (26, -1), (0, -1), (6, 1)], 0),
       if has_lemB && u0q == 1 then ([(23, -1), (26, -1)], -(s : ℤ)) else ([], 0)]
    else [([(26, 1)], 0), ([], 0), ([], 0), ([], 0), ([], 0)]
  let r_70_73 : List (List (ℕ × ℤ) × ℤ) :=
    (if has_lemB && modeB == 2 && u0q == 1 then
      [([(18, -1), (19, -1), (23, -1), (26, -1), (24, -1), (25, -2), (10, (s : ℤ))], -(s : ℤ)),
       if q == 1 then ([(18, -1), (19, -1), (26, -1), (23, -1), (24, -1), (25, -2), (10, (s : ℤ))], -(s : ℤ))
       else ([(18, -1), (19, -1), (26, -1), (23, -2), (24, -1), (25, -2), (10, (s : ℤ))], -((s * q : ℕ) : ℤ))]
    else
      [([(18, -1), (19, -1), (26, -1), (23, -1), (24, -1), (25, -2), (10, (s : ℤ))], 0),
       ([(18, -1), (19, -1), (26, -1), (23, -2), (24, -1), (25, -2), (10, (s : ℤ))], -((s * q : ℕ) : ℤ))]) ++
    [([(18, -1), (19, -1), (26, -1), (23, -1), (24, -1), (10, (s : ℤ))], ((s * r_unadj : ℕ) : ℤ)),
     ([(18, -1), (19, -1), (26, -1), (23, -2), (24, -1), (10, (s : ℤ))], (s : ℤ) * ((r_unadj : ℤ) - (q : ℤ)))]
  let r_80_83 : List (List (ℕ × ℤ) × ℤ) :=
    if d4v == 1 then
      [([(18, 1), (16, -4), (21, 1)], 0),
       ([(18, 1), (16, -3), (22, -1)], 0),
       ([(18, 1), (21, 1)], ((15 + dp_budget : ℕ) : ℤ) - (debv : ℤ)),
       ([(18, 1), (16, -((3 - d3v : ℕ) : ℤ)), (21, 1)], ((15 + dp_budget : ℕ) : ℤ) - (((3 - d3v) * 5 : ℕ) : ℤ))]
    else [([], 0), ([], 0), ([], 0), ([], 0)]
  let r_84_85 : List (List (ℕ × ℤ) × ℤ) :=
    if has_lemA && modeA == 1 then
      [([(18, 1), (19, 1), (16, -2), (17, -2)], ((3 * s : ℕ) : ℤ)),
       ([(18, 1), (19, 1), (16, -3), (17, -2)], ((2 * s : ℕ) : ℤ))]
    else [([], 0), ([], 0)]
  let r4p : ℕ := ch2 (4 - d4v - d3v)
  let r3p : ℕ := ch2 (3 - d4v - d3v)
  let l4 : ℕ := 3 - d4v - d3v
  let l3 : ℕ := 2 - d4v - d3v
  let mp : ℕ := ch2 d2v_eff
  let r_98_99 : List (List (ℕ × ℤ) × ℤ) :=
    if drop_u0 then
      [([(20, 1), (17, -(r3p : ℤ)), (0, (r3p : ℤ)), (9, -(l3 : ℤ)), (26, (l3 : ℤ)), (6, -(l3 : ℤ))], ((mp + d3v * r3p : ℕ) : ℤ)),
       ([(20, 1), (16, -(r4p : ℤ)), (17, -(r3p : ℤ)), (0, (r3p : ℤ)), (9, -(l3 : ℤ)), (26, (l3 : ℤ)), (6, -(l3 : ℤ))],
        (mp : ℤ) - (((6 - d4v) * r4p : ℕ) : ℤ) + ((d3v * r3p + l4 * debv : ℕ) : ℤ))]
    else
      [([(20, 1), (17, -(r3p : ℤ)), (0, (r3p : ℤ)), (9, -(l3 : ℤ))], ((mp + d3v * r3p : ℕ) : ℤ)),
       ([(20, 1), (16, -(r4p : ℤ)), (17, -(r3p : ℤ)), (0, (r3p : ℤ)), (9, -(l3 : ℤ))],
        (mp : ℤ) - (((6 - d4v) * r4p : ℕ) : ℤ) + ((d3v * r3p + l4 * debv : ℕ) : ℤ))]
  [ ([(0, -1)], -2),
    ([(0, 1)], 7),
    ([(1, 1), (2, 1), (3, 1), (4, 1), (0, -1)], 0),
    ([(1, -1), (2, -1), (3, -1), (4, -1), (0, 1)], 0),
    ([(2, 1), (3, 2), (4, 3), (5, -1)], 0),
    ([(2, -1), (3, -2), (4, -3), (5, 1)], 0),
    ([(1, 3), (2, 1)], (ch2 (13 - p) : ℤ) - 36 + ((3 * W1 : ℕ) : ℤ)),
    ([(0, 6), (5, -2)], rhs_S) ] ++
  r_8_13 ++
  [ ([(7, -1)], -((max_eb : ℤ) - (m_sh : ℤ))),
    ([(7, -1)], -(debv : ℤ)),
    ([(7, 1)], (max_eb : ℤ)),
    ([(8, -1)], -(((2 * ch2 r0 + r0 * r1 : ℕ) : ℤ) - ((2 * m_sh : ℕ) : ℤ))),
    ([(8, -1), (7, 2)], ((r0 * r1 : ℕ) : ℤ)),
    ([(8, -1), (7, 1)], -((ch2 r0 : ℤ) - (m_sh : ℤ))),
    ([(8, -1), (7, 1)], 0),
    ([(8, 1), (7, -2)], 0) ] ++
  r_22_24 ++
  [ ([(10, -1)], -7),
    ([(10, 1)], (d2v_rem : ℤ) - (q : ℤ)),
    ([(11, 1), (12, -1), (13, -1)], 0),
    ([(11, -1), (12, 1), (13, 1)], 0),
    ([(12, 1)], (q : ℤ)) ] ++
  r_30_42 ++
  [ if 2 < s then ([(14, 1)], 0) else ([], 0) ] ++
  r_44_46 ++
  [ ([(16, 1)], ((6 - d4v : ℕ) : ℤ)),
    ([(17, 1), (0, -1)], -(d3v : ℤ)),
    ([(16, -1), (17, -1)], -(s : ℤ)),
    ([(16, 1), (17, 1), (0, -1)], (6 : ℤ) - (d4v : ℤ) - (d3v : ℤ) - (q : ℤ) - (debv : ℤ) - (extra_blk_c0 : ℤ)),
    ([(21, 1), (22, 1)], (dp_budget : ℤ)),
    ([(16, 1), (21, -1)], (s : ℤ)),
    ([(23, -1), (30, -1), (28, 1)], 0),
    ([(30, 1), (25, -2)], 0),
    ([(30, 1), (8, -1)], -(debv_in_r0 : ℤ)),
    ([(30, 1), (12, -(s : ℤ)), (14, (s : ℤ))], -((s * u0q_eff : ℕ) : ℤ)),
    ([(23, 1), (27, -1)], 0),
    ([(23, 1), (12, -(s : ℤ))], 0),
    ([(24, 1), (29, -1)], 0),
    ([(24, 1), (13, -(s : ℤ))], 0),
    ([(25, 1), (7, -1)], -(debv : ℤ)),
    ([(25, 1)], ((s * max_eb_per_col : ℕ) : ℤ)),
    ([(16, 4), (17, 3), (25, 2), (23, 1), (24, 1)], ((12 * s : ℕ) : ℤ)),
    if W0 == 1 && (is_s1 || u0c == 0) then ([(16, 2), (17, 1)], ((4 * s : ℕ) : ℤ)) else ([], 0) ] ++
  r_65_69 ++
  r_70_73 ++
  [ ([(18, 1), (16, -4)], 0),
    ([(19, 1), (17, -3), (26, 1)], 0),
    ([(18, 1), (19, 1)], ((s * d2v_eff : ℕ) : ℤ)),
    ([(18, -1), (16, ((4 - d4v - d3v : ℕ) : ℤ))], (debv : ℤ)),
    ([(19, -1), (26, -1), (17, ((3 - d4v - d3v : ℕ) : ℤ)), (9, -1)], 0),
    ([(18, -1), (19, -1), (26, -1), (16, 4), (17, 3)], ((s * (12 - d2v_rem) : ℕ) : ℤ)) ] ++
  r_80_83 ++
  r_84_85 ++
  [ ([(20, -1), (18, 1), (16, -1), (19, 1), (17, -1)], 0),
    ([(20, -1), (18, 2), (16, -3), (19, 1), (17, -1)], 0),
    ([(20, -1), (18, 2), (16, -3), (19, 2), (17, -3)], 0),
    ([(20, -1), (18, 3), (16, -6), (19, 2), (17, -3)], 0),
    ([(20, -1), (18, 1), (16, -1)], 0),
    ([(20, -1), (18, 2), (16, -3)], 0),
    ([(20, -1), (18, 3), (16, -6)], 0),
    ([(20, -1), (19, 1), (17, -1)], 0),
    ([(20, -1), (19, 2), (17, -3)], 0),
    if W0 == 1 && !is_s1 && d3v == 0 && debv == 0 && r0 == 1 && r1 == 0 && u0c == 0 && u0q == 1 && s == 4
    then ([(20, -1), (16, -4), (17, -4)], -((17 * s : ℕ) : ℤ)) else ([], 0),
    ([(20, 1)], (mp : ℤ)),
    ([(20, 1), (16, -(r4p : ℤ))], (mp : ℤ) - (((6 - d4v) * r4p : ℕ) : ℤ) + ((l4 * debv : ℕ) : ℤ)) ] ++
  r_98_99

/-- Exact pruned generator of all valid parameter tuples for `(W0, is_s1)`. -/
def validKey (W0 : ℕ) (is_s1 : Bool) (W1 d3v debv r0 r1 u0c u0q s modeA modeB : ℕ) : Bool :=
  let w1_lo := if W0 == 0 then (if is_s1 then 1 else 2) else (if is_s1 then 0 else 1)
  let w1_hi := if W0 == 0 then 6 else 3
  let r_len := if W0 == 1 then W1 else W1 - 1
  let dp_budget := 6 - 3 * W0 - W1
  let sh_v := if dp_budget == 0 || r_len ≤ 1 then 0 else 1
  let d4v := if W0 == 1 && is_s1 then 0 else 1
  let d3_hi := if d4v == 0 then 2 else 1
  let d2v := (if d4v == 0 then 12 else 9) - 2 * d3v
  let deb_hi := if is_s1 || 1 ≤ d3v then 0 else min (d2v - 7) (r_len - 1)
  let av := 7 - d4v - d3v - debv
  let d2v_rem := d2v - debv
  let s_lo := max 1 (av - (d2v_rem - 7))
  let r2 := r_len - r0 - r1
  let sh_w1 := if dp_budget == 0 then 0 else if dp_budget ≤ 2 then 1 else 3
  let d3_u0_is0 := W0 == 1 && ((is_s1 && d3v == 0) || (!is_s1 && u0c == 0))
  let w1_d3_0_lb := r0 + (if W0 == 0 && is_s1 && d3v == 0 then 1 else 0)
  let cnt_out_r2 := (if d3_u0_is0 then 1 else 0) + (w1_d3_0_lb - sh_w1)
  let has_lemA := d4v == 0 && d3v == 1
  let has_lemB := W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1
  let u0c_hi := if W0 == 0 || is_s1 then 0 else 3
  let u0q_hi := if W0 == 1 && !is_s1 && u0c ≤ 2 then 1 else 0
  let mA_hi := if has_lemA then 1 else 0
  let mB_hi := if has_lemB then 4 else 0
  let max_eb_per_col := if is_s1 then r_len / 2 else (r_len - 1) / 2
  (w1_lo ≤ W1 && W1 ≤ w1_hi) &&
  (d3v ≤ d3_hi) &&
  (debv ≤ deb_hi) &&
  (7 ≤ d2v_rem) &&
  (r0 ≤ r_len) && (r1 ≤ r_len - r0) &&
  (if !is_s1 then
    if d3v == 0 then 1 ≤ r0 && debv + 1 ≤ r0 + r1 && r0 + r1 ≤ debv + 1 + sh_v
    else 1 ≤ r1 && r0 ≤ sh_v
   else if W0 == 0 && d3v == 1 then r0 == 0 else true) &&
  (u0c ≤ u0c_hi) &&
  (r2 == 0 || cnt_out_r2 ≤ 5) &&
  (s_lo ≤ s && s ≤ av) &&
  (u0q ≤ u0q_hi) &&
  (u0q == 0 || 1 ≤ av - s) &&
  (modeA ≤ mA_hi) &&
  (modeB ≤ mB_hi) &&
  (!has_lemB || u0c != 0 || modeB != 1) &&
  (!has_lemB || modeB != 4 || 2 ≤ debv + max_eb_per_col) &&
  (if W0 == 1 && !is_s1 && u0c ≤ 2 && u0q == 1 then
    let u0_nd := (6 - 2 * u0c) - (if has_lemB && modeB == 0 then 1 else 0)
    let u0_dg := u0c - (if has_lemB && modeB == 1 then 1 else 0)
    s ≤ u0_dg + (u0_nd - 1)
   else true)

private def rng (lo hi : ℕ) : List ℕ :=
  (List.range (hi + 1 - lo)).map (· + lo)

private lemma mem_rng {lo hi k : ℕ} (hlo : lo ≤ k) (hhi : k ≤ hi) : k ∈ rng lo hi := by
  unfold rng
  rw [List.mem_map]
  exact ⟨k - lo, List.mem_range.mpr (by omega), by omega⟩

private def validList (W0 : ℕ) (is_s1 : Bool) :
    List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  let w1_lo := if W0 == 0 then (if is_s1 then 1 else 2) else (if is_s1 then 0 else 1)
  let w1_hi := if W0 == 0 then 6 else 3
  (rng w1_lo w1_hi).flatMap fun W1 =>
    let r_len := if W0 == 1 then W1 else W1 - 1
    let dp_budget := 6 - 3 * W0 - W1
    let sh_v := if dp_budget == 0 || r_len ≤ 1 then 0 else 1
    let d4v := if W0 == 1 && is_s1 then 0 else 1
    let d3_hi := if d4v == 0 then 2 else 1
    (rng 0 d3_hi).flatMap fun d3v =>
      let d2v := (if d4v == 0 then 12 else 9) - 2 * d3v
      let deb_hi := if is_s1 || 1 ≤ d3v then 0 else min (d2v - 7) (r_len - 1)
      (rng 0 deb_hi).flatMap fun debv =>
        let av := 7 - d4v - d3v - debv
        let d2v_rem := d2v - debv
        if 7 ≤ d2v_rem then
          let s_lo := max 1 (av - (d2v_rem - 7))
          (rng 0 r_len).flatMap fun r0 =>
            (rng 0 (r_len - r0)).flatMap fun r1 =>
              let r_ok := if !is_s1 then
                  if d3v == 0 then 1 ≤ r0 && debv + 1 ≤ r0 + r1 && r0 + r1 ≤ debv + 1 + sh_v
                  else 1 ≤ r1 && r0 ≤ sh_v
                else if W0 == 0 && d3v == 1 then r0 == 0 else true
              if r_ok then
                let r2 := r_len - r0 - r1
                let sh_w1 := if dp_budget == 0 then 0 else if dp_budget ≤ 2 then 1 else 3
                let u0c_hi := if W0 == 0 || is_s1 then 0 else 3
                (rng 0 u0c_hi).flatMap fun u0c =>
                  let d3_u0_is0 := W0 == 1 && ((is_s1 && d3v == 0) || (!is_s1 && u0c == 0))
                  let w1_d3_0_lb := r0 + (if W0 == 0 && is_s1 && d3v == 0 then 1 else 0)
                  let cnt_out_r2 := (if d3_u0_is0 then 1 else 0) + (w1_d3_0_lb - sh_w1)
                  if r2 == 0 || cnt_out_r2 ≤ 5 then
                    let has_lemA := d4v == 0 && d3v == 1
                    let has_lemB := W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1
                    let u0q_hi := if W0 == 1 && !is_s1 && u0c ≤ 2 then 1 else 0
                    let mA_hi := if has_lemA then 1 else 0
                    let mB_hi := if has_lemB then 4 else 0
                    let max_eb_per_col := if is_s1 then r_len / 2 else (r_len - 1) / 2
                    (rng s_lo av).flatMap fun s =>
                      (rng 0 u0q_hi).flatMap fun u0q =>
                        if u0q == 0 || 1 ≤ av - s then
                          (rng 0 mA_hi).flatMap fun modeA =>
                            (rng 0 mB_hi).flatMap fun modeB =>
                              if (!has_lemB || u0c != 0 || modeB != 1) &&
                                 (!has_lemB || modeB != 4 || 2 ≤ debv + max_eb_per_col) &&
                                 (if W0 == 1 && !is_s1 && u0c ≤ 2 && u0q == 1 then
                                    let u0_nd := (6 - 2 * u0c) - (if has_lemB && modeB == 0 then 1 else 0)
                                    let u0_dg := u0c - (if has_lemB && modeB == 1 then 1 else 0)
                                    s ≤ u0_dg + (u0_nd - 1)
                                  else true)
                              then [(W1, d3v, debv, r0, r1, u0c, u0q, s, modeA, modeB)]
                              else []
                        else []
                  else []
              else []
        else []

private lemma mem_validList (W0 : ℕ) (is_s1 : Bool) (W1 d3v debv r0 r1 u0c u0q s modeA modeB : ℕ)
    (hv : validKey W0 is_s1 W1 d3v debv r0 r1 u0c u0q s modeA modeB = true) :
    (W1, d3v, debv, r0, r1, u0c, u0q, s, modeA, modeB) ∈ validList W0 is_s1 := by
  unfold validKey at hv
  dsimp only at hv
  obtain ⟨hv, h17⟩ := Bool.and_eq_true _ _ |>.mp hv
  obtain ⟨hv, h16⟩ := Bool.and_eq_true _ _ |>.mp hv
  obtain ⟨hv, h15⟩ := Bool.and_eq_true _ _ |>.mp hv
  obtain ⟨hv, h14⟩ := Bool.and_eq_true _ _ |>.mp hv
  obtain ⟨hv, h13⟩ := Bool.and_eq_true _ _ |>.mp hv
  obtain ⟨hv, h12⟩ := Bool.and_eq_true _ _ |>.mp hv
  obtain ⟨hv, h11⟩ := Bool.and_eq_true _ _ |>.mp hv
  obtain ⟨hv, h10⟩ := Bool.and_eq_true _ _ |>.mp hv
  obtain ⟨hv, h9⟩ := Bool.and_eq_true _ _ |>.mp hv
  obtain ⟨hv, h8⟩ := Bool.and_eq_true _ _ |>.mp hv
  obtain ⟨hv, h7⟩ := Bool.and_eq_true _ _ |>.mp hv
  obtain ⟨hv, h6⟩ := Bool.and_eq_true _ _ |>.mp hv
  obtain ⟨hv, h5⟩ := Bool.and_eq_true _ _ |>.mp hv
  obtain ⟨hv, h4⟩ := Bool.and_eq_true _ _ |>.mp hv
  obtain ⟨hv, h3⟩ := Bool.and_eq_true _ _ |>.mp hv
  obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hv
  obtain ⟨h1a, h1b⟩ := Bool.and_eq_true _ _ |>.mp h1
  obtain ⟨h10a, h10b⟩ := Bool.and_eq_true _ _ |>.mp h10
  unfold validList
  dsimp only
  rw [List.mem_flatMap]; refine ⟨W1, mem_rng (of_decide_eq_true h1a) (of_decide_eq_true h1b), ?_⟩
  rw [List.mem_flatMap]; refine ⟨d3v, mem_rng (Nat.zero_le _) (of_decide_eq_true h2), ?_⟩
  rw [List.mem_flatMap]; refine ⟨debv, mem_rng (Nat.zero_le _) (of_decide_eq_true h3), ?_⟩
  rw [if_pos (of_decide_eq_true h4)]
  rw [List.mem_flatMap]; refine ⟨r0, mem_rng (Nat.zero_le _) (of_decide_eq_true h5), ?_⟩
  rw [List.mem_flatMap]; refine ⟨r1, mem_rng (Nat.zero_le _) (of_decide_eq_true h6), ?_⟩
  rw [if_pos h7]
  rw [List.mem_flatMap]; refine ⟨u0c, mem_rng (Nat.zero_le _) (of_decide_eq_true h8), ?_⟩
  rw [if_pos h9]
  rw [List.mem_flatMap]; refine ⟨s, mem_rng (of_decide_eq_true h10a) (of_decide_eq_true h10b), ?_⟩
  rw [List.mem_flatMap]; refine ⟨u0q, mem_rng (Nat.zero_le _) (of_decide_eq_true h11), ?_⟩
  rw [if_pos h12]
  rw [List.mem_flatMap]; refine ⟨modeA, mem_rng (Nat.zero_le _) (of_decide_eq_true h13), ?_⟩
  rw [List.mem_flatMap]; refine ⟨modeB, mem_rng (Nat.zero_le _) (of_decide_eq_true h14), ?_⟩
  rw [if_pos (by rw [h15, h16, h17]; rfl)]
  exact List.mem_singleton_self _

private def checkZipped (W0 : ℕ) (is_s1 : Bool) (rays : Array (List (ℕ × ℕ))) :
    List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool
  | [], [] => true
  | (W1, d3v, debv, r0, r1, u0c, u0q, s, modeA, modeB) :: ks, rid :: rids =>
    checkCertSorted (rowsOf W0 is_s1 W1 d3v debv r0 r1 u0c u0q s modeA modeB) (rays.getD rid []) &&
    checkZipped W0 is_s1 rays ks rids
  | _, _ => false

private lemma checkZipped_sound (W0 : ℕ) (is_s1 : Bool) (rays : Array (List (ℕ × ℕ))) :
    ∀ ks rids, checkZipped W0 is_s1 rays ks rids = true →
      ∀ k ∈ ks, ∃ ws, checkCertSorted (rowsOf W0 is_s1 k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2.1
        k.2.2.2.2.2.1 k.2.2.2.2.2.2.1 k.2.2.2.2.2.2.2.1 k.2.2.2.2.2.2.2.2.1 k.2.2.2.2.2.2.2.2.2) ws = true
  | [], [], _, _, hk => absurd hk (List.not_mem_nil)
  | [], _ :: _, h, _, _ => by simp [checkZipped] at h
  | _ :: _, [], h, _, _ => by simp [checkZipped] at h
  | (W1, d3v, debv, r0, r1, u0c, u0q, s, modeA, modeB) :: ks, rid :: rids, h, k, hk => by
    simp only [checkZipped, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact ⟨rays.getD rid [], h.1⟩
    · exact checkZipped_sound W0 is_s1 rays ks rids h.2 k hk'

private def rays_0T : Array (List (ℕ × ℕ)) := #[
  [(1,90),(22,15),(25,180),(35,72),(40,72),(50,105),(57,72),(58,18),(59,45),(65,30),(73,45),(75,15),(89,15),(98,10),(99,5)],
  [(1,18),(22,3),(25,45),(35,15),(40,15),(50,21),(57,15),(58,3),(59,9),(65,6),(73,9),(75,3),(89,3),(98,2),(99,1)],
  [(1,3),(25,12),(35,2),(40,2),(50,3),(57,2),(59,2),(65,2),(72,2),(88,1),(96,1)],
  [(1,3),(25,10),(35,2),(40,2),(50,3),(57,2),(59,2),(65,2),(72,2),(88,1),(96,1)],
  [(1,3),(25,12),(35,2),(40,2),(50,3),(57,2),(59,2),(62,4),(65,2),(70,2),(88,1),(96,1)],
  [(1,18),(22,3),(25,36),(35,9),(38,9),(40,9),(42,9),(50,21),(57,18),(59,9),(62,18),(65,6),(71,9),(75,3),(89,3),(98,2),(99,1)],
  [(1,18),(22,3),(25,45),(35,9),(38,9),(40,9),(42,9),(50,21),(57,18),(59,9),(62,18),(65,6),(71,9),(75,3),(89,3),(98,2),(99,1)],
  [(1,90),(18,45),(22,15),(25,180),(35,72),(40,72),(50,105),(57,72),(58,18),(59,45),(61,90),(65,30),(71,45),(75,15),(89,15),(98,10),(99,5)],
  [(1,18),(18,9),(22,3),(25,45),(35,15),(40,15),(50,21),(57,15),(58,3),(59,9),(61,18),(65,6),(71,9),(75,3),(89,3),(98,2),(99,1)],
  [(1,9),(18,6),(25,36),(35,6),(40,6),(50,9),(57,5),(58,1),(59,6),(61,12),(65,6),(70,6),(88,3),(96,3)],
  [(1,36),(18,9),(22,6),(25,72),(37,18),(38,18),(40,18),(42,18),(50,42),(57,36),(59,18),(61,36),(65,12),(71,18),(75,6),(89,6),(98,4),(99,2)],
  [(3,18),(4,12),(6,6),(11,12),(20,9),(22,3),(25,45),(37,9),(38,9),(40,9),(42,9),(50,21),(57,18),(59,9),(61,18),(65,6),(71,9),(75,3),(89,3),(98,2),(99,1)],
  [(3,12),(4,8),(6,4),(11,8),(18,5),(22,1),(25,20),(35,5),(38,5),(40,5),(42,5),(50,13),(52,2),(57,10),(59,5),(61,10),(65,2),(71,5),(75,3),(83,2),(89,1),(99,1)],
  [(3,6),(4,4),(6,2),(11,4),(18,3),(25,18),(35,3),(40,3),(50,6),(57,3),(59,3),(61,6),(65,2),(70,3),(75,1),(89,1),(96,1)],
  [(1,3),(18,2),(25,10),(35,2),(40,2),(50,3),(57,2),(59,2),(61,4),(65,2),(70,2),(88,1),(96,1)],
  [(3,3),(4,2),(6,1),(11,2),(18,1),(25,5),(35,1),(38,1),(40,1),(42,1),(50,3),(57,2),(59,1),(61,2),(71,1),(75,1),(83,1)],
  [(1,18),(20,9),(22,3),(25,45),(37,9),(38,9),(40,9),(42,9),(50,21),(57,18),(59,9),(61,18),(65,6),(71,9),(75,3),(89,3),(98,2),(99,1)],
  [(3,3),(4,2),(6,1),(11,2),(20,1),(25,4),(37,1),(38,1),(40,1),(42,1),(50,3),(57,2),(59,1),(61,2),(71,1),(75,1),(83,1)],
  [(1,3),(18,1),(25,4),(35,1),(38,1),(40,1),(42,1),(50,3),(57,2),(59,1),(61,2),(71,1),(75,1),(83,1)],
  [(3,6),(4,3),(6,3),(11,3),(16,4),(25,8),(28,6),(35,2),(36,6),(38,4),(39,2),(42,2),(50,6),(57,4),(59,2),(61,4),(71,2),(75,2),(83,2)],
  [(3,54),(4,27),(6,27),(11,27),(16,36),(25,108),(28,54),(35,18),(36,54),(38,15),(39,18),(50,54),(56,1),(57,15),(58,3),(59,18),(61,36),(70,18),(75,18),(83,18)],
  [(3,6),(4,3),(6,3),(11,3),(16,4),(25,10),(28,6),(38,4),(39,2),(40,6),(42,2),(50,6),(57,4),(59,2),(61,4),(71,2),(75,2),(83,2)],
  [(3,18),(4,9),(6,9),(11,9),(18,3),(19,3),(25,36),(37,3),(40,6),(48,18),(57,5),(58,1),(59,6),(61,12),(70,6),(75,6),(82,6)],
  [(3,6),(4,3),(6,3),(11,3),(25,8),(28,6),(37,4),(38,4),(39,2),(40,6),(42,2),(50,6),(57,4),(59,2),(61,4),(71,2),(75,2),(83,2)],
  [(3,12),(4,6),(6,6),(11,6),(16,8),(25,24),(28,12),(38,3),(39,4),(40,12),(50,12),(57,3),(58,1),(59,4),(61,8),(70,4),(75,4),(83,4)],
  [(3,150),(4,75),(6,75),(11,75),(16,200),(25,500),(28,300),(35,100),(36,300),(38,80),(39,100),(50,150),(56,8),(57,80),(58,20),(59,100),(61,200),(65,100),(70,100),(88,50),(96,50)],
]

private def rids_0T : List ℕ := [
  0,1,2,3,0,1,4,5,6,4,5,6,4,3,3,7,8,9,7,8,9,7,8,9,10,
  8,9,10,11,9,12,11,13,14,14,14,7,8,9,7,8,9,7,8,9,12,8,9,10,8,
  9,10,11,9,12,11,13,12,11,13,12,11,13,12,11,13,14,14,14,14,7,8,9,7,8,
  9,7,8,9,12,8,9,12,15,9,10,8,9,10,16,9,17,11,13,12,11,13,12,11,13,
  12,11,13,12,11,13,12,15,13,12,15,13,12,15,13,14,14,14,14,14,7,8,9,7,8,
  9,7,8,9,18,8,9,12,15,9,19,19,20,10,8,9,10,11,9,12,11,13,12,11,13,
  19,21,20,19,15,20,17,15,22,17,11,22,23,21,24,12,11,13,12,15,13,23,21,24,12,
  15,13,23,21,24,23,21,24,14,14,14,14,14,25
]

set_option maxRecDepth 200000 in
private lemma check_0T_ok :
    checkZipped 0 true rays_0T (validList 0 true) rids_0T = true := by decide

lemma refute_group_0T (W1 d3v debv r0 r1 u0c u0q s modeA modeB : ℕ)
    (hvalid : validKey 0 true W1 d3v debv r0 r1 u0c u0q s modeA modeB = true)
    (x : ℕ → ℕ)
    (hrows : ∀ r ∈ rowsOf 0 true W1 d3v debv r0 r1 u0c u0q s modeA modeB, dotS r.1 x ≤ r.2) :
    False := by
  have hmem := mem_validList 0 true W1 d3v debv r0 r1 u0c u0q s modeA modeB hvalid
  obtain ⟨ws, hchk⟩ := checkZipped_sound 0 true rays_0T _ _ check_0T_ok _ hmem
  exact farkas_refute_sorted x _ hrows ws hchk

private def rays_0F : Array (List (ℕ × ℕ)) := #[
  [(1,90),(22,15),(25,180),(35,72),(40,72),(50,105),(57,72),(58,18),(59,45),(65,30),(73,45),(75,15),(89,15),(98,10),(99,5)],
  [(1,18),(22,3),(25,45),(35,15),(40,15),(50,21),(57,15),(58,3),(59,9),(65,6),(73,9),(75,3),(89,3),(98,2),(99,1)],
  [(1,3),(25,12),(37,2),(40,2),(50,3),(57,2),(59,2),(65,2),(72,2),(88,1),(96,1)],
  [(1,3),(25,10),(35,2),(40,2),(50,3),(57,2),(59,2),(65,2),(72,2),(88,1),(96,1)],
  [(1,3),(25,12),(35,2),(40,2),(50,3),(57,2),(59,2),(62,4),(65,2),(70,2),(88,1),(96,1)],
  [(3,18),(4,12),(6,6),(11,12),(22,3),(25,36),(37,9),(38,9),(40,9),(42,9),(50,21),(57,18),(59,9),(62,18),(65,6),(71,9),(75,3),(89,3),(98,2),(99,1)],
  [(1,18),(22,3),(25,45),(35,9),(38,9),(40,9),(42,9),(50,21),(57,18),(59,9),(62,18),(65,6),(71,9),(75,3),(89,3),(98,2),(99,1)],
  [(3,9),(4,6),(6,3),(11,6),(15,15),(18,6),(23,3),(25,24),(37,3),(38,6),(40,6),(50,12),(57,12),(59,6),(65,6),(73,6),(88,3),(98,2),(99,1)],
  [(1,15),(25,50),(28,10),(36,10),(37,10),(38,8),(39,10),(50,15),(57,8),(58,2),(59,10),(62,20),(65,10),(70,10),(88,5),(96,5)],
  [(1,90),(18,9),(22,15),(25,180),(37,72),(40,72),(50,105),(57,72),(58,18),(59,45),(61,90),(65,30),(71,45),(75,15),(89,15),(98,10),(99,5)],
  [(1,36),(18,3),(22,6),(25,90),(37,30),(40,30),(50,42),(57,30),(58,6),(59,18),(61,36),(65,12),(71,18),(75,6),(89,6),(98,4),(99,2)],
  [(1,3),(18,1),(25,12),(37,2),(40,2),(50,3),(57,2),(59,2),(61,4),(65,2),(70,2),(88,1),(96,1)],
  [(3,12),(4,8),(6,4),(11,8),(18,5),(22,1),(25,20),(35,5),(38,5),(40,5),(42,5),(50,13),(52,2),(57,10),(59,5),(61,10),(65,2),(71,5),(75,3),(83,2),(89,1),(99,1)],
  [(3,18),(4,12),(6,6),(11,12),(18,9),(22,3),(25,45),(35,9),(38,9),(40,9),(42,9),(50,21),(57,18),(59,9),(61,18),(65,6),(71,9),(75,3),(89,3),(98,2),(99,1)],
  [(1,3),(18,2),(25,10),(35,2),(40,2),(50,3),(57,2),(59,2),(61,4),(65,2),(70,2),(88,1),(96,1)],
  [(1,9),(15,3),(18,6),(23,3),(25,24),(37,3),(38,6),(40,6),(50,12),(57,12),(59,6),(61,12),(65,6),(71,6),(88,3),(98,2),(99,1)],
  [(3,6),(4,4),(6,2),(11,4),(18,2),(25,16),(37,4),(40,4),(50,6),(55,2),(57,3),(58,1),(59,4),(61,8),(65,4),(70,4),(88,2),(96,2)],
  [(3,3),(4,2),(6,1),(11,2),(20,2),(25,10),(37,2),(40,2),(50,3),(57,2),(59,2),(61,4),(65,2),(70,2),(88,1),(96,1)],
  [(3,30),(4,15),(6,15),(11,15),(16,40),(25,100),(28,20),(35,20),(36,20),(38,16),(39,20),(50,30),(57,16),(58,4),(59,20),(61,40),(65,20),(70,20),(88,10),(96,10)],
]

private def rids_0F : List ℕ := [
  0,1,2,3,0,1,4,5,6,4,5,6,4,5,1,7,3,3,3,8,9,10,11,9,10,
  11,12,13,11,9,10,12,10,12,13,12,13,12,13,12,7,7,14,14,14,14,14,9,10,11,
  9,10,11,12,13,11,9,10,12,10,15,13,12,13,12,13,16,12,16,16,12,12,12,14,14,
  14,14,14,14,17,9,10,11,9,10,12,13,16,16,12,14,14,14,14,18
]

set_option maxRecDepth 200000 in
private lemma check_0F_ok :
    checkZipped 0 false rays_0F (validList 0 false) rids_0F = true := by decide

lemma refute_group_0F (W1 d3v debv r0 r1 u0c u0q s modeA modeB : ℕ)
    (hvalid : validKey 0 false W1 d3v debv r0 r1 u0c u0q s modeA modeB = true)
    (x : ℕ → ℕ)
    (hrows : ∀ r ∈ rowsOf 0 false W1 d3v debv r0 r1 u0c u0q s modeA modeB, dotS r.1 x ≤ r.2) :
    False := by
  have hmem := mem_validList 0 false W1 d3v debv r0 r1 u0c u0q s modeA modeB hvalid
  obtain ⟨ws, hchk⟩ := checkZipped_sound 0 false rays_0F _ _ check_0F_ok _ hmem
  exact farkas_refute_sorted x _ hrows ws hchk

private def rays_1T : Array (List (ℕ × ℕ)) := #[
  [(1,1),(25,2),(33,2),(35,1),(48,1),(57,2),(59,1),(64,2),(73,1),(74,1),(75,1)],
  [(1,2),(25,3),(33,2),(35,1),(50,2),(57,2),(59,1),(64,1),(73,1),(74,1),(75,1)],
  [(1,2),(25,4),(33,2),(35,1),(50,2),(57,2),(59,1),(64,1),(73,1),(74,1),(75,1)],
  [(1,3),(25,5),(33,2),(35,1),(47,1),(50,3),(57,2),(59,1),(73,1),(74,1),(75,1)],
  [(1,3),(25,6),(33,2),(35,1),(47,1),(50,3),(57,2),(59,1),(73,1),(74,1),(75,1)],
  [(1,3),(25,7),(33,1),(35,1),(47,1),(50,3),(57,1),(59,1),(72,1),(74,1),(75,1)],
  [(1,1),(25,6),(33,4),(35,2),(48,1),(57,4),(59,2),(64,3),(65,2),(73,2),(85,2)],
  [(1,2),(25,4),(33,2),(35,1),(50,2),(57,2),(59,1),(65,1),(73,1),(84,1)],
  [(1,6),(25,18),(33,3),(35,3),(50,6),(57,3),(59,3),(65,2),(72,3),(75,1),(89,1),(96,1)],
  [(1,2),(25,8),(33,4),(35,2),(50,2),(57,4),(59,2),(64,1),(65,2),(73,2),(88,1),(97,1)],
  [(1,3),(25,10),(33,2),(35,2),(50,3),(57,2),(59,2),(65,2),(72,2),(88,1),(96,1)],
  [(1,1),(25,2),(33,2),(35,1),(48,1),(57,2),(59,1),(62,2),(64,2),(71,1),(74,1),(75,1)],
  [(1,2),(25,3),(33,2),(35,1),(50,2),(57,2),(59,1),(62,2),(64,1),(71,1),(74,1),(75,1)],
  [(1,2),(25,4),(33,2),(35,1),(50,2),(57,2),(59,1),(62,2),(64,1),(71,1),(74,1),(75,1)],
  [(1,3),(25,6),(33,2),(35,1),(47,1),(50,3),(57,2),(59,1),(62,2),(71,1),(74,1),(75,1)],
  [(1,3),(25,7),(33,1),(35,1),(47,1),(50,3),(57,1),(59,1),(62,2),(70,1),(74,1),(75,1)],
  [(1,1),(25,6),(33,4),(35,2),(48,1),(57,4),(59,2),(62,4),(64,3),(65,2),(71,2),(85,2)],
  [(1,2),(25,4),(33,2),(35,1),(50,2),(57,2),(59,1),(62,2),(65,1),(71,1),(84,1)],
  [(1,18),(22,3),(25,45),(33,18),(35,9),(50,21),(57,18),(59,9),(62,18),(65,6),(71,9),(75,3),(89,3),(98,2),(99,1)],
  [(1,6),(25,18),(33,3),(35,3),(50,6),(57,3),(59,3),(62,6),(65,2),(70,3),(75,1),(89,1),(96,1)],
  [(1,2),(25,8),(33,4),(35,2),(50,2),(57,4),(59,2),(62,4),(64,1),(65,2),(71,2),(88,1),(97,1)],
  [(1,3),(25,10),(33,2),(35,2),(50,3),(57,2),(59,2),(62,4),(65,2),(70,2),(88,1),(96,1)],
  [(1,1),(16,2),(25,2),(33,2),(35,1),(48,1),(57,2),(59,1),(61,2),(64,2),(71,1),(74,1),(75,1)],
  [(1,2),(16,2),(25,3),(33,2),(35,1),(50,2),(57,2),(59,1),(61,2),(64,1),(71,1),(74,1),(75,1)],
  [(1,3),(16,2),(25,4),(33,2),(35,1),(50,3),(51,1),(52,1),(57,2),(59,1),(61,2),(71,1),(74,1),(75,1)],
  [(1,3),(16,2),(25,5),(33,2),(35,1),(47,1),(50,3),(57,2),(59,1),(61,2),(71,1),(74,1),(75,1)],
  [(1,3),(16,2),(25,6),(33,2),(35,1),(47,1),(50,3),(57,2),(59,1),(61,2),(71,1),(74,1),(75,1)],
  [(1,3),(16,2),(25,7),(33,1),(35,1),(47,1),(50,3),(57,1),(59,1),(61,2),(70,1),(74,1),(75,1)],
  [(3,6),(4,4),(6,2),(11,4),(16,6),(25,6),(33,6),(35,3),(50,6),(57,6),(59,3),(61,6),(64,3),(71,3),(74,3),(75,3)],
  [(1,1),(16,4),(25,6),(33,4),(35,2),(48,1),(57,4),(59,2),(61,4),(64,3),(65,2),(71,2),(85,2)],
  [(1,6),(16,6),(25,18),(33,3),(35,3),(50,6),(57,3),(59,3),(61,6),(65,2),(70,3),(75,1),(89,1),(96,1)],
  [(3,3),(4,2),(6,1),(11,2),(16,2),(25,3),(33,2),(35,1),(50,3),(51,1),(52,1),(57,2),(59,1),(61,2),(71,1),(74,1),(75,1)],
  [(3,6),(4,4),(6,2),(11,4),(16,6),(25,12),(33,6),(35,3),(50,6),(57,6),(59,3),(61,6),(65,3),(71,3),(84,3)],
  [(3,18),(4,12),(6,6),(11,12),(16,18),(22,3),(25,45),(33,18),(35,9),(50,21),(57,18),(59,9),(61,18),(65,6),(71,9),(75,3),(89,3),(98,2),(99,1)],
  [(1,3),(16,4),(25,8),(33,4),(35,2),(50,3),(51,1),(52,1),(57,4),(59,2),(61,4),(65,2),(71,2),(88,1),(97,1)],
  [(1,3),(16,4),(25,10),(33,2),(35,2),(50,3),(57,2),(59,2),(61,4),(65,2),(70,2),(88,1),(96,1)],
  [(3,3),(4,2),(6,1),(11,2),(16,2),(25,7),(33,1),(35,1),(47,1),(50,3),(57,1),(59,1),(61,2),(70,1),(74,1),(75,1)],
  [(3,3),(4,2),(6,1),(11,2),(16,2),(25,5),(33,2),(35,1),(50,3),(51,1),(52,1),(57,2),(59,1),(61,2),(71,1),(74,1),(75,1)],
  [(3,6),(4,4),(6,2),(11,4),(16,6),(25,18),(33,3),(35,3),(50,6),(57,3),(59,3),(61,6),(65,2),(70,3),(75,1),(89,1),(96,1)],
  [(3,3),(4,2),(6,1),(11,2),(16,2),(25,4),(33,2),(35,1),(50,3),(51,1),(52,1),(57,2),(59,1),(61,2),(71,1),(74,1),(75,1)],
  [(3,6),(4,4),(6,2),(11,4),(16,6),(25,12),(33,6),(35,3),(48,6),(51,7),(52,7),(57,6),(59,3),(61,6),(65,2),(71,3),(75,1),(89,1),(97,1)],
  [(3,6),(4,4),(6,2),(11,4),(16,6),(25,15),(33,3),(35,3),(48,6),(51,7),(52,7),(57,3),(59,3),(61,6),(65,2),(70,3),(75,1),(89,1),(97,1)],
]

private def rids_1T : List ℕ := [
  0,1,2,3,4,5,1,6,2,7,3,3,4,8,9,10,11,12,13,3,14,15,11,12,13,
  3,14,15,11,12,13,3,14,15,12,16,13,17,18,18,14,19,12,16,13,17,18,18,14,19,
  12,16,13,17,18,18,14,19,20,21,20,21,20,21,22,23,24,25,26,27,22,23,24,25,26,
  27,22,23,24,25,26,27,22,23,24,25,26,27,28,23,24,25,26,27,28,23,24,25,26,27,
  23,29,24,24,25,25,26,30,23,29,24,24,25,25,26,30,23,29,24,24,25,25,26,30,23,
  29,24,24,25,25,26,30,31,29,24,32,25,33,26,30,31,29,24,32,25,33,26,30,34,35,
  34,35,34,35,34,35,34,35,34,35,22,23,24,25,26,27,22,23,24,25,26,27,22,23,24,
  25,26,27,22,23,24,25,26,27,22,23,24,25,26,27,28,23,24,25,26,27,28,31,24,25,
  26,36,28,23,24,25,26,27,28,31,31,37,37,36,28,31,31,37,37,36,23,29,24,24,25,
  25,26,30,23,29,24,24,25,25,26,30,23,29,24,24,25,25,26,30,23,29,24,24,25,25,
  26,30,23,29,24,24,25,25,26,30,31,29,24,32,25,33,26,30,31,31,24,32,33,33,30,
  38,31,29,24,32,25,33,26,30,31,31,39,32,33,33,38,38,31,31,31,32,33,33,38,38,
  34,35,34,35,34,35,34,35,34,35,34,35,40,35,34,35,40,41,40,41
]

set_option maxRecDepth 200000 in
private lemma check_1T_ok :
    checkZipped 1 true rays_1T (validList 1 true) rids_1T = true := by decide

lemma refute_group_1T (W1 d3v debv r0 r1 u0c u0q s modeA modeB : ℕ)
    (hvalid : validKey 1 true W1 d3v debv r0 r1 u0c u0q s modeA modeB = true)
    (x : ℕ → ℕ)
    (hrows : ∀ r ∈ rowsOf 1 true W1 d3v debv r0 r1 u0c u0q s modeA modeB, dotS r.1 x ≤ r.2) :
    False := by
  have hmem := mem_validList 1 true W1 d3v debv r0 r1 u0c u0q s modeA modeB hvalid
  obtain ⟨ws, hchk⟩ := checkZipped_sound 1 true rays_1T _ _ check_1T_ok _ hmem
  exact farkas_refute_sorted x _ hrows ws hchk

private def rays_1F : Array (List (ℕ × ℕ)) := #[
  [(1,9),(8,6),(22,3),(25,24),(31,6),(37,6),(38,6),(40,6),(50,12),(57,12),(59,6),(66,3),(73,6),(88,3),(98,2),(99,1)],
  [(1,12),(8,3),(22,3),(50,15),(95,3),(98,2),(99,1)],
  [(1,9),(8,6),(22,3),(25,30),(31,6),(37,6),(38,6),(40,6),(50,12),(57,12),(59,6),(66,3),(73,6),(88,3),(98,2),(99,1)],
  [(1,45),(8,30),(22,15),(25,150),(35,30),(40,30),(50,60),(56,6),(57,30),(59,30),(62,60),(66,15),(70,30),(88,15),(98,10),(99,5)],
  [(1,9),(8,6),(25,36),(35,6),(40,6),(50,9),(57,5),(58,1),(59,6),(66,6),(72,6),(88,3),(96,3)],
  [(1,3),(25,10),(35,2),(40,2),(50,3),(57,2),(59,2),(65,2),(72,2),(88,1),(96,1)],
  [(1,9),(8,6),(22,3),(25,24),(35,6),(38,6),(40,6),(42,6),(50,12),(57,12),(59,6),(62,12),(66,3),(71,6),(88,3),(98,2),(99,1)],
  [(1,9),(8,6),(22,3),(25,30),(37,6),(38,6),(40,6),(42,6),(50,12),(57,12),(59,6),(62,12),(66,3),(71,6),(88,3),(98,2),(99,1)],
  [(1,9),(8,6),(25,36),(37,6),(40,6),(50,9),(57,5),(58,1),(59,6),(62,12),(66,6),(70,6),(88,3),(96,3)],
  [(3,9),(4,6),(6,3),(8,12),(11,6),(22,3),(25,24),(35,6),(38,6),(40,6),(42,6),(50,12),(57,12),(59,6),(62,12),(66,3),(71,6),(88,3),(98,2),(99,1)],
  [(3,12),(4,8),(6,4),(8,10),(11,8),(22,1),(25,20),(35,5),(38,5),(40,5),(42,5),(50,13),(52,2),(57,10),(59,5),(62,10),(66,1),(71,5),(75,3),(83,2),(89,1),(99,1)],
  [(3,90),(4,60),(6,30),(8,90),(11,60),(22,15),(25,225),(35,45),(40,45),(50,105),(57,45),(58,9),(59,45),(62,90),(66,15),(70,36),(71,9),(75,15),(89,15),(98,10),(99,5)],
  [(3,9),(4,6),(6,3),(8,12),(11,6),(25,36),(35,6),(40,6),(50,9),(57,5),(58,1),(59,6),(62,12),(66,6),(70,6),(88,3),(96,3)],
  [(1,15),(25,24),(35,6),(38,6),(40,6),(42,6),(50,15),(52,3),(57,12),(59,6),(62,12),(65,2),(71,6),(75,4),(83,3),(89,1),(97,1)],
  [(1,3),(25,5),(35,1),(38,1),(40,1),(42,1),(50,3),(57,2),(59,1),(62,2),(71,1),(75,1),(83,1)],
  [(1,18),(25,36),(35,6),(40,6),(50,18),(57,5),(58,1),(59,6),(62,12),(70,6),(75,6),(83,6)],
  [(3,18),(4,12),(6,6),(8,24),(11,12),(22,6),(25,48),(37,12),(40,12),(50,24),(55,12),(56,3),(57,12),(59,12),(61,12),(66,6),(70,6),(72,6),(88,6),(98,4),(99,2)],
  [(1,3),(15,2),(25,8),(37,2),(38,2),(40,2),(50,3),(55,2),(57,4),(59,2),(65,2),(73,2),(88,1),(96,1)],
  [(3,18),(4,12),(6,6),(8,24),(11,12),(15,30),(18,12),(23,6),(25,48),(37,6),(40,12),(50,24),(56,3),(57,12),(59,12),(66,6),(72,12),(88,6),(98,4),(99,2)],
  [(3,9),(4,6),(6,3),(8,12),(11,6),(15,12),(18,6),(23,3),(25,24),(35,6),(38,6),(40,6),(50,12),(57,12),(59,6),(66,3),(73,6),(88,3),(98,2),(99,1)],
  [(3,45),(4,30),(6,15),(8,60),(11,30),(15,60),(18,30),(23,15),(25,150),(35,30),(40,30),(50,60),(57,24),(58,6),(59,30),(66,15),(72,30),(88,15),(98,10),(99,5)],
  [(1,3),(15,4),(18,2),(25,8),(35,2),(38,2),(40,2),(50,3),(57,4),(59,2),(65,2),(73,2),(88,1),(96,1)],
  [(1,15),(15,25),(18,10),(25,50),(37,5),(40,10),(50,15),(57,8),(58,2),(59,10),(65,10),(72,10),(88,5),(96,5)],
  [(1,3),(25,10),(35,2),(40,2),(50,3),(57,2),(59,2),(62,4),(65,2),(70,2),(88,1),(96,1)],
  [(3,15),(4,10),(6,5),(8,10),(11,10),(25,50),(28,10),(36,10),(37,10),(38,8),(39,10),(50,15),(57,8),(58,2),(59,10),(62,20),(65,10),(70,10),(88,5),(96,5)],
  [(1,3),(8,2),(18,1),(22,1),(25,8),(37,2),(38,2),(40,2),(42,2),(50,4),(51,2),(52,2),(57,4),(59,2),(61,4),(66,1),(71,2),(88,1),(99,1)],
  [(1,9),(8,6),(18,3),(22,3),(25,30),(37,6),(38,6),(40,6),(42,6),(50,12),(57,12),(59,6),(61,12),(66,3),(71,6),(88,3),(98,2),(99,1)],
  [(1,45),(8,30),(18,15),(22,15),(25,150),(37,30),(40,30),(50,60),(56,6),(57,30),(59,30),(61,60),(66,15),(70,30),(88,15),(98,10),(99,5)],
  [(1,9),(8,6),(18,3),(25,36),(37,6),(40,6),(50,9),(57,5),(58,1),(59,6),(61,12),(66,6),(70,6),(88,3),(96,3)],
  [(3,6),(4,4),(6,2),(8,8),(11,4),(19,4),(22,2),(25,16),(37,4),(40,4),(50,8),(51,4),(52,4),(56,1),(57,4),(59,4),(61,8),(66,2),(70,4),(88,2),(99,2)],
  [(36,1),(37,1),(44,1)],
  [(3,6),(4,4),(6,2),(8,8),(11,4),(18,2),(19,2),(23,2),(25,16),(37,2),(40,4),(50,8),(51,4),(52,4),(56,1),(57,4),(59,4),(61,8),(66,2),(70,4),(88,2),(99,2)],
  [(3,9),(4,6),(6,3),(8,12),(11,6),(18,3),(19,3),(23,3),(25,30),(37,3),(40,6),(50,12),(57,6),(59,6),(61,12),(66,3),(70,6),(88,3),(98,2),(99,1)],
  [(3,3),(4,2),(6,1),(8,4),(11,2),(18,1),(19,1),(23,1),(25,8),(37,1),(38,2),(40,2),(50,4),(51,2),(52,2),(57,4),(59,2),(61,4),(66,1),(71,2),(88,1),(99,1)],
  [(1,3),(18,1),(19,1),(25,8),(37,1),(38,2),(40,2),(50,3),(51,3),(52,3),(57,4),(59,2),(61,4),(65,2),(71,2),(88,1),(97,1)],
  [(1,3),(18,1),(19,1),(25,10),(37,1),(40,2),(50,3),(57,2),(59,2),(61,4),(65,2),(70,2),(88,1),(96,1)],
  [(1,6),(14,2),(17,4),(25,16),(37,2),(40,4),(50,6),(57,3),(58,1),(59,4),(65,4),(72,4),(88,2),(96,2)],
  [(3,9),(4,6),(6,3),(11,6),(14,2),(17,6),(25,24),(37,2),(40,6),(50,3),(51,6),(52,6),(57,6),(59,6),(65,12),(68,6),(72,6),(88,3),(96,3)],
  [(1,3),(18,2),(25,10),(35,2),(40,2),(50,3),(57,2),(59,2),(61,4),(65,2),(70,2),(88,1),(96,1)],
]

private def rids_1F : List ℕ := [
  0,0,0,1,1,0,2,2,2,3,2,4,4,4,0,0,0,0,0,0,2,2,2,2,4,
  4,4,4,0,2,4,0,2,4,5,5,5,5,6,6,0,1,1,1,7,7,2,3,3,8,
  8,8,6,6,6,6,6,6,3,3,7,2,8,8,8,4,6,3,8,6,7,8,6,6,6,
  9,9,6,7,7,3,3,3,8,8,8,6,6,6,6,9,6,7,7,7,3,8,8,8,8,
  6,7,8,6,7,8,6,6,6,10,10,9,7,7,7,3,11,8,12,8,6,6,9,6,10,
  9,7,7,7,7,8,8,8,8,6,7,8,13,14,15,0,0,0,16,16,16,2,2,2,0,
  0,9,0,16,16,2,2,2,2,0,2,17,5,9,9,6,18,16,16,11,11,3,9,9,19,
  9,19,18,11,11,20,3,19,20,21,22,23,23,5,5,23,23,23,5,24,23,23,23,25,25,
  25,1,1,1,26,26,26,27,26,28,28,28,25,25,25,25,25,25,26,26,26,26,28,28,28,
  28,25,26,28,25,26,28,25,25,16,25,29,16,16,29,26,26,20,26,25,25,25,25,25,29,
  25,30,26,26,26,26,26,25,26,25,26,19,19,19,19,31,29,29,30,32,32,20,30,33,33,
  33,19,30,29,29,30,26,26,32,20,30,33,26,34,35,16,16,16,16,16,16,16,16,16,16,
  17,16,16,16,16,16,16,18,16,18,18,36,18,18,16,18,18,18,18,18,18,18,37,38,38,
  38,38,38,38,38,38,38,38,38,38
]

set_option maxRecDepth 200000 in
private lemma check_1F_ok :
    checkZipped 1 false rays_1F (validList 1 false) rids_1F = true := by decide

lemma refute_group_1F (W1 d3v debv r0 r1 u0c u0q s modeA modeB : ℕ)
    (hvalid : validKey 1 false W1 d3v debv r0 r1 u0c u0q s modeA modeB = true)
    (x : ℕ → ℕ)
    (hrows : ∀ r ∈ rowsOf 1 false W1 d3v debv r0 r1 u0c u0q s modeA modeB, dotS r.1 x ≤ r.2) :
    False := by
  have hmem := mem_validList 1 false W1 d3v debv r0 r1 u0c u0q s modeA modeB hvalid
  obtain ⟨ws, hchk⟩ := checkZipped_sound 1 false rays_1F _ _ check_1F_ok _ hmem
  exact farkas_refute_sorted x _ hrows ws hchk
end

section
open Finset E19H43Core
open scoped Classical

lemma deg_eq_12_std (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4) (v : Fin 13) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
    3 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card +
    2 * (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 12 := by
  convert deg_eq_12_gen L hsize hlin hcov hb4 v

private lemma w1_per_4block_le_1_of_dp0 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hdp0 : 3 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card +
      (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card = 6)
    (bv : Block13) (hbvL : bv ∈ L) (hbv4 : bv.card = 4) :
    (bv.filter fun u => (L.filter fun a => a.card = 4 ∧ u ∈ a).card = 1).card ≤ 1 := by
  have hm := magic_w0_w1_bound L hsize hlin hcov hb4
  rw [hn4] at hm
  have hm' : 6 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card +
      2 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card +
      2 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 4).card +
      16 * 6 = 78 + ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ∧
      ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ≤ 30 := by
    convert hm using 2
  have hc2 : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 30 := by omega
  have hW4_0 : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 4).card = 0 := by omega
  by_contra hgt1
  have hsum_deg : ∑ x ∈ bv, ((L.filter fun a => a.card = 4 ∧ x ∈ a).card - 1) = 5 := by
    have hdisj_all : ∀ a ∈ (L.filter fun a => a.card = 4).erase bv, (a ∩ bv).card = 1 := fun a ha => by
      have haL4 := (mem_erase.mp ha).2; have hne := (mem_erase.mp ha).1
      have hne_i := all_L4_inter_of_c2_eq L (by rw [hn4]; convert hc2) a haL4 bv (mem_filter.mpr ⟨hbvL, hbv4⟩) hne
      have hle1' := hlin a (mem_filter.mp haL4).1 bv hbvL hne
      have hge1 := card_pos.mpr hne_i; omega
    have hswap : ∑ x ∈ bv, ((L.filter fun a => a.card = 4 ∧ x ∈ a).card - 1) =
        ∑ a ∈ (L.filter fun a => a.card = 4).erase bv, (a ∩ bv).card := by
      have hl : ∑ x ∈ bv, ((L.filter fun a => a.card = 4 ∧ x ∈ a).card - 1) =
          ∑ x ∈ bv, ∑ a ∈ (L.filter fun a => a.card = 4).erase bv, if x ∈ a then 1 else 0 := by
        refine sum_congr rfl fun x hx => ?_
        rw [← card_filter]
        have heq : ((L.filter fun a => a.card = 4).erase bv).filter (fun a => x ∈ a) =
            (L.filter fun a => a.card = 4 ∧ x ∈ a).erase bv := by
          ext a; simp only [mem_filter, mem_erase]
          exact ⟨fun ⟨⟨hne, hL, h4⟩, hxa⟩ => ⟨hne, hL, h4, hxa⟩, fun ⟨hne, hL, h4, hxa⟩ => ⟨⟨hne, hL, h4⟩, hxa⟩⟩
        rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hbvL, hbv4, hx⟩)]
      have hr : ∑ a ∈ (L.filter fun a => a.card = 4).erase bv, (a ∩ bv).card =
          ∑ a ∈ (L.filter fun a => a.card = 4).erase bv, ∑ x ∈ bv, if x ∈ a then 1 else 0 :=
        sum_congr rfl fun a _ => by rw [← card_filter]; congr 1; ext x; simp only [mem_inter, mem_filter]; exact and_comm
      rw [hl, hr, sum_comm]
    rw [hswap, sum_congr rfl hdisj_all, sum_const, card_erase_of_mem (mem_filter.mpr ⟨hbvL, hbv4⟩), hn4]; rfl
  have hd4_le3 : ∀ x ∈ bv, (L.filter fun a => a.card = 4 ∧ x ∈ a).card ≤ 3 := fun x _ => by
    have h12' := deg_eq_12_std L hsize hlin hcov hb4 x
    by_contra hgt3
    have h4 : (L.filter fun a => a.card = 4 ∧ x ∈ a).card = 4 := by omega
    have : 0 < (Finset.univ.filter fun u : Fin 13 => (L.filter fun a => a.card = 4 ∧ u ∈ a).card = 4).card :=
      card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, h4⟩⟩
    omega
  have hle_sum : ∑ x ∈ bv, ((L.filter fun a => a.card = 4 ∧ x ∈ a).card - 1) ≤
      2 * (bv \ (bv.filter fun u => (L.filter fun a => a.card = 4 ∧ u ∈ a).card = 1)).card := by
    conv_lhs => rw [← union_sdiff_of_subset (filter_subset (fun u => (L.filter fun a => a.card = 4 ∧ u ∈ a).card = 1) bv)]
    rw [sum_union disjoint_sdiff_self_right]
    have h0' : ∑ x ∈ bv.filter (fun u => (L.filter fun a => a.card = 4 ∧ u ∈ a).card = 1),
        ((L.filter fun a => a.card = 4 ∧ x ∈ a).card - 1) = 0 :=
      sum_eq_zero fun x hx => by rw [(mem_filter.mp hx).2]; rfl
    rw [h0', zero_add]
    calc ∑ x ∈ bv \ _, ((L.filter fun a => a.card = 4 ∧ x ∈ a).card - 1)
        ≤ ∑ _x ∈ bv \ _, 2 := sum_le_sum fun x hx => by have := hd4_le3 x (mem_sdiff.mp hx).1; omega
      _ = 2 * (bv \ _).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hcs := card_sdiff_add_card_eq_card (filter_subset (fun u => (L.filter fun a => a.card = 4 ∧ u ∈ a).card = 1) bv)
  omega

/-
# Global `t0/d3` bounds, `Q_6`/`eb_qcov` bounds, and `N2pp` pair-counting bounds
-/

set_option maxHeartbeats 800000 in
/-- Global degree-3 and `t0..t3` bounds on `P_all = W0_set ∪ W1_set = insert s1 R`. -/
lemma global_t0_and_d3_bounds (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL3_lo : 8 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hL3_hi : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hW0_le1 : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card ≤ 1)
    (s1 : Fin 13) (R : Finset (Fin 13))
    (hs1_notR : s1 ∉ R)
    (hP_eq : insert s1 R =
      (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0) ∪
      (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1))
    (hW0_1_spec : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 1 →
      (L.filter fun b => b.card = 4 ∧ s1 ∈ b).card = 0 ∧
      R = Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1)
    (hW0_0_spec : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 0 →
      (L.filter fun b => b.card = 4 ∧ s1 ∈ b).card = 1 ∧
      ∀ v ∈ R, (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card ≤ (L.filter fun b => b.card = 3 ∧ v ∈ b).card)
    (v_i : Fin 13) (hv_P : v_i ∈ insert s1 R) :
    let W0 := (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card
    let W1 := (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card
    let p := W0 + W1
    let is_s1 : Bool := decide (v_i = s1)
    let d3v := (L.filter fun b => b.card = 3 ∧ v_i ∈ b).card
    let u0c := if W0 = 1 ∧ !is_s1 then min 3 (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card else 0
    let R0 := R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0
    let R1 := R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 1
    let R2 := R.filter fun v => 2 ≤ (L.filter fun b => b.card = 3 ∧ v ∈ b).card
    let r0 := R0.card
    let r1 := R1.card
    let r2 := R2.card
    let dp_budget := 6 - 3 * W0 - W1
    let sh_w1 := if dp_budget = 0 then 0 else if dp_budget ≤ 2 then 1 else 3
    let d3_u0_is0 : Bool := W0 == 1 && ((is_s1 && d3v == 0) || (!is_s1 && u0c == 0))
    let w1_d3_0_lb := r0 + (if W0 = 0 ∧ is_s1 = true ∧ d3v = 0 then 1 else 0)
    let cnt_out_r2 := (if d3_u0_is0 then 1 else 0) + (w1_d3_0_lb - sh_w1)
    let max_d3_r2 := (9 - cnt_out_r2) / 2
    let T := L.filter fun b => b.card = 3
    let P_all := insert s1 R
    let t0 := (T.filter fun b => (b ∩ P_all).card = 0).card
    let t1 := (T.filter fun b => (b ∩ P_all).card = 1).card
    let t2 := (T.filter fun b => (b ∩ P_all).card = 2).card
    let t3 := (T.filter fun b => (b ∩ P_all).card = 3).card
    let sum_d3_P := ∑ v ∈ P_all, (L.filter fun b => b.card = 3 ∧ v ∈ b).card
    let d3_u0 := if W0 = 1 ∧ !is_s1 then (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card else 0
    let s1_d3_max := if 1 ≤ r0 then 0 else min d3v (if 1 ≤ r1 then 1 else 4)
    let p_pos := if W0 = 1 ∧ !is_s1 then (if 1 ≤ u0c then 1 else 0) + r1 + r2
                 else if is_s1 then (if 1 ≤ d3v then 1 else 0) + r1 + r2
                 else (if 1 ≤ s1_d3_max then 1 else 0) + r1 + r2
    3 * W0 + W1 ≤ 6 ∧
    2 ≤ T.card ∧ T.card ≤ 7 ∧
    t0 + t1 + t2 + t3 = T.card ∧
    t1 + 2 * t2 + 3 * t3 = sum_d3_P ∧
    3 * t0 + t1 + 36 ≤ ch2 (13 - p) + 3 * W1 ∧
    6 * T.card + 3 * (24 - W1) + (if d3_u0_is0 then 13 - p else 0) ≤ 12 * (13 - p) + 2 * sum_d3_P ∧
    (r2 = 0 ∨ cnt_out_r2 ≤ 5) ∧
    (W0 = 0 → is_s1 = true → d3v = 1 → r0 = 0) ∧
    t2 + 3 * t3 ≤ ch2 p_pos ∧
    (W0 = 1 ∧ !is_s1 →
      (u0c ≤ 2 → d3_u0 = u0c) ∧ (3 ≤ u0c → 3 ≤ d3_u0 ∧ d3_u0 ≤ 6) ∧
      r1 + 2 * r2 + d3_u0 ≤ sum_d3_P ∧ sum_d3_P ≤ d3_u0 + r1 + max_d3_r2 * r2 ∧
      t0 + d3_u0 ≤ T.card) ∧
    (is_s1 = true →
      d3_u0 = 0 ∧ d3v + r1 + 2 * r2 ≤ sum_d3_P ∧ sum_d3_P ≤ d3v + r1 + max_d3_r2 * r2 ∧
      t0 + d3v ≤ T.card) ∧
    (W0 = 0 ∧ !is_s1 →
      d3_u0 = 0 ∧ r1 + 2 * r2 ≤ sum_d3_P ∧ sum_d3_P ≤ s1_d3_max + r1 + max_d3_r2 * r2) := by
  intro W0 W1 p is_s1 d3v u0c R0 R1 R2 r0 r1 r2 dp_budget sh_w1 d3_u0_is0 w1_d3_0_lb
    cnt_out_r2 max_d3_r2 T P_all t0 t1 t2 t3 sum_d3_P d3_u0 s1_d3_max p_pos
  let W0_set := Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0
  let W1_set := Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1
  have hdisj_W : Disjoint W0_set W1_set := Finset.disjoint_left.mpr fun v h0 h1 => by
    have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  have hP_card : P_all.card = p := by
    show (insert s1 R).card = W0 + W1
    rw [hP_eq, card_union_of_disjoint hdisj_W]
  have hP_def : ∀ v ∈ P_all, (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1 := fun v hv => by
    change v ∈ insert s1 R at hv; rw [hP_eq] at hv
    rcases mem_union.mp hv with h | h <;> (have := (mem_filter.mp h).2; omega)
  have hW1_P : (P_all.filter fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card = W1 := by
    have heq : P_all.filter (fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1) = W1_set := by
      ext v; simp only [P_all, hP_eq, W1_set, mem_filter, mem_union, mem_univ, true_and]
      constructor
      · exact fun ⟨_, h⟩ => h
      · exact fun h => ⟨Or.inr h, h⟩
    rw [heq]
  have hmag_le6 : 3 * W0 + W1 ≤ 6 := by
    have hm := magic_w0_w1_bound L hsize hlin hcov hb4
    rw [hn4] at hm
    change 6 * W0 + 2 * W1 + _ + _ = _ ∧ _ at hm
    omega
  have hT_bounds : 2 ≤ T.card ∧ T.card ≤ 7 := by
    have hdisj : Disjoint (L.filter fun b => b.card = 4) T := Finset.disjoint_left.mpr fun b h4 h3 => by
      have := (mem_filter.mp h4).2; have := (mem_filter.mp h3).2; omega
    have hun : (L.filter fun b => b.card = 4) ∪ T = L.filter fun b => 3 ≤ b.card := by
      ext b; simp only [T, mem_union, mem_filter]
      constructor
      · rintro (⟨h, h4⟩ | ⟨h, h3⟩) <;> exact ⟨h, by omega⟩
      · rintro ⟨h, h3⟩; have := hb4 b h; by_cases h4 : b.card = 4; exact Or.inl ⟨h, h4⟩; exact Or.inr ⟨h, by omega⟩
    have hc := card_union_of_disjoint hdisj; rw [hun, hn4] at hc; omega
  obtain ⟨ht_sum, hd3_sum, ht01, ht23, ht0_v, _⟩ := t0_pair_count_S L hlin hn4 P_all hP_def
  have hp_pos : 1 ≤ p := hP_card ▸ card_pos.mpr ⟨s1, mem_insert_self s1 R⟩
  rw [hP_card, hW1_P, choose_two_eq_ch2 (13 - p) (by omega)] at ht01
  -- Double count degrees in S = univ \ P_all for row 7!
  have hrow7 : 6 * T.card + 3 * (24 - W1) + (if d3_u0_is0 then 13 - p else 0) ≤ 12 * (13 - p) + 2 * sum_d3_P := by
    let S := Finset.univ \ P_all
    have hS_card : S.card = 13 - p := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hP_card]
    have hdeg_S : ∑ w ∈ S, (L.filter fun e => e.card = 2 ∧ w ∈ e).card +
        3 * ∑ w ∈ S, (L.filter fun b => b.card = 4 ∧ w ∈ b).card +
        2 * ∑ w ∈ S, (L.filter fun b => b.card = 3 ∧ w ∈ b).card = 12 * (13 - p) := by
      have hper : ∀ w ∈ S, (L.filter fun e => e.card = 2 ∧ w ∈ e).card +
          3 * (L.filter fun b => b.card = 4 ∧ w ∈ b).card +
          2 * (L.filter fun b => b.card = 3 ∧ w ∈ b).card = 12 := fun w _ =>
        deg_eq_12_std L hsize hlin hcov hb4 w
      have hs := sum_congr rfl hper
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, hS_card, smul_eq_mul] at hs
      omega
    have hsum4_all : ∑ v : Fin 13, (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 24 := by
      have h1 : ∑ v : Fin 13, (L.filter fun b => b.card = 4 ∧ v ∈ b).card =
          ∑ b ∈ L.filter fun b => b.card = 4, b.card := by
        have hl : ∑ v : Fin 13, (L.filter fun b => b.card = 4 ∧ v ∈ b).card =
            ∑ v : Fin 13, ∑ b ∈ L.filter fun b => b.card = 4, if v ∈ b then 1 else 0 :=
          sum_congr rfl fun v _ => by
            rw [← card_filter]; congr 1; ext b; simp only [mem_filter]
            exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
        have hr : ∑ b ∈ L.filter fun b => b.card = 4, b.card =
            ∑ b ∈ L.filter fun b => b.card = 4, ∑ v : Fin 13, if v ∈ b then 1 else 0 :=
          sum_congr rfl fun b _ => by rw [← card_filter, filter_mem_eq_inter, univ_inter]
        rw [hl, hr, sum_comm]
      rw [h1, sum_congr rfl fun b hb => (mem_filter.mp hb).2, sum_const, hn4]; rfl
    have hsum4_P : ∑ v ∈ P_all, (L.filter fun b => b.card = 4 ∧ v ∈ b).card = W1 := by
      have ht : ∀ v ∈ P_all, (L.filter fun b => b.card = 4 ∧ v ∈ b).card =
          if (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1 then 1 else 0 := fun v hv => by
        have := hP_def v hv; split_ifs <;> omega
      rw [sum_congr rfl ht, ← card_filter, hW1_P]
    have hsum4_S : ∑ w ∈ S, (L.filter fun b => b.card = 4 ∧ w ∈ b).card = 24 - W1 := by
      have hs := sum_sdiff (subset_univ P_all) (f := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card)
      change (∑ w ∈ S, _) + (∑ v ∈ P_all, _) = ∑ v : Fin 13, _ at hs
      clear * - hs hsum4_all hsum4_P; omega
    have hsum3_all : ∑ v : Fin 13, (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 3 * T.card := by
      have h1 : ∑ v : Fin 13, (L.filter fun b => b.card = 3 ∧ v ∈ b).card = ∑ b ∈ T, b.card := by
        have hl : ∑ v : Fin 13, (L.filter fun b => b.card = 3 ∧ v ∈ b).card =
            ∑ v : Fin 13, ∑ b ∈ T, if v ∈ b then 1 else 0 :=
          sum_congr rfl fun v _ => by
            rw [← card_filter]; congr 1; ext b; simp only [T, mem_filter]
            exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
        have hr : ∑ b ∈ T, b.card = ∑ b ∈ T, ∑ v : Fin 13, if v ∈ b then 1 else 0 :=
          sum_congr rfl fun b _ => by rw [← card_filter, filter_mem_eq_inter, univ_inter]
        rw [hl, hr, sum_comm]
      rw [h1, sum_congr rfl fun b hb => (mem_filter.mp hb).2, sum_const, smul_eq_mul, mul_comm]
    have hsum3_S : ∑ w ∈ S, (L.filter fun b => b.card = 3 ∧ w ∈ b).card + sum_d3_P = 3 * T.card := by
      have hs := sum_sdiff (subset_univ P_all) (f := fun v : Fin 13 => (L.filter fun b => b.card = 3 ∧ v ∈ b).card)
      change (∑ w ∈ S, _) + sum_d3_P = ∑ v : Fin 13, _ at hs
      clear * - hs hsum3_all; omega
    have hd2_S_lb : (if d3_u0_is0 then 13 - p else 0) ≤ ∑ w ∈ S, (L.filter fun e => e.card = 2 ∧ w ∈ e).card := by
      split_ifs with hu0
      · have hW0_1 : W0 = 1 := by
          simp only [d3_u0_is0, Bool.and_eq_true, beq_iff_eq] at hu0; exact hu0.1
        have hs1_d4 : (L.filter fun b => b.card = 4 ∧ s1 ∈ b).card = 0 := (hW0_1_spec hW0_1).1
        have hs1_d3 : (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card = 0 := by
          simp only [d3_u0_is0, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hu0
          rcases hu0.2 with ⟨his, hd0⟩ | ⟨hns, hu0c0⟩
          · have heq : v_i = s1 := of_decide_eq_true his
            exact heq ▸ hd0
          · have hu0c_eq : u0c = min 3 (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card := by
              simp [u0c, hW0_1, hns]
            omega
        have hper1 : ∀ w ∈ S, 1 ≤ (L.filter fun e => e.card = 2 ∧ w ∈ e).card := fun w hw => by
          have hne : s1 ≠ w := fun h => (mem_sdiff.mp hw).2 (h ▸ mem_insert_self s1 R)
          obtain ⟨b, hbL, hs1b, hwb⟩ := hcov s1 w hne
          have hb2 := hsize b hbL; have hb4' := hb4 b hbL
          have hne4 : b.card ≠ 4 := fun h4 => by
            have : 0 < (L.filter fun a => a.card = 4 ∧ s1 ∈ a).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, h4, hs1b⟩⟩
            omega
          have hne3 : b.card ≠ 3 := fun h3 => by
            have : 0 < (L.filter fun a => a.card = 3 ∧ s1 ∈ a).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, h3, hs1b⟩⟩
            omega
          exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, by omega, hwb⟩⟩
        calc 13 - p = ∑ _w ∈ S, 1 := by rw [sum_const, hS_card, smul_eq_mul, mul_one]
          _ ≤ ∑ w ∈ S, (L.filter fun e => e.card = 2 ∧ w ∈ e).card := sum_le_sum hper1
      · exact Nat.zero_le _
    omega
  -- Upper bound on d3(v) for v ∈ R2 using d2_ge_d3zero_outside + w1_per_4block_le_2_of_dp_le_2!
  have hR_W1 : ∀ v ∈ R, (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1 := fun v hv => by
    by_cases h0 : W0 = 0
    · have hvP : v ∈ insert s1 R := mem_insert_of_mem hv
      rw [hP_eq] at hvP
      rcases mem_union.mp hvP with h | h
      · exfalso; have : 0 < W0 := card_pos.mpr ⟨v, h⟩; omega
      · exact (mem_filter.mp h).2
    · have h1 : W0 = 1 := by omega
      rw [(hW0_1_spec h1).2] at hv; exact (mem_filter.mp hv).2
  have hR2_d3_ub : ∀ v ∈ R2, 2 * (L.filter fun b => b.card = 3 ∧ v ∈ b).card + cnt_out_r2 ≤ 9 := by
    intro v hvR2
    have hvR : v ∈ R := (mem_filter.mp hvR2).1
    have hvd3_ge2 : 2 ≤ (L.filter fun b => b.card = 3 ∧ v ∈ b).card := (mem_filter.mp hvR2).2
    have hvd4 : (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1 := hR_W1 v hvR
    have hpos4 : 0 < (L.filter fun b => b.card = 4 ∧ v ∈ b).card := by omega
    obtain ⟨bv, hbv⟩ := card_pos.mp hpos4
    have hbvL := (mem_filter.mp hbv).1; have hbv4 := (mem_filter.mp hbv).2.1; have hvbv := (mem_filter.mp hbv).2.2
    let D30_W1 := W1_set.filter fun u => (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 0
    let Out := (if d3_u0_is0 then ({s1} : Finset (Fin 13)) else ∅) ∪ (D30_W1 \ bv)
    have hOut_spec : ∀ y ∈ Out, y ∉ bv ∧ (L.filter fun b => b.card = 3 ∧ y ∈ b).card = 0 := fun y hy => by
      rcases mem_union.mp hy with h1 | h2
      · split_ifs at h1 with hu0
        · rw [mem_singleton.mp h1]
          have hW0_1 : W0 = 1 := by simp only [d3_u0_is0, Bool.and_eq_true, beq_iff_eq] at hu0; exact hu0.1
          have hs1_d4 := (hW0_1_spec hW0_1).1
          have hs1_d3 : (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card = 0 := by
            simp only [d3_u0_is0, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hu0
            rcases hu0.2 with ⟨his, hd0⟩ | ⟨hns, hu0c0⟩
            · exact (of_decide_eq_true his) ▸ hd0
            · have : u0c = min 3 (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card := by simp [u0c, hW0_1, hns]
              omega
          exact ⟨fun h => by
            have : 0 < (L.filter fun b => b.card = 4 ∧ s1 ∈ b).card := card_pos.mpr ⟨bv, mem_filter.mpr ⟨hbvL, hbv4, h⟩⟩
            omega, hs1_d3⟩
        · exact absurd h1 (notMem_empty _)
      · exact ⟨(mem_sdiff.mp h2).2, (mem_filter.mp (mem_sdiff.mp h2).1).2⟩
    have hd2_ge := d2_ge_d3zero_outside L hsize hcov hb4 v bv hbvL hbv4 hvbv hvd4 Out hOut_spec
    have h12 := deg_eq_12_std L hsize hlin hcov hb4 v
    have hD30_lb : w1_d3_0_lb ≤ D30_W1.card := by
      have hR0_sub : R0 ⊆ D30_W1 := fun u hu =>
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ u, hR_W1 u (mem_filter.mp hu).1⟩, (mem_filter.mp hu).2⟩
      by_cases h0 : W0 = 0 ∧ is_s1 = true ∧ d3v = 0
      · have hs1_in : s1 ∈ D30_W1 := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ s1, (hW0_0_spec h0.1).1⟩,
          (of_decide_eq_true h0.2.1) ▸ h0.2.2⟩
        have hs1_notR0 : s1 ∉ R0 := fun h => hs1_notR (mem_filter.mp h).1
        have hsub : insert s1 R0 ⊆ D30_W1 := insert_subset hs1_in hR0_sub
        have hle := card_le_card hsub; rw [card_insert_of_notMem hs1_notR0] at hle
        simp only [w1_d3_0_lb, h0, and_self, ↓reduceIte]; omega
      · have hle := card_le_card hR0_sub
        simp only [w1_d3_0_lb, h0, ↓reduceIte, add_zero]; exact hle
    have hcap_sh : (D30_W1 ∩ bv).card ≤ sh_w1 := by
      have hsub : D30_W1 ∩ bv ⊆ (bv.filter fun u => (L.filter fun a => a.card = 4 ∧ u ∈ a).card = 1).erase v := fun u hu => by
        obtain ⟨huD, hubv⟩ := mem_inter.mp hu
        have hne : u ≠ v := fun h => by have := (mem_filter.mp huD).2; rw [h] at this; omega
        exact mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hubv, (mem_filter.mp (mem_filter.mp huD).1).2⟩⟩
      have hle := card_le_card hsub
      have hv_in : v ∈ bv.filter fun u => (L.filter fun a => a.card = 4 ∧ u ∈ a).card = 1 := mem_filter.mpr ⟨hvbv, hvd4⟩
      rw [card_erase_of_mem hv_in] at hle
      by_cases hdp0 : dp_budget = 0
      · have hle1 := w1_per_4block_le_1_of_dp0 L hsize hlin hcov hb4 hn4 (by change 3 * W0 + W1 = 6; omega) bv hbvL hbv4
        simp only [sh_w1, hdp0, ↓reduceIte]; clear * - hle hle1; omega
      · by_cases hdp2 : dp_budget ≤ 2
        · have hle2 : (bv.filter fun u => (L.filter fun a => a.card = 4 ∧ u ∈ a).card = 1).card ≤ 2 := by
            convert w1_per_4block_le_2_of_dp_le_2 L hsize hlin hcov hb4 hn4 (by change 4 ≤ 3 * W0 + W1; omega) bv (mem_filter.mpr ⟨hbvL, hbv4⟩)
          simp only [sh_w1, hdp0, hdp2, ↓reduceIte]; clear * - hle hle2; omega
        · have hle4 : (bv.filter fun u => (L.filter fun a => a.card = 4 ∧ u ∈ a).card = 1).card ≤ 4 :=
            (card_le_card (filter_subset _ _)).trans (le_of_eq hbv4)
          simp only [sh_w1, hdp0, hdp2, ↓reduceIte]; clear * - hle hle4; omega
    have hOut_card : cnt_out_r2 ≤ Out.card := by
      have hdisj_o : Disjoint (if d3_u0_is0 then ({s1} : Finset (Fin 13)) else ∅) (D30_W1 \ bv) := by
        split_ifs with hu0
        · rw [Finset.disjoint_singleton_left]; intro hm
          have hW0_1 : W0 = 1 := by simp only [d3_u0_is0, Bool.and_eq_true, beq_iff_eq] at hu0; exact hu0.1
          have := (hW0_1_spec hW0_1).1
          have := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hm).1).1).2
          omega
        · exact Finset.disjoint_empty_left _
      have hcs_d := card_sdiff_add_card_inter D30_W1 bv
      have hcard_o : Out.card = (if d3_u0_is0 then 1 else 0) + (D30_W1 \ bv).card := by
        rw [card_union_of_disjoint hdisj_o]; congr 1; split_ifs <;> simp
      omega
    have hd2_ge' : Out.card ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card := by convert hd2_ge
    clear * - hd2_ge' hOut_card h12 hvd4; omega
  have hr2_ok : r2 = 0 ∨ cnt_out_r2 ≤ 5 := by
    by_cases h0 : r2 = 0
    · exact Or.inl h0
    · right; obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < R2.card)
      have h1 := hR2_d3_ub v hv; have h2 := (mem_filter.mp hv).2; omega
  have hW00_r0 : W0 = 0 → is_s1 = true → d3v = 1 → r0 = 0 := by
    intro hW00 his hd1
    by_contra hne
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < R0.card)
    have hle := (hW0_0_spec hW00).2 v (mem_filter.mp hv).1
    have hv0 := (mem_filter.mp hv).2
    have hvi_eq : v_i = s1 := of_decide_eq_true his
    rw [← hvi_eq] at hle; omega
  -- Split sum_d3_P = d3(s1) + ∑_{v ∈ R} d3(v), and ∑_{v ∈ R} d3(v) over R0, R1, R2!
  have hsum_P_split : sum_d3_P = (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card +
      ∑ v ∈ R, (L.filter fun b => b.card = 3 ∧ v ∈ b).card := by
    show ∑ v ∈ insert s1 R, _ = _; rw [sum_insert hs1_notR]
  have hR_part : R = R0 ∪ R1 ∪ R2 := by
    ext v; simp only [R0, R1, R2, mem_union, mem_filter]
    constructor
    · intro hv; by_cases h0 : (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0
      · exact Or.inl (Or.inl ⟨hv, h0⟩)
      · by_cases h1 : (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 1
        · exact Or.inl (Or.inr ⟨hv, h1⟩)
        · exact Or.inr ⟨hv, by omega⟩
    · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
  have hd01 : Disjoint R0 R1 := Finset.disjoint_left.mpr fun v h0 h1 => by have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  have hd02 : Disjoint R0 R2 := Finset.disjoint_left.mpr fun v h0 h2 => by have := (mem_filter.mp h0).2; have := (mem_filter.mp h2).2; omega
  have hd12 : Disjoint R1 R2 := Finset.disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsum_R_lb : r1 + 2 * r2 ≤ ∑ v ∈ R, (L.filter fun b => b.card = 3 ∧ v ∈ b).card := by
    rw [hR_part, sum_union (disjoint_union_left.mpr ⟨hd02, hd12⟩), sum_union hd01]
    have hs1 : ∑ v ∈ R1, (L.filter fun b => b.card = 3 ∧ v ∈ b).card = r1 := by
      rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, mul_one]
    have hs2 : 2 * r2 ≤ ∑ v ∈ R2, (L.filter fun b => b.card = 3 ∧ v ∈ b).card := by
      calc 2 * r2 = ∑ _v ∈ R2, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ R2, (L.filter fun b => b.card = 3 ∧ v ∈ b).card := sum_le_sum fun v hv => (mem_filter.mp hv).2
    omega
  have hsum_R_ub : ∑ v ∈ R, (L.filter fun b => b.card = 3 ∧ v ∈ b).card ≤ r1 + max_d3_r2 * r2 := by
    rw [hR_part, sum_union (disjoint_union_left.mpr ⟨hd02, hd12⟩), sum_union hd01]
    have hs0 : ∑ v ∈ R0, (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0 :=
      sum_eq_zero fun v hv => (mem_filter.mp hv).2
    have hs1 : ∑ v ∈ R1, (L.filter fun b => b.card = 3 ∧ v ∈ b).card = r1 := by
      rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, mul_one]
    have hs2 : ∑ v ∈ R2, (L.filter fun b => b.card = 3 ∧ v ∈ b).card ≤ max_d3_r2 * r2 := by
      calc ∑ v ∈ R2, (L.filter fun b => b.card = 3 ∧ v ∈ b).card
          ≤ ∑ _v ∈ R2, max_d3_r2 := sum_le_sum fun v hv => by have := hR2_d3_ub v hv; omega
        _ = max_d3_r2 * r2 := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have hs1_le_max : W0 = 0 → !is_s1 → (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card ≤ s1_d3_max := by
    intro hW00 hns
    have hviR : v_i ∈ R := by
      rcases mem_insert.mp hv_P with rfl | hR
      · simp [is_s1] at hns
      · exact hR
    have hle_vi := (hW0_0_spec hW00).2 v_i hviR
    have h12 := deg_eq_12_std L hsize hlin hcov hb4 s1
    have hd4s1 := (hW0_0_spec hW00).1
    have hle4 : (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card ≤ 4 := by omega
    by_cases hr0p : 1 ≤ r0
    · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < R0.card)
      have := (hW0_0_spec hW00).2 x (mem_filter.mp hx).1; have := (mem_filter.mp hx).2
      simp only [s1_d3_max, hr0p, ↓reduceIte]; omega
    · by_cases hr1p : 1 ≤ r1
      · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < R1.card)
        have := (hW0_0_spec hW00).2 x (mem_filter.mp hx).1; have := (mem_filter.mp hx).2
        simp only [s1_d3_max, hr0p, hr1p, ↓reduceIte]; omega
      · simp only [s1_d3_max, hr0p, hr1p, ↓reduceIte]; omega
  -- Bound t2 + 3*t3 ≤ ch2 p_pos!
  have ht23_ppos : t2 + 3 * t3 ≤ ch2 p_pos := by
    have hPpos_le12 : (P_all.filter fun v => 1 ≤ (L.filter fun b => b.card = 3 ∧ v ∈ b).card).card ≤ 12 := by
      have hle := (card_le_card (filter_subset (fun v => 1 ≤ (L.filter fun b => b.card = 3 ∧ v ∈ b).card) P_all)).trans (le_of_eq hP_card); omega
    have hr12_le : r1 + r2 ≤ R.card := by
      rw [← card_union_of_disjoint hd12]; exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have hR_le6 : R.card ≤ 6 := by
      have hc := card_insert_of_notMem hs1_notR; change P_all.card = R.card + 1 at hc; omega
    have hppos_le12 : p_pos ≤ 12 := by dsimp only [p_pos]; split_ifs <;> omega
    rw [choose_two_eq_ch2 _ hPpos_le12] at ht23
    have hPpos_le : (P_all.filter fun v => 1 ≤ (L.filter fun b => b.card = 3 ∧ v ∈ b).card).card ≤ p_pos := by
      have hsub : P_all.filter (fun v => 1 ≤ (L.filter fun b => b.card = 3 ∧ v ∈ b).card) ⊆
          (if 1 ≤ (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card then ({s1} : Finset (Fin 13)) else ∅) ∪ (R1 ∪ R2) := by
        intro v hv
        obtain ⟨hvP, hvd3⟩ := mem_filter.mp hv
        rcases mem_insert.mp hvP with rfl | hvR
        · exact mem_union_left _ (by simp [hvd3])
        · by_cases h1 : (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 1
          · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hvR, h1⟩))
          · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hvR, by omega⟩))
      have hle := card_le_card hsub
      have hle' := hle.trans (card_union_le _ _)
      rw [card_union_of_disjoint hd12] at hle'
      have hs1_c : (if 1 ≤ (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card then ({s1} : Finset (Fin 13)) else ∅).card =
          if 1 ≤ (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card then 1 else 0 := by split_ifs <;> simp
      rw [hs1_c] at hle'
      have hflag : (if 1 ≤ (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card then 1 else 0) + r1 + r2 ≤ p_pos := by
        by_cases h1 : W0 = 1 ∧ !is_s1
        · have hp_eq : p_pos = (if 1 ≤ u0c then 1 else 0) + r1 + r2 := if_pos h1
          have hu0c_eq : u0c = min 3 (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card := if_pos h1
          rw [hp_eq]; split_ifs <;> omega
        · by_cases h2 : is_s1 = true
          · have hp_eq : p_pos = (if 1 ≤ d3v then 1 else 0) + r1 + r2 := by dsimp only [p_pos]; rw [if_neg h1, if_pos h2]
            have heq : v_i = s1 := of_decide_eq_true h2
            rw [hp_eq]; change (if 1 ≤ (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card then 1 else 0) + r1 + r2 ≤
              (if 1 ≤ (L.filter fun b => b.card = 3 ∧ v_i ∈ b).card then 1 else 0) + r1 + r2
            rw [heq]
          · have hns : (!is_s1) = true := by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr h2
            have hW00 : W0 = 0 := by
              by_contra hne0; exact h1 ⟨by omega, hns⟩
            have hle_m := hs1_le_max hW00 hns
            have hp_eq : p_pos = (if 1 ≤ s1_d3_max then 1 else 0) + r1 + r2 := by dsimp only [p_pos]; rw [if_neg h1, if_neg h2]
            rw [hp_eq]; split_ifs <;> omega
      omega
    have hmono : ∀ a b : ℕ, a ≤ b → b ≤ 12 → ch2 a ≤ ch2 b := fun a b hab hb12 => by
      rw [← choose_two_eq_ch2 a (hab.trans hb12), ← choose_two_eq_ch2 b hb12]; exact Nat.choose_le_choose 2 hab
    exact ht23.trans (hmono _ _ hPpos_le hppos_le12)
  refine ⟨hmag_le6, hT_bounds.1, hT_bounds.2, ht_sum, hd3_sum, ht01, hrow7, hr2_ok, hW00_r0, ht23_ppos, ?_, ?_, ?_⟩
  · intro h1
    have hd3u0_eq : d3_u0 = (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card := if_pos h1
    have hu0c_eq : u0c = min 3 (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card := if_pos h1
    have hs1_le6 : (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card ≤ 6 := by
      have h12 := deg_eq_12_std L hsize hlin hcov hb4 s1; have hd4 := (hW0_1_spec h1.1).1
      clear * - h12 hd4; omega
    have ht0s1 : (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card + t0 ≤ T.card := ht0_v s1 (mem_insert_self s1 R)
    clear * - hd3u0_eq hu0c_eq hs1_le6 ht0s1 hsum_P_split hsum_R_lb hsum_R_ub
    refine ⟨fun hle2 => by omega, fun hge3 => by omega, by omega, by omega, by omega⟩
  · intro his
    have hvi_eq : v_i = s1 := of_decide_eq_true his
    have hd3u0_0 : d3_u0 = 0 := if_neg (fun h => by simp [his] at h)
    have ht0vi : d3v + t0 ≤ T.card := ht0_v v_i hv_P
    rw [← hvi_eq] at hsum_P_split
    change sum_d3_P = d3v + ∑ v ∈ R, (L.filter fun b => b.card = 3 ∧ v ∈ b).card at hsum_P_split
    clear * - hd3u0_0 ht0vi hsum_P_split hsum_R_lb hsum_R_ub
    exact ⟨hd3u0_0, by omega, by omega, by omega⟩
  · intro h0
    have hd3u0_0 : d3_u0 = 0 := if_neg (fun h => by omega)
    have hle_m := hs1_le_max h0.1 h0.2
    clear * - hd3u0_0 hle_m hsum_P_split hsum_R_lb hsum_R_ub
    exact ⟨hd3u0_0, by omega, by omega⟩

set_option maxHeartbeats 800000 in
/-- Summed `N2pp` lower bounds on `sk4/sk3`, `d4v = 1` upper bounds on `sk4`, and pair-counting upper bounds on `spr`! -/
lemma pair_count_N2pp_bounds (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (E_bad : Finset Block13)
    (hEb_spec : ∀ e ∈ E_bad, e ∈ L ∧ e.card = 2 ∧
      (∀ u ∈ e, (L.filter fun b => b.card = 4 ∧ u ∈ b).card = 1 ∧ (L.filter fun b => b.card = 3 ∧ u ∈ b).card ≤ 1))
    (v_i u0 : Fin 13)
    (drop_u0 : Bool)
    (hdrop_spec : drop_u0 = true → u0 ≠ v_i ∧ (L.filter fun b => b.card = 4 ∧ u0 ∈ b).card = 0 ∧
      (L.filter fun b => b.card = 3 ∧ v_i ∈ b).card = 0)
    (C_reach : Finset (Fin 7))
    (hCr_no_vi : ∀ c ∈ C_reach, v_i ∉ colorU c3 c) :
    let N2v := Finset.univ.filter fun u : Fin 13 => ({v_i, u} : Block13) ∈ L.filter fun e => e.card = 2
    let N_eb := Finset.univ.filter fun u : Fin 13 => ({v_i, u} : Block13) ∈ E_bad
    let N2p := N2v \ N_eb
    let N2pp := if drop_u0 then N2p.erase u0 else N2p
    let d4v := (L.filter fun b => b.card = 4 ∧ v_i ∈ b).card
    let d3v := (L.filter fun b => b.card = 3 ∧ v_i ∈ b).card
    let n3 := (L.filter fun b => b.card = 3).card
    let d3_u0 := (L.filter fun b => b.card = 3 ∧ u0 ∈ b).card
    let debv := (E_bad.filter fun e => v_i ∈ e).card
    let eb_d3_sum := ((E_bad.filter fun e => v_i ∈ e).filter fun e => ∃ y ∈ e, (L.filter fun b => b.card = 3 ∧ y ∈ b).card = 1).card
    let B4c := fun c => (colorBc c3 c).filter fun X => X.1.card = 4
    let B3c := fun c => (colorBc c3 c).filter fun X => X.1.card = 3
    let sc4 := ∑ c ∈ C_reach, (B4c c).card
    let sc3 := ∑ c ∈ C_reach, (B3c c).card
    let sk4 := ∑ c ∈ C_reach, ∑ X ∈ B4c c, (X.1 ∩ N2pp).card
    let sk3 := ∑ c ∈ C_reach, ∑ X ∈ B3c c, (X.1 ∩ N2pp).card
    let spr := ∑ c ∈ C_reach, ∑ X ∈ colorBc c3 c, (X.1 ∩ N2pp).card.choose 2
    let su0h := ∑ c ∈ C_reach, if drop_u0 = true ∧ u0 ∈ colorU c3 c then 1 else 0
    let sdpc_p := ∑ c ∈ C_reach, if (B4c c).card = 2 then 1 else 0
    let r4p := ch2 (4 - d4v - d3v)
    let r3p := ch2 (3 - d4v - d3v)
    let l4 := 3 - d4v - d3v
    let l3 := 2 - d4v - d3v
    (4 - d4v - d3v) * sc4 ≤ sk4 + debv ∧
    (3 - d4v - d3v) * sc3 ≤ sk3 + su0h + eb_d3_sum ∧
    (∀ bv, bv ∈ L → bv.card = 4 → v_i ∈ bv → d4v = 1 →
      let sdpc_b := ∑ c ∈ C_reach, if ∃ X ∈ B4c c, Disjoint X.1 bv then 1 else 0
      let W0 := (Finset.univ.filter fun u : Fin 13 => (L.filter fun b => b.card = 4 ∧ u ∈ b).card = 0).card
      let W1 := (Finset.univ.filter fun u : Fin 13 => (L.filter fun b => b.card = 4 ∧ u ∈ b).card = 1).card
      sk4 + sdpc_p ≤ 4 * sc4 ∧
      sk4 ≤ 3 * sc4 + sdpc_b ∧
      sk4 + sdpc_p + debv + 3 * W0 + W1 ≤ 21 ∧
      sk4 + (3 - d3v) * (5 - sc4) + sdpc_p + 3 * W0 + W1 ≤ 21) ∧
    spr ≤ ch2 N2pp.card ∧
    spr + (6 - d4v - sc4) * r4p ≤ ch2 N2pp.card + l4 * debv ∧
    spr + (n3 - d3v - sc3) * r3p ≤ ch2 N2pp.card + l3 * (eb_d3_sum + if drop_u0 then d3_u0 - su0h else 0) ∧
    spr + (6 - d4v - sc4) * r4p + (n3 - d3v - sc3) * r3p ≤
      ch2 N2pp.card + l4 * debv + l3 * (eb_d3_sum + if drop_u0 then d3_u0 - su0h else 0) := by
  intro N2v N_eb N2p N2pp d4v d3v n3 d3_u0 debv eb_d3_sum B4c B3c sc4 sc3 sk4 sk3 spr su0h sdpc_p r4p r3p l4 l3
  -- Basic facts about N_eb!
  have hNeb_card : N_eb.card = debv := by
    refine Finset.card_bij (fun u _ => ({v_i, u} : Block13)) ?_ ?_ ?_
    · intro u hu; exact mem_filter.mpr ⟨(mem_filter.mp hu).2, mem_insert_self _ _⟩
    · intro u1 hu1 u2 hu2 heq
      have h2 := (hEb_spec {v_i, u1} (mem_filter.mp hu1).2).2.1
      have hne1 : v_i ≠ u1 := fun h => by rw [h, pair_eq_singleton, card_singleton] at h2; omega
      have hm : u1 ∈ ({v_i, u2} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exact absurd h.symm hne1; exact h
    · intro e he; obtain ⟨heE, hve⟩ := mem_filter.mp he
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hEb_spec e heE).2.1
      simp only [mem_insert, mem_singleton] at hve
      rcases hve with rfl | rfl
      · exact ⟨b, mem_filter.mpr ⟨mem_univ b, heE⟩, rfl⟩
      · exact ⟨a, mem_filter.mpr ⟨mem_univ a, pair_comm v_i a ▸ heE⟩, pair_comm _ _⟩
  have hNeb_W1 : ∀ z ∈ N_eb, (L.filter fun b => b.card = 4 ∧ z ∈ b).card = 1 ∧ (L.filter fun b => b.card = 3 ∧ z ∈ b).card ≤ 1 :=
    fun z hz => (hEb_spec {v_i, z} (mem_filter.mp hz).2).2.2 z (by simp)
  have hNeb_d3_le : (N_eb.filter fun z => (L.filter fun b => b.card = 3 ∧ z ∈ b).card = 1).card ≤ eb_d3_sum := by
    refine Finset.card_le_card_of_injOn (fun z => ({v_i, z} : Block13)) ?_ ?_
    · intro z hz
      obtain ⟨hzN, hzd3⟩ := mem_filter.mp (Finset.mem_coe.mp hz)
      exact Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hzN).2, mem_insert_self _ _⟩,
        z, mem_insert_of_mem (mem_singleton_self z), hzd3⟩)
    · intro z1 hz1 z2 hz2 heq
      dsimp only at heq
      have h1 := (mem_filter.mp (Finset.mem_coe.mp hz1)).1
      have h2 := (hEb_spec {v_i, z1} (mem_filter.mp h1).2).2.1
      have hne1 : v_i ≠ z1 := fun h => by rw [h, pair_eq_singleton, card_singleton] at h2; omega
      have hm : z1 ∈ ({v_i, z2} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exact absurd h.symm hne1; exact h
  -- Define B4_in_C and B3_in_C as Finsets of Block13!
  let L4 := L.filter fun b => b.card = 4
  let T := L.filter fun b => b.card = 3
  let L4_noVi := L4.filter fun b => v_i ∉ b
  let T_noVi := T.filter fun b => v_i ∉ b
  let B4_in_C : Finset Block13 := C_reach.biUnion fun c => (B4c c).image Subtype.val
  let B3_in_C : Finset Block13 := C_reach.biUnion fun c => (B3c c).image Subtype.val
  have hB4_disj : (C_reach : Set (Fin 7)).PairwiseDisjoint (fun c => (B4c c).image Subtype.val) := by
    intro c1 _ c2 _ hne; show Disjoint _ _
    rw [Finset.disjoint_left]; intro b hb1 hb2
    obtain ⟨X1, hX1, rfl⟩ := mem_image.mp hb1; obtain ⟨X2, hX2, heq⟩ := mem_image.mp hb2
    exact hne ((mem_filter.mp (mem_filter.mp hX1).1).2.symm.trans ((Subtype.ext heq.symm : X1 = X2) ▸ (mem_filter.mp (mem_filter.mp hX2).1).2))
  have hB3_disj : (C_reach : Set (Fin 7)).PairwiseDisjoint (fun c => (B3c c).image Subtype.val) := by
    intro c1 _ c2 _ hne; show Disjoint _ _
    rw [Finset.disjoint_left]; intro b hb1 hb2
    obtain ⟨X1, hX1, rfl⟩ := mem_image.mp hb1; obtain ⟨X2, hX2, heq⟩ := mem_image.mp hb2
    exact hne ((mem_filter.mp (mem_filter.mp hX1).1).2.symm.trans ((Subtype.ext heq.symm : X1 = X2) ▸ (mem_filter.mp (mem_filter.mp hX2).1).2))
  have hB4_sub : B4_in_C ⊆ L4_noVi := fun b hb => by
    obtain ⟨c, hcC, hb'⟩ := mem_biUnion.mp hb; obtain ⟨X, hX, rfl⟩ := mem_image.mp hb'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp X.2).1, (mem_filter.mp hX).2⟩,
      fun hvi => hCr_no_vi c hcC (mem_biUnion.mpr ⟨X, (mem_filter.mp hX).1, hvi⟩)⟩
  have hB3_sub : B3_in_C ⊆ T_noVi := fun b hb => by
    obtain ⟨c, hcC, hb'⟩ := mem_biUnion.mp hb; obtain ⟨X, hX, rfl⟩ := mem_image.mp hb'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp X.2).1, (mem_filter.mp hX).2⟩,
      fun hvi => hCr_no_vi c hcC (mem_biUnion.mpr ⟨X, (mem_filter.mp hX).1, hvi⟩)⟩
  have hB4_card : B4_in_C.card = sc4 := by
    rw [card_biUnion hB4_disj]; exact sum_congr rfl fun c _ => card_image_of_injective _ Subtype.val_injective
  have hB3_card : B3_in_C.card = sc3 := by
    rw [card_biUnion hB3_disj]; exact sum_congr rfl fun c _ => card_image_of_injective _ Subtype.val_injective
  have hL4_noVi_card : L4_noVi.card = 6 - d4v := by
    have hd : Disjoint L4_noVi (L.filter fun b => b.card = 4 ∧ v_i ∈ b) :=
      Finset.disjoint_left.mpr fun b h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2.2
    have hu : L4_noVi ∪ (L.filter fun b => b.card = 4 ∧ v_i ∈ b) = L4 := by
      ext b; simp only [L4_noVi, L4, mem_union, mem_filter]
      exact ⟨fun h => h.elim (fun x => x.1) (fun x => ⟨x.1, x.2.1⟩),
        fun ⟨hL, h4⟩ => by by_cases hv : v_i ∈ b; exact Or.inr ⟨hL, h4, hv⟩; exact Or.inl ⟨⟨hL, h4⟩, hv⟩⟩
    have hc := card_union_of_disjoint hd; rw [hu, hn4] at hc; omega
  have hT_noVi_card : T_noVi.card = n3 - d3v := by
    have hd : Disjoint T_noVi (L.filter fun b => b.card = 3 ∧ v_i ∈ b) :=
      Finset.disjoint_left.mpr fun b h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2.2
    have hu : T_noVi ∪ (L.filter fun b => b.card = 3 ∧ v_i ∈ b) = T := by
      ext b; simp only [T_noVi, T, mem_union, mem_filter]
      exact ⟨fun h => h.elim (fun x => x.1) (fun x => ⟨x.1, x.2.1⟩),
        fun ⟨hL, h3⟩ => by by_cases hv : v_i ∈ b; exact Or.inr ⟨hL, h3, hv⟩; exact Or.inl ⟨⟨hL, h3⟩, hv⟩⟩
    have hc := card_union_of_disjoint hd; rw [hu] at hc; change n3 = T_noVi.card + d3v at hc; omega
  have hsk4_eq : sk4 = ∑ b ∈ B4_in_C, (b ∩ N2pp).card := by
    rw [sum_biUnion hB4_disj]; exact sum_congr rfl fun c _ => by rw [sum_image (fun _ _ _ _ h => Subtype.ext h)]
  have hsk3_eq : sk3 = ∑ b ∈ B3_in_C, (b ∩ N2pp).card := by
    rw [sum_biUnion hB3_disj]; exact sum_congr rfl fun c _ => by rw [sum_image (fun _ _ _ _ h => Subtype.ext h)]
  have hspr_eq : spr = (∑ b ∈ B4_in_C, (b ∩ N2pp).card.choose 2) + ∑ b ∈ B3_in_C, (b ∩ N2pp).card.choose 2 := by
    have hper : ∀ c ∈ C_reach, ∑ X ∈ colorBc c3 c, (X.1 ∩ N2pp).card.choose 2 =
        (∑ X ∈ B4c c, (X.1 ∩ N2pp).card.choose 2) + ∑ X ∈ B3c c, (X.1 ∩ N2pp).card.choose 2 := fun c _ => by
      have hd : Disjoint (B4c c) (B3c c) := Finset.disjoint_left.mpr fun X h4 h3 => by
        have := (mem_filter.mp h4).2; have := (mem_filter.mp h3).2; omega
      have hu : B4c c ∪ B3c c = colorBc c3 c := by
        ext X; simp only [B4c, B3c, mem_union, mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; have h3 := (mem_filter.mp X.2).2; have h4 := hb4 X.1 (mem_filter.mp X.2).1
          by_cases h4' : X.1.card = 4; exact Or.inl ⟨h, h4'⟩; exact Or.inr ⟨h, by omega⟩
      rw [← hu, sum_union hd]
    show ∑ c ∈ C_reach, _ = _
    rw [sum_congr rfl hper, sum_add_distrib, sum_biUnion hB4_disj, sum_biUnion hB3_disj]
    congr 1 <;> exact sum_congr rfl fun c _ => by rw [sum_image (fun _ _ _ _ h => Subtype.ext h)]
  -- Helper: ∑_{b ∈ F} |b ∩ N_eb| ≤ debv for any F ⊆ L4, and ≤ eb_d3_sum for any F ⊆ T!
  have hsum_L4_Neb : ∀ F ⊆ L4, ∑ b ∈ F, (b ∩ N_eb).card ≤ debv := fun F hF => by
    have hd : (F : Set Block13).PairwiseDisjoint (fun b => b ∩ N_eb) := fun b1 h1 b2 h2 hne => by
      show Disjoint _ _; rw [Finset.disjoint_left]; intro z hz1 hz2
      have hb1 := hF h1; have hb2 := hF h2
      have hd4 := (hNeb_W1 z (mem_inter.mp hz1).2).1
      exact hne (card_le_one.mp (show (L.filter fun a => a.card = 4 ∧ z ∈ a).card ≤ 1 by rw [hd4])
        _ (mem_filter.mpr ⟨(mem_filter.mp hb1).1, (mem_filter.mp hb1).2, (mem_inter.mp hz1).1⟩)
        _ (mem_filter.mpr ⟨(mem_filter.mp hb2).1, (mem_filter.mp hb2).2, (mem_inter.mp hz2).1⟩))
    rw [← card_biUnion hd, ← hNeb_card]
    exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)
  have hsum_T_Neb : ∀ F ⊆ T, ∑ b ∈ F, (b ∩ N_eb).card ≤ eb_d3_sum := fun F hF => by
    let Neb1 := N_eb.filter fun z => (L.filter fun a => a.card = 3 ∧ z ∈ a).card = 1
    have hd : (F : Set Block13).PairwiseDisjoint (fun b => b ∩ N_eb) := fun b1 h1 b2 h2 hne => by
      show Disjoint _ _; rw [Finset.disjoint_left]; intro z hz1 hz2
      have hb1 := hF h1; have hb2 := hF h2
      have hd3 := (hNeb_W1 z (mem_inter.mp hz1).2).2
      exact hne (card_le_one.mp hd3
        _ (mem_filter.mpr ⟨(mem_filter.mp hb1).1, (mem_filter.mp hb1).2, (mem_inter.mp hz1).1⟩)
        _ (mem_filter.mpr ⟨(mem_filter.mp hb2).1, (mem_filter.mp hb2).2, (mem_inter.mp hz2).1⟩))
    have hsub : F.biUnion (fun b => b ∩ N_eb) ⊆ Neb1 := biUnion_subset.mpr fun b hb z hz => by
      obtain ⟨hzb, hzN⟩ := mem_inter.mp hz
      have hd3le := (hNeb_W1 z hzN).2
      have hpos : 0 < (L.filter fun a => a.card = 3 ∧ z ∈ a).card :=
        card_pos.mpr ⟨b, mem_filter.mpr ⟨(mem_filter.mp (hF hb)).1, (mem_filter.mp (hF hb)).2, hzb⟩⟩
      exact mem_filter.mpr ⟨hzN, by omega⟩
    rw [← card_biUnion hd]; exact (card_le_card hsub).trans hNeb_d3_le
  -- Per-block N2pp intersection lower bounds!
  have hper_L4 : ∀ b ∈ L4_noVi, 4 - d4v - d3v ≤ (b ∩ N2pp).card + (b ∩ N_eb).card := fun b hb => by
    have hbL := (mem_filter.mp (mem_filter.mp hb).1).1
    have hb4c := (mem_filter.mp (mem_filter.mp hb).1).2
    have hvnb := (mem_filter.mp hb).2
    have hlb := block_inter_N2_lb L hsize hlin hcov hb4 v_i b hbL hvnb
    change b.card ≤ (b ∩ N2v).card + d4v + d3v at hlb
    have hsub : b ∩ N2v ⊆ (b ∩ N2pp) ∪ (b ∩ N_eb) := fun x hx => by
      obtain ⟨hxb, hxN2⟩ := mem_inter.mp hx
      by_cases hxeb : x ∈ N_eb
      · exact mem_union_right _ (mem_inter.mpr ⟨hxb, hxeb⟩)
      · refine mem_union_left _ (mem_inter.mpr ⟨hxb, ?_⟩)
        dsimp only [N2pp]; split_ifs with hd
        · refine mem_erase.mpr ⟨fun hxu0 => ?_, mem_sdiff.mpr ⟨hxN2, hxeb⟩⟩
          have hd4u0 := (hdrop_spec hd).2.1
          have : 0 < (L.filter fun a => a.card = 4 ∧ u0 ∈ a).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, hb4c, hxu0 ▸ hxb⟩⟩
          omega
        · exact mem_sdiff.mpr ⟨hxN2, hxeb⟩
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    omega
  have hper_T : ∀ b ∈ T_noVi, 3 - d4v - d3v ≤ (b ∩ N2pp).card + (b ∩ N_eb).card + (if drop_u0 = true ∧ u0 ∈ b then 1 else 0) := fun b hb => by
    have hbL := (mem_filter.mp (mem_filter.mp hb).1).1
    have hb3c := (mem_filter.mp (mem_filter.mp hb).1).2
    have hvnb := (mem_filter.mp hb).2
    have hlb := block_inter_N2_lb L hsize hlin hcov hb4 v_i b hbL hvnb
    change b.card ≤ (b ∩ N2v).card + d4v + d3v at hlb
    have hsub : b ∩ N2v ⊆ ((b ∩ N2pp) ∪ (b ∩ N_eb)) ∪ (if drop_u0 = true ∧ u0 ∈ b then {u0} else ∅) := fun x hx => by
      obtain ⟨hxb, hxN2⟩ := mem_inter.mp hx
      by_cases hxeb : x ∈ N_eb
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hxb, hxeb⟩))
      · by_cases hdu : drop_u0 = true ∧ x = u0
        · exact mem_union_right _ (by simp [hdu.1, hdu.2 ▸ hxb, hdu.2])
        · refine mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hxb, ?_⟩))
          dsimp only [N2pp]; split_ifs with hd
          · exact mem_erase.mpr ⟨fun h => hdu ⟨hd, h⟩, mem_sdiff.mpr ⟨hxN2, hxeb⟩⟩
          · exact mem_sdiff.mpr ⟨hxN2, hxeb⟩
    have hle := ((card_le_card hsub).trans (card_union_le _ _)).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have hite_c : (if drop_u0 = true ∧ u0 ∈ b then ({u0} : Finset (Fin 13)) else ∅).card =
        if drop_u0 = true ∧ u0 ∈ b then 1 else 0 := by split_ifs <;> simp
    rw [hite_c] at hle; omega
  -- Count of u0-hits in B3_in_C equals su0h!
  have hB3_u0_eq : ∑ b ∈ B3_in_C, (if drop_u0 = true ∧ u0 ∈ b then 1 else 0) = su0h := by
    rw [sum_biUnion hB3_disj]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_image fun _ _ _ _ h => Subtype.ext h]
    by_cases hd : drop_u0 = true
    · obtain ⟨_, hd4u0, _⟩ := hdrop_spec hd
      by_cases hu0U : u0 ∈ colorU c3 c
      · obtain ⟨X, hXc, hu0X⟩ := mem_biUnion.mp hu0U
        have hXL := (mem_filter.mp X.2).1; have hX3 := (mem_filter.mp X.2).2; have hX4 := hb4 X.1 hXL
        have hne4 : X.1.card ≠ 4 := fun h4 => by
          have : 0 < (L.filter fun a => a.card = 4 ∧ u0 ∈ a).card := card_pos.mpr ⟨X.1, mem_filter.mpr ⟨hXL, h4, hu0X⟩⟩
          omega
        have hXB3 : X ∈ B3c c := mem_filter.mpr ⟨hXc, by omega⟩
        have honly : ∀ Y ∈ B3c c, u0 ∈ Y.1 ↔ Y = X := fun Y hY => ⟨fun hu0Y => by
          by_contra hne
          exact hc3 Y X hne ⟨u0, mem_inter.mpr ⟨hu0Y, hu0X⟩⟩ ((mem_filter.mp (mem_filter.mp hY).1).2.trans (mem_filter.mp hXc).2.symm),
          fun h => h ▸ hu0X⟩
        have hsum_eq : ∑ Y ∈ B3c c, (if drop_u0 = true ∧ u0 ∈ Y.1 then 1 else 0) = 1 := by
          have hcg : ∑ Y ∈ B3c c, (if drop_u0 = true ∧ u0 ∈ Y.1 then 1 else 0) = ∑ Y ∈ B3c c, (if Y = X then 1 else 0) :=
            sum_congr rfl fun Y hY => by by_cases hYX : Y = X <;> simp [hd, honly Y hY, hYX, hu0X]
          rw [hcg, sum_ite_eq' (B3c c) X (fun _ => 1), if_pos hXB3]
        rw [hsum_eq]; simp [hd, hu0U]
      · have hsum_0 : ∑ Y ∈ B3c c, (if drop_u0 = true ∧ u0 ∈ Y.1 then 1 else 0) = 0 :=
          sum_eq_zero fun Y hY => by
            have hnot : u0 ∉ Y.1 := fun h => hu0U (mem_biUnion.mpr ⟨Y, (mem_filter.mp hY).1, h⟩)
            simp [hnot]
        simp [hsum_0, hu0U]
    · simp [hd]
  -- 1. Row 77: (4 - d4v - d3v) * sc4 ≤ sk4 + debv!
  have hrow77 : (4 - d4v - d3v) * sc4 ≤ sk4 + debv := by
    have hs := sum_le_sum fun b hb => hper_L4 b (hB4_sub hb)
    rw [sum_const, hB4_card, smul_eq_mul, mul_comm, sum_add_distrib, ← hsk4_eq] at hs
    have hneb := hsum_L4_Neb B4_in_C (hB4_sub.trans (filter_subset _ _))
    omega
  -- 2. Row 78: (3 - d4v - d3v) * sc3 ≤ sk3 + su0h + eb_d3_sum!
  have hrow78 : (3 - d4v - d3v) * sc3 ≤ sk3 + su0h + eb_d3_sum := by
    have hs := sum_le_sum fun b hb => hper_T b (hB3_sub hb)
    rw [sum_const, hB3_card, smul_eq_mul, mul_comm, sum_add_distrib, sum_add_distrib, ← hsk3_eq, hB3_u0_eq] at hs
    have hneb := hsum_T_Neb B3_in_C (hB3_sub.trans (filter_subset _ _))
    omega
  -- 3. d4v = 1 upper bounds on sk4 (rows 80-83)!
  have hd4_1_bounds : ∀ bv, bv ∈ L → bv.card = 4 → v_i ∈ bv → d4v = 1 →
      let sdpc_b := ∑ c ∈ C_reach, if ∃ X ∈ B4c c, Disjoint X.1 bv then 1 else 0
      let W0 := (Finset.univ.filter fun u : Fin 13 => (L.filter fun b => b.card = 4 ∧ u ∈ b).card = 0).card
      let W1 := (Finset.univ.filter fun u : Fin 13 => (L.filter fun b => b.card = 4 ∧ u ∈ b).card = 1).card
      sk4 + sdpc_p ≤ 4 * sc4 ∧
      sk4 ≤ 3 * sc4 + sdpc_b ∧
      sk4 + sdpc_p + debv + 3 * W0 + W1 ≤ 21 ∧
      sk4 + (3 - d3v) * (5 - sc4) + sdpc_p + 3 * W0 + W1 ≤ 21 := by
    intro bv hbvL hbv4 hvbv hd4v1 sdpc_b W0 W1
    have hN2pp_disj_bv : Disjoint N2pp bv := by
      rw [Finset.disjoint_left]; intro u hu hubv
      have huN2v : u ∈ N2v := by
        dsimp only [N2pp] at hu; split_ifs at hu
        · exact (mem_sdiff.mp (mem_erase.mp hu).2).1
        · exact (mem_sdiff.mp hu).1
      have hvu_L2 := (mem_filter.mp huN2v).2
      have hne : v_i ≠ u := fun h => by have := (mem_filter.mp hvu_L2).2; rw [h, pair_eq_singleton, card_singleton] at this; omega
      have hne_b : ({v_i, u} : Block13) ≠ bv := fun h => by have := (mem_filter.mp hvu_L2).2; rw [h, hbv4] at this; omega
      have h2 : 2 ≤ ({v_i, u} ∩ bv).card := by
        have hsub : ({v_i, u} : Block13) ⊆ {v_i, u} ∩ bv := subset_inter Subset.rfl fun x hx => by
          simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        exact card_pair hne ▸ card_le_card hsub
      have := hlin {v_i, u} (mem_filter.mp hvu_L2).1 bv hbvL hne_b; omega
    have hhit_le3 : ∀ X : ↑(L.filter fun b => 3 ≤ b.card), X.1.card = 4 → ¬ Disjoint X.1 bv → (X.1 ∩ N2pp).card ≤ 3 := by
      intro X hX4 hnd; rw [Finset.not_disjoint_iff] at hnd; obtain ⟨x, hxX, hxbv⟩ := hnd
      have hsub : X.1 ∩ N2pp ⊆ X.1.erase x := fun y hy =>
        mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hN2pp_disj_bv (mem_inter.mp hy).2 (h ▸ hxbv), (mem_inter.mp hy).1⟩
      have hle := card_le_card hsub; rw [card_erase_of_mem hxX, hX4] at hle; omega
    have hper80_81 : ∀ c ∈ C_reach,
        (∑ X ∈ B4c c, (X.1 ∩ N2pp).card) + (if (B4c c).card = 2 then 1 else 0) ≤ 4 * (B4c c).card ∧
        ∑ X ∈ B4c c, (X.1 ∩ N2pp).card ≤ 3 * (B4c c).card + (if ∃ X ∈ B4c c, Disjoint X.1 bv then 1 else 0) := by
      intro c hcC
      have hc4_le2 : (B4c c).card ≤ 2 := (color_class_basics L hb4 hno3 c3 hc3 c).2.2.2
      have hle4 : ∀ X ∈ B4c c, (X.1 ∩ N2pp).card ≤ 4 := fun X hX => (card_le_card inter_subset_left).trans (le_of_eq (mem_filter.mp hX).2)
      interval_cases hsz : (B4c c).card
      · have hem : B4c c = ∅ := card_eq_zero.mp hsz; simp [hem]
      · obtain ⟨X, hXeq⟩ := card_eq_one.mp hsz
        have hX_in : X ∈ B4c c := hXeq.symm ▸ mem_singleton_self X
        have hX4 : X.1.card = 4 := (mem_filter.mp hX_in).2
        rw [hXeq, sum_singleton]; simp only [mem_singleton, exists_eq_left, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, add_zero]
        by_cases hd : Disjoint X.1 bv
        · simp only [hd, ↓reduceIte]; have := hle4 X hX_in; omega
        · simp only [hd, ↓reduceIte, add_zero]; have := hhit_le3 X hX4 hd; omega
      · obtain ⟨X, Y, hXY, hXYeq⟩ := card_eq_two.mp hsz
        have hX_in : X ∈ B4c c := hXYeq ▸ mem_insert_self _ _
        have hY_in : Y ∈ B4c c := hXYeq ▸ mem_insert_of_mem (mem_singleton_self _)
        have hX4 := (mem_filter.mp hX_in).2; have hY4 := (mem_filter.mp hY_in).2
        have hdXY : Disjoint X.1 Y.1 := by
          rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hne
          exact hc3 X Y hXY (nonempty_iff_ne_empty.mpr hne)
            ((mem_filter.mp (mem_filter.mp hX_in).1).2.trans (mem_filter.mp (mem_filter.mp hY_in).1).2.symm)
        have hnot_both : ¬ (Disjoint X.1 bv ∧ Disjoint Y.1 bv) := fun ⟨hdX, hdY⟩ =>
          hno3 ⟨X.1, (mem_filter.mp X.2).1, Y.1, (mem_filter.mp Y.2).1, bv, hbvL, hX4, hY4, hbv4, hdXY, hdX, hdY⟩
        rw [hXYeq, sum_pair hXY]
        have hXle := hle4 X hX_in; have hYle := hle4 Y hY_in
        by_cases hdX : Disjoint X.1 bv
        · have hndY : ¬ Disjoint Y.1 bv := fun hdY => hnot_both ⟨hdX, hdY⟩
          have hY3 := hhit_le3 Y hY4 hndY
          have hex : ∃ Z ∈ ({X, Y} : Finset _), Disjoint Z.1 bv := ⟨X, mem_insert_self _ _, hdX⟩
          simp only [hex, ↓reduceIte]; omega
        · have hX3 := hhit_le3 X hX4 hdX
          by_cases hdY : Disjoint Y.1 bv
          · have hex : ∃ Z ∈ ({X, Y} : Finset _), Disjoint Z.1 bv := ⟨Y, mem_insert_of_mem (mem_singleton_self _), hdY⟩
            simp only [hex, ↓reduceIte]; omega
          · have hY3 := hhit_le3 Y hY4 hdY
            have hnex : ¬ ∃ Z ∈ ({X, Y} : Finset _), Disjoint Z.1 bv := by simp [hdX, hdY]
            simp only [hnex, ↓reduceIte, add_zero]; omega
    have h80 : sk4 + sdpc_p ≤ 4 * sc4 := by
      have hs := sum_le_sum fun c hc => (hper80_81 c hc).1
      rw [sum_add_distrib, ← mul_sum] at hs; exact hs
    have h81 : sk4 ≤ 3 * sc4 + sdpc_b := by
      have hs := sum_le_sum fun c hc => (hper80_81 c hc).2
      rw [sum_add_distrib, ← mul_sum] at hs; exact hs
    have hNeb_W1_bv : ∀ z ∈ N_eb, (L.filter fun b => b.card = 4 ∧ z ∈ b).card = 1 ∧ z ∉ bv := fun z hz => by
      refine ⟨(hNeb_W1 z hz).1, fun hzbv => ?_⟩
      have heE := (mem_filter.mp hz).2
      have heL := (hEb_spec {v_i, z} heE).1; have he2 := (hEb_spec {v_i, z} heE).2.1
      have hne : v_i ≠ z := fun h => by rw [h, pair_eq_singleton, card_singleton] at he2; omega
      have hne_b : ({v_i, z} : Block13) ≠ bv := fun h => by rw [h, hbv4] at he2; omega
      have h2 : 2 ≤ ({v_i, z} ∩ bv).card := by
        have hsub : ({v_i, z} : Block13) ⊆ {v_i, z} ∩ bv := subset_inter Subset.rfl fun x hx => by
          simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        exact card_pair hne ▸ card_le_card hsub
      have := hlin {v_i, z} heL bv hbvL hne_b; omega
    have hA_sub : N2pp ⊆ N2v \ N_eb := by
      dsimp only [N2pp]; split_ifs; exact erase_subset _ _; exact Subset.rfl
    have hA_eq_L4 : ∀ b ∈ (L.filter fun b => b.card = 4).erase bv, b ∩ (N2v \ N_eb) ⊆ N2pp := fun b hb x hx => by
      obtain ⟨hxb, hxN⟩ := mem_inter.mp hx
      dsimp only [N2pp]; split_ifs with hd
      · refine mem_erase.mpr ⟨fun hxu0 => ?_, hxN⟩
        have hd4u0 := (hdrop_spec hd).2.1
        have : 0 < (L.filter fun a => a.card = 4 ∧ u0 ∈ a).card :=
          card_pos.mpr ⟨b, mem_filter.mpr ⟨(mem_filter.mp (mem_erase.mp hb).2).1, (mem_filter.mp (mem_erase.mp hb).2).2, hxu0 ▸ hxb⟩⟩
        omega
      · exact hxN
    have hc_ne_bv : ∀ c ∈ C_reach, ∀ X : ↑(L.filter fun b => 3 ≤ b.card), c3 X = c → X.1 ≠ bv := fun c hcC X hXc hbv =>
      hCr_no_vi c hcC (mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨mem_attach _ _, hXc⟩, hbv.symm ▸ hvbv⟩)
    obtain ⟨h82, h83⟩ := sk4_upper_bounds L hsize hlin hcov hb4 hn4 c3 hc3 v_i bv hbvL hbv4 hvbv hd4v1
      N_eb hNeb_W1_bv N2pp hA_sub hA_eq_L4 C_reach hc_ne_bv
    rw [hNeb_card] at h82
    exact ⟨h80, h81, h82, h83⟩
  -- 4. Pair counting upper bounds on spr (rows 96-99)!
  have hN2pp_le12 : N2pp.card ≤ 12 := by
    have hvi_not : v_i ∉ N2pp := fun h => by
      have hN2 : v_i ∈ N2v := by
        dsimp only [N2pp] at h; split_ifs at h
        · exact (mem_sdiff.mp (mem_erase.mp h).2).1
        · exact (mem_sdiff.mp h).1
      have h2 := (mem_filter.mp (mem_filter.mp hN2).2).2
      rw [pair_eq_singleton, card_singleton] at h2; omega
    have hsub : N2pp ⊆ Finset.univ.erase v_i := fun x hx => mem_erase.mpr ⟨fun h => hvi_not (h ▸ hx), mem_univ x⟩
    have hle := card_le_card hsub; rw [card_erase_of_mem (mem_univ v_i), card_univ, Fintype.card_fin] at hle; exact hle
  have hpc := pair_count_on_subset L hlin N2pp
  rw [choose_two_eq_ch2 N2pp.card hN2pp_le12] at hpc
  change (∑ b ∈ L4, (b ∩ N2pp).card.choose 2) + ∑ b ∈ T, (b ∩ N2pp).card.choose 2 ≤ ch2 N2pp.card at hpc
  have hL4_split : ∑ b ∈ L4, (b ∩ N2pp).card.choose 2 ≥
      (∑ b ∈ B4_in_C, (b ∩ N2pp).card.choose 2) + ∑ b ∈ L4_noVi \ B4_in_C, (b ∩ N2pp).card.choose 2 := by
    have hsub : B4_in_C ∪ (L4_noVi \ B4_in_C) ⊆ L4 := by
      rw [union_sdiff_of_subset hB4_sub]; exact filter_subset _ _
    have hle := sum_le_sum_of_subset hsub (f := fun b => (b ∩ N2pp).card.choose 2)
    rw [sum_union disjoint_sdiff_self_right] at hle; exact hle
  have hT_split : ∑ b ∈ T, (b ∩ N2pp).card.choose 2 ≥
      (∑ b ∈ B3_in_C, (b ∩ N2pp).card.choose 2) + ∑ b ∈ T_noVi \ B3_in_C, (b ∩ N2pp).card.choose 2 := by
    have hsub : B3_in_C ∪ (T_noVi \ B3_in_C) ⊆ T := by
      rw [union_sdiff_of_subset hB3_sub]; exact filter_subset _ _
    have hle := sum_le_sum_of_subset hsub (f := fun b => (b ∩ N2pp).card.choose 2)
    rw [sum_union disjoint_sdiff_self_right] at hle; exact hle
  have hL4_rem_lb : (6 - d4v - sc4) * r4p ≤ (∑ b ∈ L4_noVi \ B4_in_C, (b ∩ N2pp).card.choose 2) + l4 * debv := by
    have hper : ∀ b ∈ L4_noVi \ B4_in_C, r4p ≤ (b ∩ N2pp).card.choose 2 + l4 * (b ∩ N_eb).card := fun b hb => by
      rw [show r4p = (4 - d4v - d3v).choose 2 from (choose_two_eq_ch2 (4 - d4v - d3v) (by omega)).symm,
        show l4 = 4 - d4v - d3v - 1 by omega]
      exact choose2_loss_bound (4 - d4v - d3v) (b ∩ N2pp).card (b ∩ N_eb).card (hper_L4 b (mem_sdiff.mp hb).1)
    have hs := sum_le_sum hper
    rw [sum_const, card_sdiff_of_subset hB4_sub, hL4_noVi_card, hB4_card, smul_eq_mul, sum_add_distrib, ← mul_sum] at hs
    have hneb := hsum_L4_Neb (L4_noVi \ B4_in_C) (sdiff_subset.trans (filter_subset _ _))
    have hmul : l4 * ∑ b ∈ L4_noVi \ B4_in_C, (b ∩ N_eb).card ≤ l4 * debv := Nat.mul_le_mul_left l4 hneb
    omega
  have hT_rem_u0 : ∑ b ∈ T_noVi \ B3_in_C, (if drop_u0 = true ∧ u0 ∈ b then 1 else 0) ≤
      if drop_u0 then d3_u0 - su0h else 0 := by
    by_cases hd : drop_u0 = true
    · simp only [hd, true_and, ↓reduceIte]
      have htot : ∑ b ∈ T_noVi, (if u0 ∈ b then 1 else 0) = d3_u0 := by
        rw [← card_filter]; congr 1; ext b; simp only [T_noVi, T, mem_filter]
        constructor
        · rintro ⟨⟨⟨hbL, hb3⟩, _⟩, hu0b⟩; exact ⟨hbL, hb3, hu0b⟩
        · rintro ⟨hbL, hb3, hu0b⟩
          refine ⟨⟨⟨hbL, hb3⟩, fun hvib => ?_⟩, hu0b⟩
          have hd3v0 := (hdrop_spec hd).2.2
          have : 0 < (L.filter fun a => a.card = 3 ∧ v_i ∈ a).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, hb3, hvib⟩⟩
          omega
      have hsplit := sum_sdiff hB3_sub (f := fun b => if u0 ∈ b then 1 else 0)
      have hB3_u0' : ∑ b ∈ B3_in_C, (if u0 ∈ b then 1 else 0) = su0h := by
        rw [← hB3_u0_eq]; exact sum_congr rfl fun b _ => by simp [hd]
      omega
    · simp [hd]
  have hT_rem_lb : (n3 - d3v - sc3) * r3p ≤
      (∑ b ∈ T_noVi \ B3_in_C, (b ∩ N2pp).card.choose 2) + l3 * (eb_d3_sum + if drop_u0 then d3_u0 - su0h else 0) := by
    have hper : ∀ b ∈ T_noVi \ B3_in_C,
        r3p ≤ (b ∩ N2pp).card.choose 2 + l3 * ((b ∩ N_eb).card + if drop_u0 = true ∧ u0 ∈ b then 1 else 0) := fun b hb => by
      rw [show r3p = (3 - d4v - d3v).choose 2 from (choose_two_eq_ch2 (3 - d4v - d3v) (by omega)).symm,
        show l3 = 3 - d4v - d3v - 1 by omega]
      exact choose2_loss_bound (3 - d4v - d3v) (b ∩ N2pp).card
        ((b ∩ N_eb).card + if drop_u0 = true ∧ u0 ∈ b then 1 else 0) (by have := hper_T b (mem_sdiff.mp hb).1; omega)
    have hs := sum_le_sum hper
    rw [sum_const, card_sdiff_of_subset hB3_sub, hT_noVi_card, hB3_card, smul_eq_mul,
      sum_add_distrib, ← mul_sum, sum_add_distrib] at hs
    have hneb := hsum_T_Neb (T_noVi \ B3_in_C) (sdiff_subset.trans (filter_subset _ _))
    have hmul : l3 * ((∑ b ∈ T_noVi \ B3_in_C, (b ∩ N_eb).card) +
        ∑ b ∈ T_noVi \ B3_in_C, (if drop_u0 = true ∧ u0 ∈ b then 1 else 0)) ≤
        l3 * (eb_d3_sum + if drop_u0 then d3_u0 - su0h else 0) :=
      Nat.mul_le_mul_left l3 (Nat.add_le_add hneb hT_rem_u0)
    omega
  have h96 : spr ≤ ch2 N2pp.card := by
    clear * - hspr_eq hL4_split hT_split hpc; omega
  have h97 : spr + (6 - d4v - sc4) * r4p ≤ ch2 N2pp.card + l4 * debv := by
    clear * - hspr_eq hL4_split hT_split hpc hL4_rem_lb; omega
  have h98 : spr + (n3 - d3v - sc3) * r3p ≤ ch2 N2pp.card + l3 * (eb_d3_sum + if drop_u0 then d3_u0 - su0h else 0) := by
    clear * - hspr_eq hL4_split hT_split hpc hT_rem_lb; omega
  have h99 : spr + (6 - d4v - sc4) * r4p + (n3 - d3v - sc3) * r3p ≤
      ch2 N2pp.card + l4 * debv + l3 * (eb_d3_sum + if drop_u0 then d3_u0 - su0h else 0) := by
    clear * - hspr_eq hL4_split hT_split hpc hL4_rem_lb hT_rem_lb; omega
  exact ⟨hrow77, hrow78, hd4_1_bounds, h96, h97, h98, h99⟩
end

section
open Finset E19H43Core
open scoped Classical

set_option maxHeartbeats 1600000 in
/-- All `Q_6`, `Q_cov6`, `Q_oth6`, `q_r1_cov`, `q_r1_oth`, `smc`, `smo`, `eb_qcov`, `u0_feas` bounds! -/
lemma q6_and_ebqcov_bounds (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N_base : Fin 7 → Finset Block13)
    (R : Finset (Fin 13))
    (hR_W1 : ∀ v ∈ R, (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1)
    (hR_le5 : R.card ≤ 5)
    (hNb_eq : Finset.univ.biUnion N_base =
      (L.filter fun e => e.card = 2).filter fun e =>
        e ⊆ R ∧ (∀ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card ≤ 1) ∧
          (∃ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 0))
    (s1 v_i : Fin 13)
    (hs1_notR : s1 ∉ R)
    (hvi_mem : v_i = s1 ∨ v_i ∈ R)
    (hvi_Pact : 7 ≤ remN L N_base v_i)
    (W0 : ℕ) (hW0_le1 : W0 ≤ 1)
    (hR5_W0 : R.card = 5 → W0 = 0)
    (hW0_1_s1 : W0 = 1 → (L.filter fun b => b.card = 4 ∧ s1 ∈ b).card = 0)
    (Q : Finset (Fin 13))
    (hvi_notQ : v_i ∉ Q)
    (hQ_sub_Pact : ∀ x ∈ Q, 7 ≤ remN L N_base x)
    (hQ_mem : ∀ x ∈ Q, (W0 = 1 ∧ v_i ≠ s1 ∧ x = s1) ∨ x ∈ R)
    (hQ_W1_is_s1 : W0 = 1 → v_i = s1 → Q = ∅)
    (hQ_R_ord : v_i ≠ s1 → ∀ x ∈ Q ∩ R, remN L N_base x ≤ remN L N_base v_i)
    (N : Fin 7 → Finset Block13)
    (hV : ValidOn L c3 N_base Q N)
    (C_reach av : Finset (Fin 7))
    (hCr_sub : C_reach ⊆ av)
    (hCr_pos : 1 ≤ C_reach.card)
    (hav_spec : ∀ c ∈ av, v_i ∉ colorU c3 c ∧ ∀ e ∈ N_base c, v_i ∉ e)
    (A_cov : Finset (Fin 13))
    (hAc_def : A_cov = Finset.univ.filter fun w => ∃ c' ∈ av \ C_reach, ({v_i, w} : Block13) ∈ N c')
    (hAc_card : A_cov.card = (av \ C_reach).card)
    (hAc_no_eb : ∀ w ∈ A_cov, ({v_i, w} : Block13) ∉ Finset.univ.biUnion N_base)
    (hblock_c : ∀ c ∈ C_reach, ∀ z ∈ A_cov, z ∈ colorU c3 c ∨ ∃ e ∈ (N c).filter (fun f => v_i ∉ f), z ∈ e)
    (u0c modeB : ℕ)
    (hu0c_def : u0c = if W0 = 1 ∧ v_i ≠ s1 then min 3 (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card else 0)
    (hu0_in_Q6_le1 : W0 = 1 → v_i ≠ s1 → u0c ≤ 1 → s1 ∈ Q ∧ remN L N s1 = 6)
    (hlemB_0 : W0 = 1 → v_i ≠ s1 → (L.filter fun b => b.card = 3 ∧ v_i ∈ b).card = 0 → u0c ≤ 1 → modeB = 0 →
      ∃ c0 : Fin 7, c0 ∉ C_reach ∧ v_i ∈ colorU c3 c0 ∧ ∃ e ∈ N c0, s1 ∈ e)
    (hlemB_1 : W0 = 1 → v_i ≠ s1 → (L.filter fun b => b.card = 3 ∧ v_i ∈ b).card = 0 → u0c ≤ 1 → modeB = 1 →
      ∃ c0 : Fin 7, c0 ∉ C_reach ∧ s1 ∈ colorU c3 c0)
    (hR0_le3_of_le4 : (R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0).card +
        (R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 1).card ≤ 4 →
      ∀ x ∈ R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0,
        ((Finset.univ.biUnion N_base).filter fun e => x ∈ e).card ≤ 3)
    (hR_eq5 : (R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0).card +
        (R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 1).card = 5 →
      1 ≤ (R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0).card →
      (∀ x ∈ R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0,
        ((Finset.univ.biUnion N_base).filter fun e => x ∈ e).card = 4) ∧
      (∀ y ∈ R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 1,
        1 ≤ ((Finset.univ.biUnion N_base).filter fun e => y ∈ e).card)) :
    let is_s1 : Bool := decide (v_i = s1)
    let E_bad := Finset.univ.biUnion N_base
    let deg_eb := fun x : Fin 13 => (E_bad.filter fun e => x ∈ e).card
    let R0 := R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0
    let R1 := R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 1
    let r0 := R0.card
    let r1 := R1.card
    let d3v := (L.filter fun b => b.card = 3 ∧ v_i ∈ b).card
    let debv := deg_eb v_i
    let sum_deb_r0 := ∑ v ∈ R0, deg_eb v
    let s := C_reach.card
    let q := (av \ C_reach).card
    let Q_6 := Q.filter fun x => remN L N x = 6
    let Q_cov6 := Q_6 ∩ A_cov
    let Q_oth6 := Q_6 \ A_cov
    let q_r1_cov := (Q_cov6 ∩ R1).card
    let q_r1_oth := (Q_oth6 ∩ R1).card
    let u0q := if W0 = 1 ∧ !is_s1 ∧ u0c ≤ 2 ∧ s1 ∈ Q_cov6 then 1 else 0
    let N_nonBase := fun c => ((N c).filter fun f => v_i ∉ f) \ N_base c
    let smc := ∑ c ∈ C_reach, (Q_cov6.filter fun x => ∃ e ∈ N_nonBase c, x ∈ e).card
    let smo := ∑ c ∈ C_reach, (Q_oth6.filter fun x => ∃ e ∈ N_nonBase c, x ∈ e).card
    let seb := ∑ c ∈ C_reach, (N c ∩ N_base c).card
    let eb_qcov := ∑ c ∈ C_reach, ((Q_cov6 ∩ R0).filter fun x => ∃ e ∈ N_base c, x ∈ e).card
    let has_lemB : Bool := W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1
    let r_unadj := if is_s1 then R.card else R.card - 1 - debv
    let r0_rem := r0 - (if !is_s1 && d3v == 0 then 1 else 0)
    let r1_rem := r1 - (if !is_s1 && d3v == 1 then 1 else 0)
    let debv_in_r0 := if !is_s1 && d3v == 0 then debv else 0
    let ndv := remN L N_base v_i - 6
    let u0_in_Q6_lb := if W0 = 1 ∧ !is_s1 ∧ u0c ≤ 1 then 1 else u0q
    let u0_in_Q6_ub := if W0 = 1 ∧ !is_s1 ∧ u0c ≤ 2 then 1 else 0
    let u0_nd_eff := if u0_in_Q6_ub = 1 then (6 - 2 * u0c) - (if has_lemB && modeB == 0 then 1 else 0) else 0
    let u0_deg_eff := if u0_in_Q6_ub = 1 then u0c - (if has_lemB && modeB == 1 then 1 else 0) else 0
    let u0_cc := if u0q = 1 then min s (u0_nd_eff - 1) else 0
    let u0_co := if u0_in_Q6_ub = 1 ∧ u0q = 0 then min s u0_nd_eff else 0
    let u0_mc := if u0q = 1 then s - u0_deg_eff else 0
    let c_r0_cov := if is_s1 then 2 else min 2 (ndv - 1)
    let c_r0_oth := if is_s1 then 3 else min 3 ndv
    let min_cov := if W0 = 1 ∧ is_s1 then 0 else u0q * u0_mc + (Q_cov6.card - q_r1_cov - u0q) * (s - 1) + q_r1_cov * (s - 2)
    Q_6.card = Q_cov6.card + Q_oth6.card ∧
    Q_cov6.card ≤ q ∧
    (u0q = 0 ∨ 1 ≤ q) ∧
    (W0 = 1 ∧ !is_s1 ∧ u0c ≤ 2 ∧ u0q = 1 → s ≤ u0_deg_eff + (u0_nd_eff - 1)) ∧
    min_cov ≤ smc + eb_qcov ∧
    eb_qcov ≤ 2 * seb ∧
    eb_qcov + debv_in_r0 ≤ sum_deb_r0 ∧
    eb_qcov + s * (q_r1_cov + u0q) ≤ s * Q_cov6.card ∧
    smc ≤ s * Q_cov6.card ∧
    smo ≤ s * Q_oth6.card ∧
    (∀ x ∈ Q_6 ∩ R1, deg_eb x = 0) ∧
    (W0 = 1 ∧ is_s1 → Q_6.card = 0 ∧ q_r1_cov = 0 ∧ q_r1_oth = 0 ∧ smc = 0 ∧ min_cov = 0 ∧ smo = 0) ∧
    (¬ (W0 = 1 ∧ is_s1) →
      u0q ≤ Q_cov6.card ∧
      Q_cov6.card ≤ r_unadj + u0q ∧
      u0_in_Q6_lb - u0q ≤ Q_oth6.card ∧
      q_r1_cov + u0q ≤ Q_cov6.card ∧
      q_r1_oth + (u0_in_Q6_lb - u0q) ≤ Q_oth6.card ∧
      q_r1_cov + q_r1_oth ≤ r1_rem ∧
      Q_6.card ≤ u0_in_Q6_ub + r0_rem + q_r1_cov + q_r1_oth ∧
      (smc + q_r1_cov * c_r0_cov + u0q * c_r0_cov ≤ Q_cov6.card * c_r0_cov + u0_cc) ∧
      (if is_s1 then smo + q_r1_oth * 2 ≤ Q_oth6.card * 3
       else if W0 = 1 ∧ u0c ≤ 1 then
         smo + q_r1_oth * (c_r0_oth - 1) + (1 - u0q) * c_r0_oth ≤ Q_oth6.card * c_r0_oth + u0_co
       else
         smo + q_r1_oth * (c_r0_oth - 1) ≤ Q_oth6.card * c_r0_oth + (u0_co - c_r0_oth)) ∧
      (r0 + r1 ≤ 4 →
        smc + smo + Q_cov6.card + sum_deb_r0 ≤
          u0_cc + u0_co + u0q + 3 * r0_rem + debv_in_r0 + q_r1_cov + q_r1_oth) ∧
      (5 ≤ r0 + r1 → 1 ≤ r0 → Q_6.card = 0) ∧
      (2 < s → q_r1_cov = 0) ∧
      (3 < s → Q_cov6.card = u0q)) := by
  intro is_s1 E_bad deg_eb R0 R1 r0 r1 d3v debv sum_deb_r0 s q Q_6 Q_cov6 Q_oth6
    q_r1_cov q_r1_oth u0q N_nonBase smc smo seb eb_qcov has_lemB r_unadj r0_rem r1_rem
    debv_in_r0 ndv u0_in_Q6_lb u0_in_Q6_ub u0_nd_eff u0_deg_eff u0_cc u0_co u0_mc
    c_r0_cov c_r0_oth min_cov
  have hdisj_R01 : Disjoint R0 R1 := Finset.disjoint_left.mpr fun v h0 h1 => by
    have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  have hQ6_part : Q_6.card = Q_cov6.card + Q_oth6.card := by
    rw [add_comm]; exact (card_sdiff_add_card_inter Q_6 A_cov).symm
  have hQc_le_q : Q_cov6.card ≤ q := (card_le_card inter_subset_right).trans (le_of_eq hAc_card)
  have hu0q_q : u0q = 0 ∨ 1 ≤ q := by
    by_cases h : W0 = 1 ∧ !is_s1 ∧ u0c ≤ 2 ∧ s1 ∈ Q_cov6
    · right; have : 1 ≤ Q_cov6.card := card_pos.mpr ⟨s1, h.2.2.2⟩; omega
    · left; exact if_neg h
  -- Every x ∈ Q ∩ R lies in R0 ∪ R1, and if x ∈ R1 then deg_eb x = 0!
  have hQR_in_01 : ∀ x ∈ Q ∩ R, x ∈ R0 ∨ (x ∈ R1 ∧ deg_eb x = 0) := fun x hx => by
    obtain ⟨hxQ, hxR⟩ := mem_inter.mp hx
    have h7 := hQ_sub_Pact x hxQ
    have h12 : (L.filter fun e => e.card = 2 ∧ x ∈ e).card +
        3 * (L.filter fun b => b.card = 4 ∧ x ∈ b).card +
        2 * (L.filter fun b => b.card = 3 ∧ x ∈ b).card = 12 := by
      convert deg_eq_12_std L hsize hlin hcov hb4 x
    have hd4 := hR_W1 x hxR
    have hrem_eq : remN L N_base x + deg_eb x = (L.filter fun e => e.card = 2 ∧ x ∈ e).card := by
      unfold remN
      have hinter : (L.filter fun e => e.card = 2 ∧ x ∈ e) ∩ E_bad = E_bad.filter fun e => x ∈ e := by
        ext e; simp only [E_bad, mem_inter, mem_filter]
        constructor
        · rintro ⟨⟨_, _, hxe⟩, hU⟩; exact ⟨hU, hxe⟩
        · rintro ⟨hU, hxe⟩; obtain ⟨c, _, hec⟩ := mem_biUnion.mp hU
          have hL2 := hV.1 c (hV.2.2.2.2.1 c hec)
          exact ⟨⟨(mem_filter.mp hL2).1, (mem_filter.mp hL2).2, hxe⟩, hU⟩
      have hcs := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ x ∈ e) E_bad
      rw [hinter] at hcs; exact hcs
    by_cases h0 : (L.filter fun b => b.card = 3 ∧ x ∈ b).card = 0
    · exact Or.inl (mem_filter.mpr ⟨hxR, h0⟩)
    · exact Or.inr ⟨mem_filter.mpr ⟨hxR, by omega⟩, by omega⟩
  have hQR1_deg0 : ∀ x ∈ Q_6 ∩ R1, deg_eb x = 0 := fun x hx => by
    obtain ⟨hxQ6, hxR1⟩ := mem_inter.mp hx
    rcases hQR_in_01 x (mem_inter.mpr ⟨(mem_filter.mp hxQ6).1, (mem_filter.mp hxR1).1⟩) with h0 | ⟨_, hdeg⟩
    · exact absurd h0 (Finset.disjoint_right.mp hdisj_R01 hxR1)
    · exact hdeg
  -- Double-count smc, smo, eb_qcov by vertex x!
  let m_nb := fun x : Fin 13 => (C_reach.filter fun c => ∃ e ∈ N_nonBase c, x ∈ e).card
  let m_eb := fun x : Fin 13 => (C_reach.filter fun c => ∃ e ∈ N_base c, x ∈ e).card
  let m_U := fun x : Fin 13 => (C_reach.filter fun c => x ∈ colorU c3 c).card
  have hsmc_eq : smc = ∑ x ∈ Q_cov6, m_nb x := by
    show ∑ c ∈ C_reach, _ = ∑ x ∈ Q_cov6, _
    have hl : ∀ c ∈ C_reach, (Q_cov6.filter fun x => ∃ e ∈ N_nonBase c, x ∈ e).card =
        ∑ x ∈ Q_cov6, if ∃ e ∈ N_nonBase c, x ∈ e then 1 else 0 := fun c _ => by rw [← card_filter]
    have hr : ∀ x ∈ Q_cov6, m_nb x = ∑ c ∈ C_reach, if ∃ e ∈ N_nonBase c, x ∈ e then 1 else 0 :=
      fun x _ => by rw [← card_filter]
    rw [sum_congr rfl hl, sum_congr rfl hr, sum_comm]
  have hsmo_eq : smo = ∑ x ∈ Q_oth6, m_nb x := by
    show ∑ c ∈ C_reach, _ = ∑ x ∈ Q_oth6, _
    have hl : ∀ c ∈ C_reach, (Q_oth6.filter fun x => ∃ e ∈ N_nonBase c, x ∈ e).card =
        ∑ x ∈ Q_oth6, if ∃ e ∈ N_nonBase c, x ∈ e then 1 else 0 := fun c _ => by rw [← card_filter]
    have hr : ∀ x ∈ Q_oth6, m_nb x = ∑ c ∈ C_reach, if ∃ e ∈ N_nonBase c, x ∈ e then 1 else 0 :=
      fun x _ => by rw [← card_filter]
    rw [sum_congr rfl hl, sum_congr rfl hr, sum_comm]
  have hebq_eq : eb_qcov = ∑ x ∈ Q_cov6 ∩ R0, m_eb x := by
    show ∑ c ∈ C_reach, _ = ∑ x ∈ Q_cov6 ∩ R0, _
    have hl : ∀ c ∈ C_reach, ((Q_cov6 ∩ R0).filter fun x => ∃ e ∈ N_base c, x ∈ e).card =
        ∑ x ∈ Q_cov6 ∩ R0, if ∃ e ∈ N_base c, x ∈ e then 1 else 0 := fun c _ => by rw [← card_filter]
    have hr : ∀ x ∈ Q_cov6 ∩ R0, m_eb x = ∑ c ∈ C_reach, if ∃ e ∈ N_base c, x ∈ e then 1 else 0 :=
      fun x _ => by rw [← card_filter]
    rw [sum_congr rfl hl, sum_congr rfl hr, sum_comm]
  -- Basic per-vertex bounds on m_eb, m_U, m_nb!
  have hm_eb_le : ∀ x : Fin 13, m_eb x ≤ deg_eb x := fun x => by
    let S := C_reach.filter fun c => ∃ e ∈ N_base c, x ∈ e
    have hex : ∀ c ∈ S, ∃ e ∈ E_bad.filter fun e => x ∈ e, e ∈ N_base c :=
      fun c hc => by
        obtain ⟨e, heN, hxe⟩ := (mem_filter.mp hc).2
        exact ⟨e, mem_filter.mpr ⟨mem_biUnion.mpr ⟨c, mem_univ c, heN⟩, hxe⟩, heN⟩
    choose ff hffE hffN using hex
    have hle : S.card ≤ (E_bad.filter fun e => x ∈ e).card :=
      Finset.card_le_card_of_injOn (fun c => if h : c ∈ S then ff c h else ∅)
        (fun c hc => by have hc' := Finset.mem_coe.mp hc; simp only [Finset.mem_coe, dif_pos hc']; exact hffE c hc')
        (fun c1 h1 c2 h2 heq => by
          have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
          simp only [dif_pos h1', dif_pos h2'] at heq
          by_contra hne
          exact Finset.disjoint_left.mp (hV.2.2.2.1 c1 c2 hne) (hV.2.2.2.2.1 c1 (hffN c1 h1'))
            (heq ▸ hV.2.2.2.2.1 c2 (hffN c2 h2')))
    convert hle
  have hm_U_le : ∀ x : Fin 13, m_U x ≤
      (L.filter fun b => b.card = 4 ∧ x ∈ b).card + (L.filter fun b => b.card = 3 ∧ x ∈ b).card := fun x => by
    let S := C_reach.filter fun c => x ∈ colorU c3 c
    have hex : ∀ c ∈ S,
        ∃ b ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => x ∈ b,
          ∃ h : b ∈ L.filter fun b => 3 ≤ b.card, c3 ⟨b, h⟩ = c := fun c hc => by
      obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp (mem_filter.mp hc).2
      exact ⟨A.1, mem_filter.mpr ⟨A.2, hxA⟩, A.2, (mem_filter.mp hA).2⟩
    choose bb hbb hbbM hbbc using hex
    have hle : S.card ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => x ∈ b).card :=
      Finset.card_le_card_of_injOn (fun c => if h : c ∈ S then bb c h else ∅)
        (fun c hc => by have hc' := Finset.mem_coe.mp hc; simp only [Finset.mem_coe, dif_pos hc']; exact hbb c hc')
        (fun c1 h1 c2 h2 heq => by
          have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
          simp only [dif_pos h1', dif_pos h2'] at heq
          have hsub : (⟨bb c1 h1', hbbM c1 h1'⟩ : ↑(L.filter fun b => 3 ≤ b.card)) = ⟨bb c2 h2', hbbM c2 h2'⟩ :=
            Subtype.ext heq
          exact (hbbc c1 h1').symm.trans ((congrArg c3 hsub).trans (hbbc c2 h2')))
    have hsp : ((L.filter fun b => 3 ≤ b.card).filter fun b => x ∈ b).card =
        (L.filter fun b => b.card = 4 ∧ x ∈ b).card + (L.filter fun b => b.card = 3 ∧ x ∈ b).card := by
      have hd : Disjoint (L.filter fun b => b.card = 4 ∧ x ∈ b) (L.filter fun b => b.card = 3 ∧ x ∈ b) :=
        Finset.disjoint_left.mpr fun b h4 h3 => by have := (mem_filter.mp h4).2.1; have := (mem_filter.mp h3).2.1; omega
      rw [← card_union_of_disjoint hd]; congr 1; ext b; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨⟨hbL, hb3⟩, hxb⟩; have := hb4 b hbL
        by_cases h4 : b.card = 4; exact Or.inl ⟨hbL, h4, hxb⟩; exact Or.inr ⟨hbL, by omega, hxb⟩
      · rintro (⟨hbL, h4, hxb⟩ | ⟨hbL, h3, hxb⟩) <;> exact ⟨⟨hbL, by omega⟩, hxb⟩
    rw [hsp] at hle; convert hle
  have hm_U_le_u0 : W0 = 1 → v_i ≠ s1 → d3v = 0 → u0c ≤ 1 → modeB = 1 →
      m_U s1 + 1 ≤ (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card := by
    intro hW01 hne hd3v0 hu0c1 hmB1
    obtain ⟨c0, hc0_not, hs1Uc0⟩ := hlemB_1 hW01 hne hd3v0 hu0c1 hmB1
    let S := insert c0 (C_reach.filter fun c => s1 ∈ colorU c3 c)
    have hex : ∀ c ∈ S,
        ∃ b ∈ L.filter fun b => b.card = 3 ∧ s1 ∈ b,
          ∃ h : b ∈ L.filter fun b => 3 ≤ b.card, c3 ⟨b, h⟩ = c := fun c hc => by
      have hs1Uc : s1 ∈ colorU c3 c := by
        rcases mem_insert.mp hc with rfl | h'; exact hs1Uc0; exact (mem_filter.mp h').2
      obtain ⟨A, hA, hs1A⟩ := mem_biUnion.mp hs1Uc
      have hAL := (mem_filter.mp A.2).1; have hA3 := (mem_filter.mp A.2).2; have hA4 := hb4 A.1 hAL
      have hne4 : A.1.card ≠ 4 := fun h4 => by
        have := hW0_1_s1 hW01
        have : 0 < (L.filter fun b => b.card = 4 ∧ s1 ∈ b).card := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨hAL, h4, hs1A⟩⟩
        omega
      exact ⟨A.1, mem_filter.mpr ⟨hAL, by omega, hs1A⟩, A.2, (mem_filter.mp hA).2⟩
    choose bb hbb hbbM hbbc using hex
    have hle : S.card ≤ (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card :=
      Finset.card_le_card_of_injOn (fun c => if h : c ∈ S then bb c h else ∅)
        (fun c hc => by have hc' := Finset.mem_coe.mp hc; simp only [Finset.mem_coe, dif_pos hc']; exact hbb c hc')
        (fun c1 h1 c2 h2 heq => by
          have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
          simp only [dif_pos h1', dif_pos h2'] at heq
          exact (hbbc c1 h1').symm.trans ((congrArg c3 (Subtype.ext heq)).trans (hbbc c2 h2')))
    have hScard : S.card = m_U s1 + 1 := by
      dsimp only [S, m_U]; rw [card_insert_of_notMem (fun h => hc0_not (mem_filter.mp h).1)]
    omega
  -- Upper bound on m_nb x for x ∈ Q_6!
  have hm_nb_le_need : ∀ x ∈ Q_6,
      m_nb x + (if x ∈ A_cov then 1 else 0) +
        (if x = s1 ∧ W0 = 1 ∧ v_i ≠ s1 ∧ d3v = 0 ∧ u0c ≤ 1 ∧ modeB = 0 then 1 else 0) ≤
      remN L N_base x - 6 := by
    intro x hxQ6
    have hxrem6 : remN L N x = 6 := (mem_filter.mp hxQ6).2
    let Ex_all := L.filter fun e => e.card = 2 ∧ x ∈ e
    let Ex_nb := ((Finset.univ.biUnion N) \ E_bad).filter fun e => x ∈ e
    have hEx_card : Ex_nb.card = remN L N_base x - 6 := by
      -- Ex_all \ E_bad splits into (Ex_all \ ⋃ N) (card 6) and Ex_nb!
      have hsub_UN : E_bad ⊆ Finset.univ.biUnion N := fun e he => by
        obtain ⟨c, _, hec⟩ := mem_biUnion.mp he
        exact mem_biUnion.mpr ⟨c, mem_univ c, hV.2.2.2.2.1 c hec⟩
      have hdisj : Disjoint Ex_nb (Ex_all \ Finset.univ.biUnion N) :=
        Finset.disjoint_left.mpr fun e h1 h2 => (mem_sdiff.mp h2).2 (mem_sdiff.mp (mem_filter.mp h1).1).1
      have hun : Ex_nb ∪ (Ex_all \ Finset.univ.biUnion N) = Ex_all \ E_bad := by
        ext e; simp only [Ex_nb, Ex_all, mem_union, mem_filter, mem_sdiff]
        constructor
        · rintro (⟨⟨heU, heNot⟩, hxe⟩ | ⟨⟨heL, he2, hxe⟩, heNotU⟩)
          · obtain ⟨c, _, hec⟩ := mem_biUnion.mp heU
            exact ⟨⟨(mem_filter.mp (hV.1 c hec)).1, (mem_filter.mp (hV.1 c hec)).2, hxe⟩, heNot⟩
          · exact ⟨⟨heL, he2, hxe⟩, fun h => heNotU (hsub_UN h)⟩
        · rintro ⟨⟨heL, he2, hxe⟩, heNot⟩
          by_cases hU : e ∈ Finset.univ.biUnion N
          · exact Or.inl ⟨⟨hU, heNot⟩, hxe⟩
          · exact Or.inr ⟨⟨heL, he2, hxe⟩, hU⟩
      have hc := card_union_of_disjoint hdisj; rw [hun] at hc
      have hrem_b : (Ex_all \ E_bad).card = remN L N_base x := rfl
      have hrem_n : (Ex_all \ Finset.univ.biUnion N).card = 6 := hxrem6
      omega
    -- Collect distinct edges in Ex_nb from C_reach, from A_cov (if x ∈ A_cov), and from c0 (if modeB = 0)!
    have hex_C : ∀ c ∈ C_reach.filter fun c => ∃ e ∈ N_nonBase c, x ∈ e, ∃ e ∈ Ex_nb, e ∈ N_nonBase c := fun c hc => by
      obtain ⟨e, heNB, hxe⟩ := (mem_filter.mp hc).2
      have heN := (mem_filter.mp (mem_sdiff.mp heNB).1).1
      have he_not_Eb : e ∉ E_bad := fun hU => by
        obtain ⟨c', _, he'⟩ := mem_biUnion.mp hU
        by_cases hcc : c' = c
        · exact (mem_sdiff.mp heNB).2 (hcc ▸ he')
        · exact Finset.disjoint_left.mp (hV.2.2.2.1 c c' (Ne.symm hcc)) heN (hV.2.2.2.2.1 c' he')
      exact ⟨e, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨c, mem_univ c, heN⟩, he_not_Eb⟩, hxe⟩, heNB⟩
    choose ff hffE hffNB using hex_C
    let S_C := (C_reach.filter fun c => ∃ e ∈ N_nonBase c, x ∈ e).attach.image fun p => ff p.1 p.2
    have hSC_sub : S_C ⊆ Ex_nb := fun e he => by
      obtain ⟨p, _, rfl⟩ := mem_image.mp he; exact hffE p.1 p.2
    have hSC_card : S_C.card = m_nb x := by
      rw [card_image_of_injOn]
      · exact card_attach
      · intro p1 _ p2 _ heq; dsimp only at heq
        apply Subtype.ext; by_contra hne
        exact Finset.disjoint_left.mp (hV.2.2.2.1 p1.1 p2.1 hne)
          (mem_filter.mp (mem_sdiff.mp (hffNB p1.1 p1.2)).1).1
          (heq ▸ (mem_filter.mp (mem_sdiff.mp (hffNB p2.1 p2.2)).1).1)
    have hSC_no_vi : ∀ e ∈ S_C, v_i ∉ e := fun e he => by
      obtain ⟨p, _, rfl⟩ := mem_image.mp he
      exact (mem_filter.mp (mem_sdiff.mp (hffNB p.1 p.2)).1).2
    let S_cov : Finset Block13 := if x ∈ A_cov then {{v_i, x}} else ∅
    have hScov_sub : S_cov ⊆ Ex_nb := by
      dsimp only [S_cov]; split_ifs with hxA
      · intro e he; rw [mem_singleton.mp he]
        have hxA' := hxA; rw [hAc_def] at hxA'
        obtain ⟨c', _, hc'e⟩ := (mem_filter.mp hxA').2
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨c', mem_univ c', hc'e⟩, hAc_no_eb x hxA⟩, by simp⟩
      · exact empty_subset _
    have hdisj_C_cov : Disjoint S_C S_cov := by
      dsimp only [S_cov]; split_ifs with hxA
      · rw [Finset.disjoint_singleton_right]; intro h; exact hSC_no_vi {v_i, x} h (mem_insert_self _ _)
      · exact Finset.disjoint_empty_right _
    by_cases hm0 : x = s1 ∧ W0 = 1 ∧ v_i ≠ s1 ∧ d3v = 0 ∧ u0c ≤ 1 ∧ modeB = 0
    · obtain ⟨hxs1, hW01, hne, hd3v0, hu0c1, hmB0⟩ := hm0
      subst hxs1
      obtain ⟨c0, hc0_not, hviUc0, e0, he0N, hs1e0⟩ := hlemB_0 hW01 hne hd3v0 hu0c1 hmB0
      have he0_not_Eb : e0 ∉ E_bad := fun hEb => by
        change e0 ∈ Finset.univ.biUnion N_base at hEb; rw [hNb_eq] at hEb
        exact hs1_notR ((mem_filter.mp hEb).2.1 hs1e0)
      have he0_in : e0 ∈ Ex_nb := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨c0, mem_univ c0, he0N⟩, he0_not_Eb⟩, hs1e0⟩
      have he0_not_SC : e0 ∉ S_C := fun h => by
        obtain ⟨p, _, heq⟩ := mem_image.mp h
        have hcne : p.1 ≠ c0 := fun hc => hc0_not (hc ▸ (mem_filter.mp p.2).1)
        exact Finset.disjoint_left.mp (hV.2.2.2.1 p.1 c0 hcne)
          (mem_filter.mp (mem_sdiff.mp (hffNB p.1 p.2)).1).1 (heq ▸ he0N)
      have he0_not_Scov : e0 ∉ S_cov := by
        dsimp only [S_cov]; split_ifs with hxA
        · rw [mem_singleton]; intro heq
          obtain ⟨A, hA, hviA⟩ := mem_biUnion.mp hviUc0
          exact Finset.disjoint_left.mp (hV.2.2.1 A e0 ((mem_filter.mp hA).2.symm ▸ he0N)) hviA (heq ▸ mem_insert_self _ _)
        · exact notMem_empty _
      have hsub : insert e0 (S_C ∪ S_cov) ⊆ Ex_nb := insert_subset he0_in (union_subset hSC_sub hScov_sub)
      have hle := card_le_card hsub
      rw [card_insert_of_notMem (by simp [he0_not_SC, he0_not_Scov]), card_union_of_disjoint hdisj_C_cov, hSC_card] at hle
      have hsc_c : S_cov.card = if x ∈ A_cov then 1 else 0 := by dsimp only [S_cov]; split_ifs <;> simp
      rw [hsc_c] at hle
      have hcond : x = x ∧ W0 = 1 ∧ v_i ≠ x ∧ d3v = 0 ∧ u0c ≤ 1 ∧ modeB = 0 := ⟨rfl, hW01, hne, hd3v0, hu0c1, hmB0⟩
      rw [if_pos hcond]; clear * - hle hEx_card; omega
    · have hle := card_le_card (union_subset hSC_sub hScov_sub)
      rw [card_union_of_disjoint hdisj_C_cov, hSC_card] at hle
      have hsc_c : S_cov.card = if x ∈ A_cov then 1 else 0 := by dsimp only [S_cov]; split_ifs <;> simp
      rw [hsc_c] at hle
      rw [if_neg hm0, add_zero]; clear * - hle hEx_card; omega
  -- Blocking lower bound on Q_cov6: ∀ x ∈ Q_cov6, s ≤ m_U x + m_nb x + m_eb x!
  have hcov_lb : ∀ x ∈ Q_cov6, s ≤ m_U x + m_nb x + m_eb x := fun x hx => by
    have hsub : C_reach ⊆ (C_reach.filter fun c => x ∈ colorU c3 c) ∪
        ((C_reach.filter fun c => ∃ e ∈ N_nonBase c, x ∈ e) ∪ (C_reach.filter fun c => ∃ e ∈ N_base c, x ∈ e)) := by
      intro c hc
      rcases hblock_c c hc x (mem_inter.mp hx).2 with hU | ⟨e, he_nv, hxe⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨hc, hU⟩)
      · by_cases hnb : e ∈ N_base c
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hc, e, hnb, hxe⟩))
        · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hc, e, mem_sdiff.mpr ⟨he_nv, hnb⟩, hxe⟩))
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := card_union_le (C_reach.filter fun c => ∃ e ∈ N_nonBase c, x ∈ e) (C_reach.filter fun c => ∃ e ∈ N_base c, x ∈ e)
    change s ≤ m_U x + ((C_reach.filter fun c => ∃ e ∈ N_nonBase c, x ∈ e) ∪ (C_reach.filter fun c => ∃ e ∈ N_base c, x ∈ e)).card at h1
    change ((C_reach.filter fun c => ∃ e ∈ N_nonBase c, x ∈ e) ∪ (C_reach.filter fun c => ∃ e ∈ N_base c, x ∈ e)).card ≤ m_nb x + m_eb x at h2
    omega
  -- Helper: deg_eb s1 = 0 (since s1 ∉ R)!
  have hs1_deg_eb : deg_eb s1 = 0 := by
    rw [card_eq_zero]; ext e; simp only [mem_filter, notMem_empty, iff_false]
    rintro ⟨heE, hs1e⟩
    change e ∈ Finset.univ.biUnion N_base at heE; rw [hNb_eq] at heE
    exact hs1_notR ((mem_filter.mp heE).2.1 hs1e)
  -- Helper: remN L N_base s1 = 12 - 2 * d3(s1) when W0 = 1!
  have hs1_rem : W0 = 1 → remN L N_base s1 = 12 - 2 * (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card := by
    intro hW01
    have h12 : (L.filter fun e => e.card = 2 ∧ s1 ∈ e).card +
        3 * (L.filter fun b => b.card = 4 ∧ s1 ∈ b).card +
        2 * (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card = 12 := by
      convert deg_eq_12_std L hsize hlin hcov hb4 s1
    have hd4 := hW0_1_s1 hW01
    have hdisj : Disjoint (L.filter fun e => e.card = 2 ∧ s1 ∈ e) E_bad :=
      Finset.disjoint_left.mpr fun e h1 h2 => by
        have : 0 < deg_eb s1 := card_pos.mpr ⟨e, mem_filter.mpr ⟨h2, (mem_filter.mp h1).2.2⟩⟩; omega
    unfold remN; rw [sdiff_eq_left.mpr hdisj]; omega
  -- Helper: remN L N_base x = 9 - deg_eb x for x ∈ R0, and = 7 for x ∈ Q ∩ R1!
  have hR0_rem : ∀ x ∈ R0, remN L N_base x + deg_eb x = 9 := fun x hx => by
    have h12 : (L.filter fun e => e.card = 2 ∧ x ∈ e).card +
        3 * (L.filter fun b => b.card = 4 ∧ x ∈ b).card +
        2 * (L.filter fun b => b.card = 3 ∧ x ∈ b).card = 12 := by
      convert deg_eq_12_std L hsize hlin hcov hb4 x
    have hd4 := hR_W1 x (mem_filter.mp hx).1
    have hd3 := (mem_filter.mp hx).2
    have hcs := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ x ∈ e) E_bad
    have hinter : (L.filter fun e => e.card = 2 ∧ x ∈ e) ∩ E_bad = E_bad.filter fun e => x ∈ e := by
      ext e; simp only [E_bad, mem_inter, mem_filter]
      constructor
      · rintro ⟨⟨_, _, hxe⟩, hU⟩; exact ⟨hU, hxe⟩
      · rintro ⟨hU, hxe⟩; obtain ⟨c, _, hec⟩ := mem_biUnion.mp hU
        have hL2 := hV.1 c (hV.2.2.2.2.1 c hec)
        exact ⟨⟨(mem_filter.mp hL2).1, (mem_filter.mp hL2).2, hxe⟩, hU⟩
    rw [hinter] at hcs; change remN L N_base x + deg_eb x = (L.filter fun e => e.card = 2 ∧ x ∈ e).card at hcs; omega
  have hQR1_rem : ∀ x ∈ Q_6 ∩ R1, remN L N_base x = 7 := fun x hx => by
    have h12 : (L.filter fun e => e.card = 2 ∧ x ∈ e).card +
        3 * (L.filter fun b => b.card = 4 ∧ x ∈ b).card +
        2 * (L.filter fun b => b.card = 3 ∧ x ∈ b).card = 12 := by
      convert deg_eq_12_std L hsize hlin hcov hb4 x
    have hd4 := hR_W1 x (mem_filter.mp (mem_inter.mp hx).2).1
    have hd3 := (mem_filter.mp (mem_inter.mp hx).2).2
    have hdeg0 := hQR1_deg0 x hx
    have hdisj : Disjoint (L.filter fun e => e.card = 2 ∧ x ∈ e) E_bad :=
      Finset.disjoint_left.mpr fun e h1 h2 => by
        have : 0 < deg_eb x := card_pos.mpr ⟨e, mem_filter.mpr ⟨h2, (mem_filter.mp h1).2.2⟩⟩; omega
    unfold remN; rw [sdiff_eq_left.mpr hdisj]; omega
  -- Helper: partition Q_cov6 and Q_oth6 into {s1} (if present), R0, and R1!
  have hQ6_mem_cases : ∀ x ∈ Q_6,
      (W0 = 1 ∧ v_i ≠ s1 ∧ u0c ≤ 2 ∧ x = s1) ∨ x ∈ R0 ∨ x ∈ R1 := fun x hxQ6 => by
    have hxQ := (mem_filter.mp hxQ6).1
    rcases hQ_mem x hxQ with ⟨hW01, hne, hxs1⟩ | hxR
    · left
      have h7 := hQ_sub_Pact s1 (hxs1 ▸ hxQ)
      have hrem := hs1_rem hW01
      have hd3_le2 : (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card ≤ 2 := by omega
      have hu0c_le2 : u0c ≤ 2 := by simp [hu0c_def, hW01, hne]; omega
      exact ⟨hW01, hne, hu0c_le2, hxs1⟩
    · rcases hQR_in_01 x (mem_inter.mpr ⟨hxQ, hxR⟩) with h0 | ⟨h1, _⟩
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr h1)
  -- Prove u0_feas: W0=1 ∧ !is_s1 ∧ u0c ≤ 2 ∧ u0q = 1 → s ≤ u0_deg_eff + (u0_nd_eff - 1)!
  have hu0_feas : W0 = 1 ∧ !is_s1 ∧ u0c ≤ 2 ∧ u0q = 1 → s ≤ u0_deg_eff + (u0_nd_eff - 1) := by
    rintro ⟨hW01, hns, hu0c2, hu0q1⟩
    have hne : v_i ≠ s1 := fun h => by simp [is_s1, h] at hns
    have hs1_Qc : s1 ∈ Q_cov6 := by
      by_contra hnot; have : u0q = 0 := if_neg (fun h => hnot h.2.2.2); omega
    have hlb := hcov_lb s1 hs1_Qc
    have hm_eb0 : m_eb s1 = 0 := by have := hm_eb_le s1; omega
    have hd3s1 : (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card = u0c := by
      have : u0c = min 3 (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card := by simp [hu0c_def, hW01, hne]
      omega
    have hm_U_ub : m_U s1 ≤ u0_deg_eff := by
      have h1 := hm_U_le s1; have hd4 := hW0_1_s1 hW01
      have hub : u0_in_Q6_ub = 1 := if_pos ⟨hW01, hns, hu0c2⟩
      by_cases hmb1 : has_lemB && modeB == 1
      · simp only [has_lemB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmb1
        have h2 := hm_U_le_u0 hW01 hne hmb1.1.1.2 hmb1.1.2 hmb1.2
        simp only [u0_deg_eff, hub, ↓reduceIte, has_lemB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
          hW01, hns, hmb1.1.1.2, hmb1.1.2, hmb1.2, and_self]; omega
      · simp only [u0_deg_eff, hub, ↓reduceIte, hmb1, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]; omega
    have hm_nb_ub : m_nb s1 ≤ u0_nd_eff - 1 := by
      have h1 := hm_nb_le_need s1 (mem_inter.mp hs1_Qc).1
      have hrem := hs1_rem hW01
      have hs1A : s1 ∈ A_cov := (mem_inter.mp hs1_Qc).2
      have hub : u0_in_Q6_ub = 1 := if_pos ⟨hW01, hns, hu0c2⟩
      by_cases hmb0 : has_lemB && modeB == 0
      · have hnd_eq : u0_nd_eff = 6 - 2 * u0c - 1 := by simp [u0_nd_eff, hub, hmb0]
        simp only [has_lemB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmb0
        rw [if_pos hs1A, if_pos ⟨rfl, hW01, hne, hmb0.1.1.2, hmb0.1.2, hmb0.2⟩] at h1
        rw [hnd_eq]; omega
      · have hnd_eq : u0_nd_eff = 6 - 2 * u0c := by simp [u0_nd_eff, hub, hmb0]
        have hnot0 : ¬ (s1 = s1 ∧ W0 = 1 ∧ v_i ≠ s1 ∧ d3v = 0 ∧ u0c ≤ 1 ∧ modeB = 0) := by
          intro h; apply hmb0
          simp only [has_lemB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
          exact ⟨⟨⟨⟨h.2.1, hns⟩, h.2.2.2.1⟩, h.2.2.2.2.1⟩, h.2.2.2.2.2⟩
        rw [if_pos hs1A, if_neg hnot0, add_zero] at h1
        rw [hnd_eq]; omega
    omega
  -- Prove eb_qcov bounds (rows 54, 55, 56)!
  have hebq_le_2seb : eb_qcov ≤ 2 * seb := by
    show ∑ c ∈ C_reach, _ ≤ 2 * ∑ c ∈ C_reach, _
    rw [mul_sum]
    refine sum_le_sum fun c _ => ?_
    have hsub : (Q_cov6 ∩ R0).filter (fun x => ∃ e ∈ N_base c, x ∈ e) ⊆ (N_base c).biUnion id :=
      fun x hx => by obtain ⟨e, he, hxe⟩ := (mem_filter.mp hx).2; exact mem_biUnion.mpr ⟨e, he, hxe⟩
    have hnb_eq : N c ∩ N_base c = N_base c := inter_eq_right.mpr (hV.2.2.2.2.1 c)
    calc ((Q_cov6 ∩ R0).filter fun x => ∃ e ∈ N_base c, x ∈ e).card
        ≤ ((N_base c).biUnion id).card := card_le_card hsub
      _ ≤ ∑ e ∈ N_base c, e.card := card_biUnion_le
      _ = ∑ _e ∈ N_base c, 2 := sum_congr rfl fun e he => (mem_filter.mp (hV.1 c (hV.2.2.2.2.1 c he))).2
      _ = 2 * (N c ∩ N_base c).card := by rw [hnb_eq, sum_const, smul_eq_mul, mul_comm]
  have hebq_le_sum_deb : eb_qcov + debv_in_r0 ≤ sum_deb_r0 := by
    rw [hebq_eq]
    have hsub_er : Q_cov6 ∩ R0 ⊆ R0.erase v_i := fun x hx =>
      mem_erase.mpr ⟨fun h => hvi_notQ (h ▸ (mem_filter.mp (mem_inter.mp (mem_inter.mp hx).1).1).1), (mem_inter.mp hx).2⟩
    have h1 : ∑ x ∈ Q_cov6 ∩ R0, m_eb x ≤ ∑ x ∈ R0.erase v_i, deg_eb x :=
      (sum_le_sum fun x _ => hm_eb_le x).trans (sum_le_sum_of_subset hsub_er)
    by_cases hv0 : (!is_s1 && d3v == 0) = true
    · simp only [debv_in_r0, hv0, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hv0
      have hne : v_i ≠ s1 := fun h => by simp [is_s1, h] at hv0
      have hvR : v_i ∈ R := hvi_mem.elim (fun h => absurd h hne) id
      have hvR0 : v_i ∈ R0 := mem_filter.mpr ⟨hvR, hv0.2⟩
      have hsum_er := add_sum_erase R0 deg_eb hvR0
      change debv + ∑ x ∈ R0.erase v_i, deg_eb x = sum_deb_r0 at hsum_er
      omega
    · dsimp only [debv_in_r0]; rw [if_neg hv0, add_zero]
      exact h1.trans (sum_le_sum_of_subset (erase_subset _ _))
  -- Exact partition of Q_cov6 and Q_oth6!
  let U0_cov : Finset (Fin 13) := if W0 = 1 ∧ !is_s1 ∧ u0c ≤ 2 ∧ s1 ∈ Q_cov6 then {s1} else ∅
  let U0_oth : Finset (Fin 13) := if W0 = 1 ∧ !is_s1 ∧ u0c ≤ 2 ∧ s1 ∈ Q_oth6 then {s1} else ∅
  have hU0c_card : U0_cov.card = u0q := by
    by_cases h : W0 = 1 ∧ !is_s1 ∧ u0c ≤ 2 ∧ s1 ∈ Q_cov6
    · dsimp only [U0_cov, u0q]; rw [if_pos h, if_pos h, card_singleton]
    · dsimp only [U0_cov, u0q]; rw [if_neg h, if_neg h, card_empty]
  have hU0c_sub : U0_cov ⊆ Q_cov6 := by
    intro x hx; dsimp only [U0_cov] at hx; split_ifs at hx with h
    · rw [mem_singleton.mp hx]; exact h.2.2.2
    · exact absurd hx (notMem_empty _)
  have hU0o_sub : U0_oth ⊆ Q_oth6 := by
    intro x hx; dsimp only [U0_oth] at hx; split_ifs at hx with h
    · rw [mem_singleton.mp hx]; exact h.2.2.2
    · exact absurd hx (notMem_empty _)
  have hQc_part : Q_cov6 = U0_cov ∪ (Q_cov6 ∩ R0) ∪ (Q_cov6 ∩ R1) := by
    ext x; simp only [mem_union, mem_inter]
    constructor
    · intro hx
      rcases hQ6_mem_cases x (mem_inter.mp hx).1 with ⟨hW01, hne, hu0c2, hxs1⟩ | h0 | h1
      · have hns : (!is_s1) = true := by simp [is_s1, hne]
        exact Or.inl (Or.inl (by dsimp only [U0_cov]; rw [if_pos ⟨hW01, hns, hu0c2, hxs1 ▸ hx⟩, hxs1]; exact mem_singleton_self s1))
      · exact Or.inl (Or.inr ⟨hx, h0⟩)
      · exact Or.inr ⟨hx, h1⟩
    · rintro ((h | ⟨hx, _⟩) | ⟨hx, _⟩); exact hU0c_sub h; exact hx; exact hx
  have hQo_part : Q_oth6 = U0_oth ∪ (Q_oth6 ∩ R0) ∪ (Q_oth6 ∩ R1) := by
    ext x; simp only [mem_union, mem_inter]
    constructor
    · intro hx
      rcases hQ6_mem_cases x (mem_sdiff.mp hx).1 with ⟨hW01, hne, hu0c2, hxs1⟩ | h0 | h1
      · have hns : (!is_s1) = true := by simp [is_s1, hne]
        exact Or.inl (Or.inl (by dsimp only [U0_oth]; rw [if_pos ⟨hW01, hns, hu0c2, hxs1 ▸ hx⟩, hxs1]; exact mem_singleton_self s1))
      · exact Or.inl (Or.inr ⟨hx, h0⟩)
      · exact Or.inr ⟨hx, h1⟩
    · rintro ((h | ⟨hx, _⟩) | ⟨hx, _⟩); exact hU0o_sub h; exact hx; exact hx
  have hd_U0c_R0 : Disjoint U0_cov (Q_cov6 ∩ R0) := Finset.disjoint_left.mpr fun x h1 h2 => by
    dsimp only [U0_cov] at h1; split_ifs at h1 with h
    · exact hs1_notR (mem_singleton.mp h1 ▸ (mem_filter.mp (mem_inter.mp h2).2).1)
    · exact notMem_empty _ h1
  have hd_U0c_R1 : Disjoint U0_cov (Q_cov6 ∩ R1) := Finset.disjoint_left.mpr fun x h1 h2 => by
    dsimp only [U0_cov] at h1; split_ifs at h1 with h
    · exact hs1_notR (mem_singleton.mp h1 ▸ (mem_filter.mp (mem_inter.mp h2).2).1)
    · exact notMem_empty _ h1
  have hd_Qc_01 : Disjoint (Q_cov6 ∩ R0) (Q_cov6 ∩ R1) := hdisj_R01.mono inter_subset_right inter_subset_right
  have hd_U0o_R0 : Disjoint U0_oth (Q_oth6 ∩ R0) := Finset.disjoint_left.mpr fun x h1 h2 => by
    dsimp only [U0_oth] at h1; split_ifs at h1 with h
    · exact hs1_notR (mem_singleton.mp h1 ▸ (mem_filter.mp (mem_inter.mp h2).2).1)
    · exact notMem_empty _ h1
  have hd_U0o_R1 : Disjoint U0_oth (Q_oth6 ∩ R1) := Finset.disjoint_left.mpr fun x h1 h2 => by
    dsimp only [U0_oth] at h1; split_ifs at h1 with h
    · exact hs1_notR (mem_singleton.mp h1 ▸ (mem_filter.mp (mem_inter.mp h2).2).1)
    · exact notMem_empty _ h1
  have hd_Qo_01 : Disjoint (Q_oth6 ∩ R0) (Q_oth6 ∩ R1) := hdisj_R01.mono inter_subset_right inter_subset_right
  have hQc_card_part : Q_cov6.card = u0q + (Q_cov6 ∩ R0).card + q_r1_cov := by
    conv_lhs => rw [hQc_part]
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_U0c_R1, hd_Qc_01⟩),
      card_union_of_disjoint hd_U0c_R0, hU0c_card]
  have hQo_card_part : Q_oth6.card = U0_oth.card + (Q_oth6 ∩ R0).card + q_r1_oth := by
    conv_lhs => rw [hQo_part]
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_U0o_R1, hd_Qo_01⟩),
      card_union_of_disjoint hd_U0o_R0]
  have hebq_le_sR0 : eb_qcov + s * (q_r1_cov + u0q) ≤ s * Q_cov6.card := by
    have h1 : eb_qcov ≤ s * (Q_cov6 ∩ R0).card := by
      show ∑ c ∈ C_reach, ((Q_cov6 ∩ R0).filter fun x => ∃ e ∈ N_base c, x ∈ e).card ≤ _
      calc ∑ c ∈ C_reach, ((Q_cov6 ∩ R0).filter fun x => ∃ e ∈ N_base c, x ∈ e).card
          ≤ ∑ _c ∈ C_reach, (Q_cov6 ∩ R0).card := sum_le_sum fun _ _ => card_le_card (filter_subset _ _)
        _ = s * (Q_cov6 ∩ R0).card := by rw [sum_const, smul_eq_mul]
    have hmul : s * (Q_cov6 ∩ R0).card + s * (q_r1_cov + u0q) = s * Q_cov6.card := by
      rw [← mul_add, show (Q_cov6 ∩ R0).card + (q_r1_cov + u0q) = Q_cov6.card by omega]
    omega
  have hsmc_le_s : smc ≤ s * Q_cov6.card := by
    show ∑ c ∈ C_reach, _ ≤ _
    calc ∑ c ∈ C_reach, (Q_cov6.filter fun x => ∃ e ∈ N_nonBase c, x ∈ e).card
        ≤ ∑ _c ∈ C_reach, Q_cov6.card := sum_le_sum fun _ _ => card_le_card (filter_subset _ _)
      _ = s * Q_cov6.card := by rw [sum_const, smul_eq_mul]
  have hsmo_le_s : smo ≤ s * Q_oth6.card := by
    show ∑ c ∈ C_reach, _ ≤ _
    calc ∑ c ∈ C_reach, (Q_oth6.filter fun x => ∃ e ∈ N_nonBase c, x ∈ e).card
        ≤ ∑ _c ∈ C_reach, Q_oth6.card := sum_le_sum fun _ _ => card_le_card (filter_subset _ _)
      _ = s * Q_oth6.card := by rw [sum_const, smul_eq_mul]
  -- Prove min_cov ≤ smc + eb_qcov!
  have hmin_cov_le : min_cov ≤ smc + eb_qcov := by
    by_cases h11 : W0 = 1 ∧ is_s1 = true
    · simp [min_cov, h11]
    · simp only [min_cov, h11, ↓reduceIte]
      have hsmc_p : smc = (∑ x ∈ U0_cov, m_nb x) + (∑ x ∈ Q_cov6 ∩ R0, m_nb x) + (∑ x ∈ Q_cov6 ∩ R1, m_nb x) := by
        rw [hsmc_eq]; conv_lhs => rw [hQc_part]
        rw [sum_union (disjoint_union_left.mpr ⟨hd_U0c_R1, hd_Qc_01⟩), sum_union hd_U0c_R0]
      rw [hsmc_p, hebq_eq]
      have hU0_lb : u0q * u0_mc ≤ ∑ x ∈ U0_cov, m_nb x := by
        by_cases h : W0 = 1 ∧ !is_s1 ∧ u0c ≤ 2 ∧ s1 ∈ Q_cov6
        · have hu0q1 : u0q = 1 := if_pos h
          have hUc_eq : U0_cov = {s1} := if_pos h
          rw [hu0q1, one_mul, hUc_eq, sum_singleton]
          have hne : v_i ≠ s1 := fun heq => by simp [is_s1, heq] at h
          have hlb := hcov_lb s1 h.2.2.2
          have hm_eb0 : m_eb s1 = 0 := by have := hm_eb_le s1; omega
          have hd3s1 : (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card = u0c := by
            have : u0c = min 3 (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card := by simp [hu0c_def, h.1, hne]
            omega
          have hm_U_ub : m_U s1 ≤ u0_deg_eff := by
            have h1 := hm_U_le s1; have hd4 := hW0_1_s1 h.1
            have hub : u0_in_Q6_ub = 1 := if_pos ⟨h.1, h.2.1, h.2.2.1⟩
            by_cases hmb1 : has_lemB && modeB == 1
            · simp only [has_lemB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmb1
              have h2 := hm_U_le_u0 h.1 hne hmb1.1.1.2 hmb1.1.2 hmb1.2
              simp only [u0_deg_eff, hub, ↓reduceIte, has_lemB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                h.1, h.2.1, hmb1.1.1.2, hmb1.1.2, hmb1.2, and_self]; omega
            · simp only [u0_deg_eff, hub, ↓reduceIte, hmb1, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]; omega
          simp only [u0_mc, hu0q1, ↓reduceIte]; omega
        · have hu0q0 : u0q = 0 := if_neg h
          rw [hu0q0, zero_mul]; exact Nat.zero_le _
      have hR0_lb : (Q_cov6 ∩ R0).card * (s - 1) ≤ (∑ x ∈ Q_cov6 ∩ R0, m_nb x) + ∑ x ∈ Q_cov6 ∩ R0, m_eb x := by
        rw [← sum_add_distrib]
        calc (Q_cov6 ∩ R0).card * (s - 1) = ∑ _x ∈ Q_cov6 ∩ R0, (s - 1) := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ x ∈ Q_cov6 ∩ R0, (m_nb x + m_eb x) := sum_le_sum fun x hx => by
              have hlb := hcov_lb x (mem_inter.mp hx).1
              have hmU := hm_U_le x
              have hd4 := hR_W1 x (mem_filter.mp (mem_inter.mp hx).2).1
              have hd3 := (mem_filter.mp (mem_inter.mp hx).2).2
              omega
      have hR1_lb : q_r1_cov * (s - 2) ≤ ∑ x ∈ Q_cov6 ∩ R1, m_nb x := by
        calc q_r1_cov * (s - 2) = ∑ _x ∈ Q_cov6 ∩ R1, (s - 2) := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ x ∈ Q_cov6 ∩ R1, m_nb x := sum_le_sum fun x hx => by
              have hlb := hcov_lb x (mem_inter.mp hx).1
              have hmU := hm_U_le x
              have hd4 := hR_W1 x (mem_filter.mp (mem_inter.mp hx).2).1
              have hd3 := (mem_filter.mp (mem_inter.mp hx).2).2
              have hdeg0 := hQR1_deg0 x (mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩)
              have hmeb0 : m_eb x = 0 := by have := hm_eb_le x; omega
              omega
      have hsub_eq : Q_cov6.card - q_r1_cov - u0q = (Q_cov6 ∩ R0).card := by omega
      rw [hsub_eq]
      clear * - hU0_lb hR0_lb hR1_lb; omega
  -- Case W0 = 1 ∧ is_s1:
  have hcase11 : W0 = 1 ∧ is_s1 = true → Q_6.card = 0 ∧ q_r1_cov = 0 ∧ q_r1_oth = 0 ∧ smc = 0 ∧ min_cov = 0 ∧ smo = 0 := by
    rintro ⟨hW01, his⟩
    have hQ0 : Q = ∅ := hQ_W1_is_s1 hW01 (of_decide_eq_true his)
    have hQ60 : Q_6 = ∅ := by simp [Q_6, hQ0]
    have hQc0 : Q_cov6 = ∅ := by simp [Q_cov6, hQ60]
    have hQo0 : Q_oth6 = ∅ := by simp [Q_oth6, hQ60]
    refine ⟨by simp [hQ60], by simp [q_r1_cov, hQc0], by simp [q_r1_oth, hQo0],
      by simp [smc, hQc0], by simp [min_cov, hW01, his], by simp [smo, hQo0]⟩
  refine ⟨hQ6_part, hQc_le_q, hu0q_q, hu0_feas, hmin_cov_le, hebq_le_2seb, hebq_le_sum_deb,
    hebq_le_sR0, hsmc_le_s, hsmo_le_s, hQR1_deg0, hcase11, ?_⟩
  -- Case ¬ (W0 = 1 ∧ is_s1):
  intro hnot11
  -- Per-vertex cap bounds for R0 and R1 and u0!
  have hm_nb_R1_cov : ∀ x ∈ Q_cov6 ∩ R1, m_nb x = 0 := fun x hx => by
    have h1 := hm_nb_le_need x (mem_inter.mp (mem_inter.mp hx).1).1
    have hrem := hQR1_rem x (mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩)
    have hxA : x ∈ A_cov := (mem_inter.mp (mem_inter.mp hx).1).2
    simp only [hxA, ↓reduceIte] at h1; omega
  have hm_nb_R1_oth : ∀ x ∈ Q_oth6 ∩ R1, m_nb x ≤ 1 := fun x hx => by
    have h1 := hm_nb_le_need x (mem_sdiff.mp (mem_inter.mp hx).1).1
    have hrem := hQR1_rem x (mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩)
    omega
  have hm_nb_R0_cov : ∀ x ∈ Q_cov6 ∩ R0, m_nb x ≤ c_r0_cov ∧ m_nb x + 1 + deg_eb x ≤ 3 := fun x hx => by
    have h1 := hm_nb_le_need x (mem_inter.mp (mem_inter.mp hx).1).1
    have hrem := hR0_rem x (mem_inter.mp hx).2
    have hxA : x ∈ A_cov := (mem_inter.mp (mem_inter.mp hx).1).2
    simp only [hxA, ↓reduceIte] at h1
    refine ⟨?_, by omega⟩
    by_cases his : is_s1 = true
    · simp only [c_r0_cov, his, ↓reduceIte]; omega
    · have hne : v_i ≠ s1 := fun h => by simp [is_s1, h] at his
      have hord := hQ_R_ord hne x (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp (mem_inter.mp hx).1).1).1, (mem_filter.mp (mem_inter.mp hx).2).1⟩)
      simp only [c_r0_cov, his, Bool.false_eq_true, ↓reduceIte]; omega
  have hm_nb_R0_oth : ∀ x ∈ Q_oth6 ∩ R0, m_nb x ≤ c_r0_oth ∧ m_nb x + deg_eb x ≤ 3 := fun x hx => by
    have h1 := hm_nb_le_need x (mem_sdiff.mp (mem_inter.mp hx).1).1
    have hrem := hR0_rem x (mem_inter.mp hx).2
    have h7 := hQ_sub_Pact x (mem_filter.mp (mem_sdiff.mp (mem_inter.mp hx).1).1).1
    refine ⟨?_, by omega⟩
    by_cases his : is_s1 = true
    · simp only [c_r0_oth, his, ↓reduceIte]; omega
    · have hne : v_i ≠ s1 := fun h => by simp [is_s1, h] at his
      have hord := hQ_R_ord hne x (mem_inter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_inter.mp hx).1).1).1, (mem_filter.mp (mem_inter.mp hx).2).1⟩)
      simp only [c_r0_oth, his, Bool.false_eq_true, ↓reduceIte]; omega
  have hm_nb_u0_cov : ∑ x ∈ U0_cov, m_nb x ≤ u0_cc := by
    by_cases h : W0 = 1 ∧ !is_s1 ∧ u0c ≤ 2 ∧ s1 ∈ Q_cov6
    · have hu0q1 : u0q = 1 := if_pos h
      have hUc_eq : U0_cov = {s1} := if_pos h
      rw [hUc_eq, sum_singleton]
      have hne : v_i ≠ s1 := fun heq => by simp [is_s1, heq] at h
      have hle_s : m_nb s1 ≤ s := card_le_card (filter_subset _ _)
      have h1 := hm_nb_le_need s1 (mem_inter.mp h.2.2.2).1
      have hrem := hs1_rem h.1
      have hs1A : s1 ∈ A_cov := (mem_inter.mp h.2.2.2).2
      have hd3s1 : (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card = u0c := by
        have : u0c = min 3 (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card := by simp [hu0c_def, h.1, hne]
        omega
      have hub : u0_in_Q6_ub = 1 := if_pos ⟨h.1, h.2.1, h.2.2.1⟩
      have hle_nd : m_nb s1 ≤ u0_nd_eff - 1 := by
        by_cases hmb0 : has_lemB && modeB == 0
        · have hnd_eq : u0_nd_eff = 6 - 2 * u0c - 1 := by simp [u0_nd_eff, hub, hmb0]
          simp only [has_lemB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmb0
          rw [if_pos hs1A, if_pos ⟨rfl, h.1, hne, hmb0.1.1.2, hmb0.1.2, hmb0.2⟩] at h1
          rw [hnd_eq]; omega
        · have hnd_eq : u0_nd_eff = 6 - 2 * u0c := by simp [u0_nd_eff, hub, hmb0]
          have hnot0 : ¬ (s1 = s1 ∧ W0 = 1 ∧ v_i ≠ s1 ∧ d3v = 0 ∧ u0c ≤ 1 ∧ modeB = 0) := by
            intro h'; apply hmb0
            simp only [has_lemB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
            exact ⟨⟨⟨⟨h'.2.1, h.2.1⟩, h'.2.2.2.1⟩, h'.2.2.2.2.1⟩, h'.2.2.2.2.2⟩
          rw [if_pos hs1A, if_neg hnot0, add_zero] at h1
          rw [hnd_eq]; omega
      simp only [u0_cc, hu0q1, ↓reduceIte]; omega
    · have hUc_eq : U0_cov = ∅ := if_neg h
      rw [hUc_eq, sum_empty]; exact Nat.zero_le _
  have hm_nb_u0_oth : ∑ x ∈ U0_oth, m_nb x ≤ u0_co := by
    by_cases h : W0 = 1 ∧ !is_s1 ∧ u0c ≤ 2 ∧ s1 ∈ Q_oth6
    · have hUo_eq : U0_oth = {s1} := if_pos h
      rw [hUo_eq, sum_singleton]
      have hne : v_i ≠ s1 := fun heq => by simp [is_s1, heq] at h
      have hs1_not_Qc : s1 ∉ Q_cov6 := fun hc => (mem_sdiff.mp h.2.2.2).2 (mem_inter.mp hc).2
      have hu0q0 : u0q = 0 := if_neg (fun h' => hs1_not_Qc h'.2.2.2)
      have hub : u0_in_Q6_ub = 1 := if_pos ⟨h.1, h.2.1, h.2.2.1⟩
      have hle_s : m_nb s1 ≤ s := card_le_card (filter_subset _ _)
      have h1 := hm_nb_le_need s1 (mem_sdiff.mp h.2.2.2).1
      have hrem := hs1_rem h.1
      have hs1_notA : s1 ∉ A_cov := (mem_sdiff.mp h.2.2.2).2
      have hd3s1 : (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card = u0c := by
        have : u0c = min 3 (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card := by simp [hu0c_def, h.1, hne]
        omega
      have hle_nd : m_nb s1 ≤ u0_nd_eff := by
        by_cases hmb0 : has_lemB && modeB == 0
        · have hnd_eq : u0_nd_eff = 6 - 2 * u0c - 1 := by simp [u0_nd_eff, hub, hmb0]
          simp only [has_lemB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmb0
          rw [if_neg hs1_notA, add_zero, if_pos ⟨rfl, h.1, hne, hmb0.1.1.2, hmb0.1.2, hmb0.2⟩] at h1
          rw [hnd_eq]; omega
        · have hnd_eq : u0_nd_eff = 6 - 2 * u0c := by simp [u0_nd_eff, hub, hmb0]
          have hnot0 : ¬ (s1 = s1 ∧ W0 = 1 ∧ v_i ≠ s1 ∧ d3v = 0 ∧ u0c ≤ 1 ∧ modeB = 0) := by
            intro h'; apply hmb0
            simp only [has_lemB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
            exact ⟨⟨⟨⟨h'.2.1, h.2.1⟩, h'.2.2.2.1⟩, h'.2.2.2.2.1⟩, h'.2.2.2.2.2⟩
          rw [if_neg hs1_notA, add_zero, if_neg hnot0, add_zero] at h1
          rw [hnd_eq]; omega
      simp only [u0_co, hub, hu0q0, and_self, ↓reduceIte]; omega
    · have hUo_eq : U0_oth = ∅ := if_neg h
      rw [hUo_eq, sum_empty]; exact Nat.zero_le _
  -- U0_oth cardinality bounds!
  have hU0o_lb : u0_in_Q6_lb - u0q ≤ U0_oth.card := by
    by_cases h1 : W0 = 1 ∧ !is_s1 ∧ u0c ≤ 1
    · have hne : v_i ≠ s1 := fun h => by simp [is_s1, h] at h1
      obtain ⟨hs1Q, hs1rem6⟩ := hu0_in_Q6_le1 h1.1 hne h1.2.2
      have hs1Q6 : s1 ∈ Q_6 := mem_filter.mpr ⟨hs1Q, hs1rem6⟩
      by_cases hs1A : s1 ∈ A_cov
      · have hu0q1 : u0q = 1 := if_pos ⟨h1.1, h1.2.1, by omega, mem_inter.mpr ⟨hs1Q6, hs1A⟩⟩
        have hlb1 : u0_in_Q6_lb = 1 := if_pos h1
        rw [hlb1, hu0q1]; omega
      · have hu0q0 : u0q = 0 := if_neg (fun h' => hs1A (mem_inter.mp h'.2.2.2).2)
        have hlb1 : u0_in_Q6_lb = 1 := if_pos h1
        have hUo1 : U0_oth = {s1} := if_pos ⟨h1.1, h1.2.1, by omega, mem_sdiff.mpr ⟨hs1Q6, hs1A⟩⟩
        rw [hlb1, hu0q0, hUo1, card_singleton]
    · have hlb_eq : u0_in_Q6_lb = u0q := if_neg h1
      rw [hlb_eq]; omega
  have hU0_sum_ub : u0q + U0_oth.card ≤ u0_in_Q6_ub := by
    by_cases hub : W0 = 1 ∧ !is_s1 ∧ u0c ≤ 2
    · have hub1 : u0_in_Q6_ub = 1 := if_pos hub
      rw [hub1]
      by_cases hs1A : s1 ∈ A_cov
      · have hUo0 : U0_oth = ∅ := if_neg (fun h => (mem_sdiff.mp h.2.2.2).2 hs1A)
        rw [hUo0, card_empty, add_zero]
        dsimp only [u0q]; split_ifs <;> omega
      · have hu0q0 : u0q = 0 := if_neg (fun h => hs1A (mem_inter.mp h.2.2.2).2)
        rw [hu0q0, zero_add]; dsimp only [U0_oth]; split_ifs <;> simp
    · have hub0 : u0_in_Q6_ub = 0 := if_neg hub
      have hu0q0 : u0q = 0 := if_neg (fun h => hub ⟨h.1, h.2.1, h.2.2.1⟩)
      have hUo0 : U0_oth = ∅ := if_neg (fun h => hub ⟨h.1, h.2.1, h.2.2.1⟩)
      rw [hub0, hu0q0, hUo0, card_empty]
  -- Count Q_cov6 ∩ R ⊆ R_unadj!
  have hQcR_le_runadj : (Q_cov6 ∩ R0).card + q_r1_cov ≤ r_unadj := by
    let R_unadj := (R.erase v_i).filter fun w => ({v_i, w} : Block13) ∉ E_bad
    have hsub : (Q_cov6 ∩ R0) ∪ (Q_cov6 ∩ R1) ⊆ R_unadj := fun x hx => by
      have hxQc : x ∈ Q_cov6 := by rcases mem_union.mp hx with h | h <;> exact (mem_inter.mp h).1
      have hxR : x ∈ R := by rcases mem_union.mp hx with h | h <;> exact (mem_filter.mp (mem_inter.mp h).2).1
      have hne : x ≠ v_i := fun h => hvi_notQ (h ▸ (mem_filter.mp (mem_inter.mp hxQc).1).1)
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hxR⟩, hAc_no_eb x (mem_inter.mp hxQc).2⟩
    have hle := card_le_card hsub; rw [card_union_of_disjoint hd_Qc_01] at hle
    by_cases his : is_s1 = true
    · have hleR : R_unadj.card ≤ R.card := (card_le_card (filter_subset _ _)).trans (card_le_card (erase_subset _ _))
      simp only [r_unadj, his, ↓reduceIte]; omega
    · have hne : v_i ≠ s1 := fun h => by simp [is_s1, h] at his
      have hvR : v_i ∈ R := hvi_mem.elim (fun h => absurd h hne) id
      let Neb_vi := (R.erase v_i).filter fun w => ({v_i, w} : Block13) ∈ E_bad
      have hNeb_card : Neb_vi.card = debv := by
        refine Finset.card_bij (fun w _ => ({v_i, w} : Block13)) ?_ ?_ ?_
        · intro w hw; exact mem_filter.mpr ⟨(mem_filter.mp hw).2, mem_insert_self _ _⟩
        · intro w1 hw1 w2 hw2 heq
          have hne1 : w1 ≠ v_i := (mem_erase.mp (mem_filter.mp hw1).1).1
          have hm : w1 ∈ ({v_i, w2} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
          simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exact absurd h hne1; exact h
        · intro e he; obtain ⟨heE, hve⟩ := mem_filter.mp he
          have heE' : e ∈ Finset.univ.biUnion N_base := heE; rw [hNb_eq] at heE'
          obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp (mem_filter.mp heE').1).2
          have heR := (mem_filter.mp heE').2.1
          simp only [mem_insert, mem_singleton] at hve
          rcases hve with rfl | rfl
          · exact ⟨b, mem_filter.mpr ⟨mem_erase.mpr ⟨hab.symm, heR (by simp)⟩, heE⟩, rfl⟩
          · exact ⟨a, mem_filter.mpr ⟨mem_erase.mpr ⟨hab, heR (by simp)⟩, pair_comm v_i a ▸ heE⟩, pair_comm _ _⟩
      have hd_rn : Disjoint R_unadj Neb_vi := Finset.disjoint_left.mpr fun w h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
      have hu_rn : R_unadj ∪ Neb_vi = R.erase v_i := by
        ext w; simp only [R_unadj, Neb_vi, mem_union, mem_filter]
        exact ⟨fun h => h.elim (fun x => x.1) (fun x => x.1),
          fun hw => by by_cases he : ({v_i, w} : Block13) ∈ E_bad; exact Or.inr ⟨hw, he⟩; exact Or.inl ⟨hw, he⟩⟩
      have hc := card_union_of_disjoint hd_rn; rw [hu_rn, card_erase_of_mem hvR, hNeb_card] at hc
      simp only [r_unadj, his, Bool.false_eq_true, ↓reduceIte]; omega
  -- Count Q_6 ∩ R0 ≤ r0_rem and Q_6 ∩ R1 ≤ r1_rem!
  have hQ6R0_le : (Q_cov6 ∩ R0).card + (Q_oth6 ∩ R0).card ≤ r0_rem := by
    have hd : Disjoint (Q_cov6 ∩ R0) (Q_oth6 ∩ R0) := Finset.disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_inter.mp (mem_inter.mp h1).1).2
    have hsub : (Q_cov6 ∩ R0) ∪ (Q_oth6 ∩ R0) ⊆ R0.erase v_i := fun x hx => by
      have hxQ : x ∈ Q := by rcases mem_union.mp hx with h | h; exact (mem_filter.mp (mem_inter.mp (mem_inter.mp h).1).1).1; exact (mem_filter.mp (mem_sdiff.mp (mem_inter.mp h).1).1).1
      have hxR0 : x ∈ R0 := by rcases mem_union.mp hx with h | h <;> exact (mem_inter.mp h).2
      exact mem_erase.mpr ⟨fun h => hvi_notQ (h ▸ hxQ), hxR0⟩
    have hle := card_le_card hsub; rw [card_union_of_disjoint hd] at hle
    by_cases hv0 : (!is_s1 && d3v == 0) = true
    · simp only [r0_rem, hv0, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hv0
      have hne : v_i ≠ s1 := fun h => by simp [is_s1, h] at hv0
      have hvR0 : v_i ∈ R0 := mem_filter.mpr ⟨hvi_mem.elim (fun h => absurd h hne) id, hv0.2⟩
      rw [card_erase_of_mem hvR0] at hle; exact hle
    · dsimp only [r0_rem]; rw [if_neg hv0, Nat.sub_zero]
      exact hle.trans (card_le_card (erase_subset _ _))
  have hQ6R1_le : q_r1_cov + q_r1_oth ≤ r1_rem := by
    have hd : Disjoint (Q_cov6 ∩ R1) (Q_oth6 ∩ R1) := Finset.disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_inter.mp (mem_inter.mp h1).1).2
    have hsub : (Q_cov6 ∩ R1) ∪ (Q_oth6 ∩ R1) ⊆ R1.erase v_i := fun x hx => by
      have hxQ : x ∈ Q := by rcases mem_union.mp hx with h | h; exact (mem_filter.mp (mem_inter.mp (mem_inter.mp h).1).1).1; exact (mem_filter.mp (mem_sdiff.mp (mem_inter.mp h).1).1).1
      have hxR1 : x ∈ R1 := by rcases mem_union.mp hx with h | h <;> exact (mem_inter.mp h).2
      exact mem_erase.mpr ⟨fun h => hvi_notQ (h ▸ hxQ), hxR1⟩
    have hle := card_le_card hsub; rw [card_union_of_disjoint hd] at hle
    by_cases hv1 : (!is_s1 && d3v == 1) = true
    · simp only [r1_rem, hv1, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hv1
      have hne : v_i ≠ s1 := fun h => by simp [is_s1, h] at hv1
      have hvR1 : v_i ∈ R1 := mem_filter.mpr ⟨hvi_mem.elim (fun h => absurd h hne) id, hv1.2⟩
      rw [card_erase_of_mem hvR1] at hle; exact hle
    · dsimp only [r1_rem]; rw [if_neg hv1, Nat.sub_zero]
      exact hle.trans (card_le_card (erase_subset _ _))
  -- Cap bounds on smc and smo!
  have hcap_cov : smc + q_r1_cov * c_r0_cov + u0q * c_r0_cov ≤ Q_cov6.card * c_r0_cov + u0_cc := by
    rw [hsmc_eq]; conv_lhs => rw [hQc_part]
    rw [sum_union (disjoint_union_left.mpr ⟨hd_U0c_R1, hd_Qc_01⟩), sum_union hd_U0c_R0]
    have hR0_s : ∑ x ∈ Q_cov6 ∩ R0, m_nb x ≤ (Q_cov6 ∩ R0).card * c_r0_cov := by
      calc ∑ x ∈ Q_cov6 ∩ R0, m_nb x ≤ ∑ _x ∈ Q_cov6 ∩ R0, c_r0_cov := sum_le_sum fun x hx => (hm_nb_R0_cov x hx).1
        _ = (Q_cov6 ∩ R0).card * c_r0_cov := by rw [sum_const, smul_eq_mul]
    have hR1_s : ∑ x ∈ Q_cov6 ∩ R1, m_nb x = 0 := sum_eq_zero hm_nb_R1_cov
    have hmul : (Q_cov6 ∩ R0).card * c_r0_cov + q_r1_cov * c_r0_cov + u0q * c_r0_cov = Q_cov6.card * c_r0_cov := by
      rw [← add_mul, ← add_mul, show (Q_cov6 ∩ R0).card + q_r1_cov + u0q = Q_cov6.card by omega]
    omega
  have hcap_oth : if is_s1 then smo + q_r1_oth * 2 ≤ Q_oth6.card * 3
      else if W0 = 1 ∧ u0c ≤ 1 then
        smo + q_r1_oth * (c_r0_oth - 1) + (1 - u0q) * c_r0_oth ≤ Q_oth6.card * c_r0_oth + u0_co
      else
        smo + q_r1_oth * (c_r0_oth - 1) ≤ Q_oth6.card * c_r0_oth + (u0_co - c_r0_oth) := by
    have hbase : smo ≤ (∑ x ∈ U0_oth, m_nb x) + (Q_oth6 ∩ R0).card * c_r0_oth + q_r1_oth := by
      rw [hsmo_eq]; conv_lhs => rw [hQo_part]
      rw [sum_union (disjoint_union_left.mpr ⟨hd_U0o_R1, hd_Qo_01⟩), sum_union hd_U0o_R0]
      have hR0_s : ∑ x ∈ Q_oth6 ∩ R0, m_nb x ≤ (Q_oth6 ∩ R0).card * c_r0_oth := by
        calc ∑ x ∈ Q_oth6 ∩ R0, m_nb x ≤ ∑ _x ∈ Q_oth6 ∩ R0, c_r0_oth := sum_le_sum fun x hx => (hm_nb_R0_oth x hx).1
          _ = (Q_oth6 ∩ R0).card * c_r0_oth := by rw [sum_const, smul_eq_mul]
      have hR1_s : ∑ x ∈ Q_oth6 ∩ R1, m_nb x ≤ q_r1_oth := by
        calc ∑ x ∈ Q_oth6 ∩ R1, m_nb x ≤ ∑ _x ∈ Q_oth6 ∩ R1, 1 := sum_le_sum hm_nb_R1_oth
          _ = q_r1_oth := by rw [sum_const, smul_eq_mul, mul_one]
      omega
    have hc_ge1 : 1 ≤ c_r0_oth := by
      by_cases his : is_s1 = true
      · simp [c_r0_oth, his]
      · simp only [c_r0_oth, his, Bool.false_eq_true, ↓reduceIte]; omega
    split_ifs with his h11'
    · have hU0o_0 : U0_oth = ∅ := if_neg (fun h => by simp [his] at h)
      have hc3 : c_r0_oth = 3 := by simp [c_r0_oth, his]
      rw [hU0o_0, sum_empty] at hbase; rw [hU0o_0, card_empty] at hQo_card_part; rw [hc3] at hbase; omega
    · have hUo_eq : U0_oth.card = 1 - u0q := by
        have hlb1 : u0_in_Q6_lb = 1 := if_pos ⟨h11'.1, by simp [his], h11'.2⟩
        have hub1 : u0_in_Q6_ub = 1 := if_pos ⟨h11'.1, by simp [his], by omega⟩
        omega
      have hmul : (Q_oth6 ∩ R0).card * c_r0_oth + q_r1_oth * c_r0_oth + (1 - u0q) * c_r0_oth = Q_oth6.card * c_r0_oth := by
        rw [← add_mul, ← add_mul, show (Q_oth6 ∩ R0).card + q_r1_oth + (1 - u0q) = Q_oth6.card by omega]
      have hmul1 : q_r1_oth * (c_r0_oth - 1) + q_r1_oth = q_r1_oth * c_r0_oth := by
        rcases c_r0_oth with _ | k
        · omega
        · simp [Nat.mul_succ]
      omega
    · have hUo_le1 : U0_oth.card ≤ 1 := by dsimp only [U0_oth]; split_ifs <;> simp
      by_cases hUo1 : U0_oth.card = 1
      · have hmul : (Q_oth6 ∩ R0).card * c_r0_oth + q_r1_oth * c_r0_oth + c_r0_oth = Q_oth6.card * c_r0_oth := by
          rw [show Q_oth6.card = (Q_oth6 ∩ R0).card + q_r1_oth + 1 by omega]; ring
        have hmul1 : q_r1_oth * (c_r0_oth - 1) + q_r1_oth = q_r1_oth * c_r0_oth := by
          rcases c_r0_oth with _ | k; omega; simp [Nat.mul_succ]
        omega
      · have hUo0 : U0_oth = ∅ := card_eq_zero.mp (by omega)
        rw [hUo0, sum_empty] at hbase; rw [hUo0, card_empty] at hQo_card_part
        have hmul : (Q_oth6 ∩ R0).card * c_r0_oth + q_r1_oth * c_r0_oth = Q_oth6.card * c_r0_oth := by
          rw [← add_mul, show (Q_oth6 ∩ R0).card + q_r1_oth = Q_oth6.card by omega]
        have hmul1 : q_r1_oth * (c_r0_oth - 1) + q_r1_oth = q_r1_oth * c_r0_oth := by
          rcases c_r0_oth with _ | k; omega; simp [Nat.mul_succ]
        omega
  -- Combined cc_tot bound when r0 + r1 ≤ 4!
  have hcc_tot : r0 + r1 ≤ 4 →
      smc + smo + Q_cov6.card + sum_deb_r0 ≤
        u0_cc + u0_co + u0q + 3 * r0_rem + debv_in_r0 + q_r1_cov + q_r1_oth := by
    intro hle4
    have hsmc_p : smc = (∑ x ∈ U0_cov, m_nb x) + (∑ x ∈ Q_cov6 ∩ R0, m_nb x) + (∑ x ∈ Q_cov6 ∩ R1, m_nb x) := by
      rw [hsmc_eq]; conv_lhs => rw [hQc_part]
      rw [sum_union (disjoint_union_left.mpr ⟨hd_U0c_R1, hd_Qc_01⟩), sum_union hd_U0c_R0]
    have hsmo_p : smo = (∑ x ∈ U0_oth, m_nb x) + (∑ x ∈ Q_oth6 ∩ R0, m_nb x) + (∑ x ∈ Q_oth6 ∩ R1, m_nb x) := by
      rw [hsmo_eq]; conv_lhs => rw [hQo_part]
      rw [sum_union (disjoint_union_left.mpr ⟨hd_U0o_R1, hd_Qo_01⟩), sum_union hd_U0o_R0]
    have hR1_c0 : ∑ x ∈ Q_cov6 ∩ R1, m_nb x = 0 := sum_eq_zero hm_nb_R1_cov
    have hR1_o1 : ∑ x ∈ Q_oth6 ∩ R1, m_nb x ≤ q_r1_oth :=
      (sum_le_sum hm_nb_R1_oth).trans (by rw [sum_const, smul_eq_mul, mul_one])
    -- Partition R0_rem := (if !is_s1 && d3v == 0 then R0.erase v_i else R0) into Q_cov6 ∩ R0, Q_oth6 ∩ R0, and the rest!
    let R0_rem : Finset (Fin 13) := if !is_s1 && d3v == 0 then R0.erase v_i else R0
    have hR0_rem_card : R0_rem.card = r0_rem := by
      by_cases hv0 : (!is_s1 && d3v == 0) = true
      · simp only [R0_rem, r0_rem, hv0, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hv0
        have hne : v_i ≠ s1 := fun h => by simp [is_s1, h] at hv0
        exact card_erase_of_mem (mem_filter.mpr ⟨hvi_mem.elim (fun h => absurd h hne) id, hv0.2⟩)
      · dsimp only [R0_rem, r0_rem]; rw [if_neg hv0, if_neg hv0, Nat.sub_zero]
    have hsum_R0_split : sum_deb_r0 = (∑ x ∈ R0_rem, deg_eb x) + debv_in_r0 := by
      by_cases hv0 : (!is_s1 && d3v == 0) = true
      · simp only [R0_rem, debv_in_r0, hv0, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hv0
        have hne : v_i ≠ s1 := fun h => by simp [is_s1, h] at hv0
        have hvR0 : v_i ∈ R0 := mem_filter.mpr ⟨hvi_mem.elim (fun h => absurd h hne) id, hv0.2⟩
        have h := add_sum_erase R0 deg_eb hvR0; change debv + ∑ x ∈ R0.erase v_i, deg_eb x = sum_deb_r0 at h; omega
      · simp [R0_rem, debv_in_r0, hv0, sum_deb_r0]
    have hd_co_R0 : Disjoint (Q_cov6 ∩ R0) (Q_oth6 ∩ R0) := Finset.disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_inter.mp (mem_inter.mp h1).1).2
    have hsub_R0 : (Q_cov6 ∩ R0) ∪ (Q_oth6 ∩ R0) ⊆ R0_rem := fun x hx => by
      have hxQ : x ∈ Q := by rcases mem_union.mp hx with h | h; exact (mem_filter.mp (mem_inter.mp (mem_inter.mp h).1).1).1; exact (mem_filter.mp (mem_sdiff.mp (mem_inter.mp h).1).1).1
      have hxR0 : x ∈ R0 := by rcases mem_union.mp hx with h | h <;> exact (mem_inter.mp h).2
      dsimp only [R0_rem]; split_ifs; exact mem_erase.mpr ⟨fun h => hvi_notQ (h ▸ hxQ), hxR0⟩; exact hxR0
    have hsum_R0_le : (∑ x ∈ Q_cov6 ∩ R0, m_nb x) + (∑ x ∈ Q_oth6 ∩ R0, m_nb x) + (Q_cov6 ∩ R0).card +
        ∑ x ∈ R0_rem, deg_eb x ≤ 3 * r0_rem := by
      have hpart := (union_sdiff_of_subset hsub_R0).symm
      have hsd : ∑ x ∈ R0_rem, deg_eb x =
          (∑ x ∈ Q_cov6 ∩ R0, deg_eb x) + (∑ x ∈ Q_oth6 ∩ R0, deg_eb x) +
          ∑ x ∈ R0_rem \ ((Q_cov6 ∩ R0) ∪ (Q_oth6 ∩ R0)), deg_eb x := by
        conv_lhs => rw [hpart]
        rw [sum_union disjoint_sdiff_self_right, sum_union hd_co_R0]
      have h1 : (∑ x ∈ Q_cov6 ∩ R0, m_nb x) + (Q_cov6 ∩ R0).card + ∑ x ∈ Q_cov6 ∩ R0, deg_eb x ≤ 3 * (Q_cov6 ∩ R0).card := by
        have hs := sum_le_sum fun x hx => (hm_nb_R0_cov x hx).2
        rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_comm] at hs
        exact hs
      have h2 : (∑ x ∈ Q_oth6 ∩ R0, m_nb x) + ∑ x ∈ Q_oth6 ∩ R0, deg_eb x ≤ 3 * (Q_oth6 ∩ R0).card := by
        have hs := sum_le_sum fun x hx => (hm_nb_R0_oth x hx).2
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm] at hs; exact hs
      have h3 : ∑ x ∈ R0_rem \ ((Q_cov6 ∩ R0) ∪ (Q_oth6 ∩ R0)), deg_eb x ≤
          3 * (R0_rem \ ((Q_cov6 ∩ R0) ∪ (Q_oth6 ∩ R0))).card := by
        have hR0_le3' : r0 + r1 ≤ 4 → ∀ x ∈ R0, deg_eb x ≤ 3 := hR0_le3_of_le4
        have hs := sum_le_sum (s := R0_rem \ ((Q_cov6 ∩ R0) ∪ (Q_oth6 ∩ R0))) fun x hx => hR0_le3' hle4 x (by
          have hmem := (mem_sdiff.mp hx).1; dsimp only [R0_rem] at hmem; split_ifs at hmem
          exact (mem_erase.mp hmem).2; exact hmem)
        rw [sum_const, smul_eq_mul, mul_comm] at hs; exact hs
      have hcard_p := congrArg Finset.card hpart
      rw [card_union_of_disjoint disjoint_sdiff_self_right, card_union_of_disjoint hd_co_R0, hR0_rem_card] at hcard_p
      clear * - hsd h1 h2 h3 hcard_p; omega
    clear * - hsmc_p hsmo_p hR1_c0 hR1_o1 hsum_R0_split hsum_R0_le hQc_card_part hm_nb_u0_cov hm_nb_u0_oth; omega
  -- Case r0 + r1 ≥ 5 and 1 ≤ r0: R ∩ P_act = ∅ => Q_6 = ∅ (since W0 = 0 or u0c... wait: if r0+r1 ≥ 5 then R.card ≥ 5 so W1 ≥ 5 so W0 = 0!)
  have hR5_empty : 5 ≤ r0 + r1 → 1 ≤ r0 → Q_6.card = 0 := by
    intro hge5 hr0p
    have hle_R : r0 + r1 ≤ R.card := by
      rw [← card_union_of_disjoint hdisj_R01]; exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have hR5 : R.card = 5 := by omega
    have hW00 : W0 = 0 := hR5_W0 hR5
    have hR_eq5' : r0 + r1 = 5 → 1 ≤ r0 → (∀ x ∈ R0, deg_eb x = 4) ∧ (∀ y ∈ R1, 1 ≤ deg_eb y) := hR_eq5
    obtain ⟨hall0, hall1⟩ := hR_eq5' (by omega) hr0p
    rw [card_eq_zero]; ext x; simp only [notMem_empty, iff_false]; intro hxQ6
    rcases hQ6_mem_cases x hxQ6 with ⟨hW01, _, _, _⟩ | hxR0 | hxR1
    · omega
    · have h7 := hQ_sub_Pact x (mem_filter.mp hxQ6).1
      have hrem := hR0_rem x hxR0
      have h4 := hall0 x hxR0
      omega
    · have h0 := hQR1_deg0 x (mem_inter.mpr ⟨hxQ6, hxR1⟩)
      have h1 := hall1 x hxR1
      omega
  -- Feasibility bounds: s > 2 => q_r1_cov = 0, and s > 3 => Q_cov6.card = u0q!
  have hs_gt2 : 2 < s → q_r1_cov = 0 := by
    intro hs2; by_contra hne
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Q_cov6 ∩ R1).card)
    have hlb := hcov_lb x (mem_inter.mp hx).1
    have hmU := hm_U_le x
    have hd4 := hR_W1 x (mem_filter.mp (mem_inter.mp hx).2).1
    have hd3 := (mem_filter.mp (mem_inter.mp hx).2).2
    have hdeg0 := hQR1_deg0 x (mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩)
    have hmeb0 : m_eb x = 0 := by have := hm_eb_le x; omega
    have hmnb0 := hm_nb_R1_cov x hx
    omega
  have hs_gt3 : 3 < s → Q_cov6.card = u0q := by
    intro hs3
    have hr10 := hs_gt2 (by omega)
    have hr00 : (Q_cov6 ∩ R0).card = 0 := by
      by_contra hne
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Q_cov6 ∩ R0).card)
      have hlb := hcov_lb x (mem_inter.mp hx).1
      have hmU := hm_U_le x
      have hd4 := hR_W1 x (mem_filter.mp (mem_inter.mp hx).2).1
      have hd3 := (mem_filter.mp (mem_inter.mp hx).2).2
      have hmeb := hm_eb_le x
      have hmnb := (hm_nb_R0_cov x hx).2
      omega
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, hQ6R1_le, ?_, hcap_cov, hcap_oth,
    hcc_tot, hR5_empty, hs_gt2, hs_gt3⟩
  · clear * - hQc_card_part; omega
  · clear * - hQc_card_part hQcR_le_runadj; omega
  · clear * - hQo_card_part hU0o_lb; omega
  · clear * - hQc_card_part; omega
  · clear * - hQo_card_part hU0o_lb; omega
  · clear * - hQ6_part hQc_card_part hQo_card_part hU0_sum_ub hQ6R0_le; omega
end

section
open Finset E19H43Core
open scoped Classical

/-
# Summed color-class bounds, `rowsOf` bridge, and top-level `close_n4_6_W0_le1_k7`
-/

set_option maxHeartbeats 1600000 in
/-- Summed per-color bounds over `C_reach`, including block-count, `dpc`, `seb`, `su0h`,
blocking, convex `spr`, Lemma A, and the integer-color tightness row! -/
lemma summed_color_bounds (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (hL3_ge8 : 8 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc3_min : ∀ c3' : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 7, (colorU c3 c).card ^ 2 ≤ ∑ c : Fin 7, (colorU c3' c).card ^ 2)
    (N_base : Fin 7 → Finset Block13)
    (R : Finset (Fin 13))
    (hNb_subR : ∀ c, ∀ e ∈ N_base c, e ⊆ R)
    (Q : Finset (Fin 13)) (s1 v_i : Fin 13)
    (hs1_notR : s1 ∉ R)
    (hvi_mem : v_i = s1 ∨ v_i ∈ R)
    (W0 : ℕ) (hW0_eq : W0 = (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card)
    (hW0_1_s1 : W0 = 1 → (L.filter fun b => b.card = 4 ∧ s1 ∈ b).card = 0)
    (N : Fin 7 → Finset Block13)
    (hV : ValidOn L c3 N_base Q N)
    (hmin : ∀ N', ValidOn L c3 N_base Q N' → scoreN L v_i N ≤ scoreN L v_i N')
    (av C_reach : Finset (Fin 7))
    (hCr_sub : C_reach ⊆ av)
    (hav_card : av.card + (L.filter fun b => b.card = 4 ∧ v_i ∈ b).card +
      (L.filter fun b => b.card = 3 ∧ v_i ∈ b).card +
      ((Finset.univ.biUnion N_base).filter fun e => v_i ∈ e).card = 7)
    (hav_spec : ∀ c ∈ av, v_i ∉ colorU c3 c ∧ ∀ e ∈ N_base c, v_i ∉ e)
    (A_uncov A_cov : Finset (Fin 13))
    (hAu_card : A_uncov.card = remN L N v_i)
    (hAc_card : A_cov.card = (av \ C_reach).card)
    (hdisj_AC : Disjoint A_uncov A_cov)
    (hAC_sub_L2 : ∀ w ∈ A_uncov ∪ A_cov, ({v_i, w} : Block13) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N_base)
    (hblock_u : ∀ c ∈ C_reach, ∀ y ∈ A_uncov, y ∈ colorU c3 c ∨ ∃ e ∈ (N c).filter (fun f => v_i ∉ f), y ∈ e)
    (hblock_c : ∀ c ∈ C_reach, ∀ z ∈ A_cov, z ∈ colorU c3 c ∨ ∃ e ∈ (N c).filter (fun f => v_i ∉ f), z ∈ e)
    (hswap : ∀ c ∈ C_reach, ∀ e ∈ ((N c).filter fun f => v_i ∉ f) \ N_base c, ∀ y ∈ e, y ∈ A_uncov →
      ∃ w ∈ e, w ≠ y ∧ w ∈ Q.filter fun x => remN L N x = 6)
    (u0c modeA modeB : ℕ)
    (hu0c_def : u0c = if W0 = 1 ∧ v_i ≠ s1 then min 3 (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card else 0)
    (hlemA_0 : (L.filter fun b => b.card = 4 ∧ v_i ∈ b).card = 0 →
      (L.filter fun b => b.card = 3 ∧ v_i ∈ b).card = 1 → modeA = 0 →
      ∃ c0 : Fin 7, c0 ∉ av ∧ v_i ∈ colorU c3 c0 ∧ 2 ≤ (colorBc c3 c0).card)
    (hlemA_1 : (L.filter fun b => b.card = 4 ∧ v_i ∈ b).card = 0 →
      (L.filter fun b => b.card = 3 ∧ v_i ∈ b).card = 1 → modeA = 1 →
      ∃ c0 : Fin 7, ∃ t0,
        c3 t0 = c0 ∧ c0 ∉ av ∧ v_i ∈ t0.1 ∧ t0.1.card = 3 ∧ ∀ X, c3 X = c0 ↔ X = t0)
    (hlemB_1 : W0 = 1 → v_i ≠ s1 → (L.filter fun b => b.card = 3 ∧ v_i ∈ b).card = 0 → u0c ≤ 1 → modeB = 1 →
      ∃ c0 : Fin 7, c0 ∉ C_reach ∧ s1 ∈ colorU c3 c0)
    (hlemB_2 : W0 = 1 → v_i ≠ s1 → (L.filter fun b => b.card = 3 ∧ v_i ∈ b).card = 0 → u0c ≤ 1 → modeB = 2 →
      ∀ c ∈ C_reach, ∀ e ∈ ((N c).filter fun f => v_i ∉ f) \ N_base c, s1 ∈ e → Disjoint (e.erase s1) A_uncov)
    (hlemB_3 : W0 = 1 → v_i ≠ s1 → (L.filter fun b => b.card = 3 ∧ v_i ∈ b).card = 0 → u0c ≤ 1 → modeB = 3 →
      ∃ c0 : Fin 7, c0 ∉ av ∧ v_i ∈ colorU c3 c0 ∧ 2 ≤ (colorBc c3 c0).card) :
    let is_s1 : Bool := decide (v_i = s1)
    let d4v := (L.filter fun b => b.card = 4 ∧ v_i ∈ b).card
    let d3v := (L.filter fun b => b.card = 3 ∧ v_i ∈ b).card
    let n3 := (L.filter fun b => b.card = 3).card
    let d3_u0 := if W0 = 1 ∧ !is_s1 then (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card else 0
    let E_bad := Finset.univ.biUnion N_base
    let debv := (E_bad.filter fun e => v_i ∈ e).card
    let s := C_reach.card
    let q := (av \ C_reach).card
    let Q_6 := Q.filter fun x => remN L N x = 6
    let Q_cov6 := Q_6 ∩ A_cov
    let Q_oth6 := Q_6 \ A_cov
    let N2v := Finset.univ.filter fun u : Fin 13 => ({v_i, u} : Block13) ∈ L.filter fun e => e.card = 2
    let N_eb := Finset.univ.filter fun u : Fin 13 => ({v_i, u} : Block13) ∈ E_bad
    let N2p := N2v \ N_eb
    let drop_u0 : Bool := W0 == 1 && !is_s1 && d3v == 0
    let N2pp := if drop_u0 then N2p.erase s1 else N2p
    let B4c := fun c => (colorBc c3 c).filter fun X => X.1.card = 4
    let B3c := fun c => (colorBc c3 c).filter fun X => X.1.card = 3
    let N_nonBase := fun c => ((N c).filter fun f => v_i ∉ f) \ N_base c
    let sc4 := ∑ c ∈ C_reach, (B4c c).card
    let sc3 := ∑ c ∈ C_reach, (B3c c).card
    let sk4 := ∑ c ∈ C_reach, ∑ X ∈ B4c c, (X.1 ∩ N2pp).card
    let sk3 := ∑ c ∈ C_reach, ∑ X ∈ B3c c, (X.1 ∩ N2pp).card
    let spr := ∑ c ∈ C_reach, ∑ X ∈ colorBc c3 c, (X.1 ∩ N2pp).card.choose 2
    let sdpc_p := ∑ c ∈ C_reach, if (B4c c).card = 2 then 1 else 0
    let smc := ∑ c ∈ C_reach, (Q_cov6.filter fun x => ∃ e ∈ N_nonBase c, x ∈ e).card
    let smo := ∑ c ∈ C_reach, (Q_oth6.filter fun x => ∃ e ∈ N_nonBase c, x ∈ e).card
    let seb := ∑ c ∈ C_reach, (N c ∩ N_base c).card
    let su0h := ∑ c ∈ C_reach, if drop_u0 = true ∧ s1 ∈ colorU c3 c then 1 else 0
    let has_lemA : Bool := d4v == 0 && d3v == 1
    let has_lemB : Bool := W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1
    let extra_blk_c0 := if (has_lemA && modeA == 0) || (has_lemB && modeB == 3) then 1 else 0
    let max_eb_per_col := if is_s1 then R.card / 2 else (R.card - 1) / 2
    let r_unadj := if is_s1 then R.card else R.card - 1 - debv
    let u0q := if W0 = 1 ∧ !is_s1 ∧ u0c ≤ 2 ∧ s1 ∈ Q_cov6 then 1 else 0
    sc4 ≤ 6 - d4v ∧
    sc3 + d3v ≤ n3 ∧
    s ≤ sc4 + sc3 ∧
    sc4 + sc3 + q + debv + d4v + d3v + extra_blk_c0 ≤ 6 + n3 ∧
    sc4 ≤ s + sdpc_p ∧
    seb + debv ≤ E_bad.card ∧
    seb ≤ s * max_eb_per_col ∧
    4 * sc4 + 3 * sc3 + 2 * seb + smc + smo ≤ 12 * s ∧
    (W0 = 1 ∧ (is_s1 = true ∨ u0c = 0) → 2 * sc4 + sc3 ≤ 4 * s) ∧
    (drop_u0 = true →
      su0h ≤ s ∧
      su0h + (if has_lemB && modeB == 1 then 1 else 0) ≤ d3_u0 ∧
      su0h ≤ sc3 ∧
      sc3 + d3_u0 ≤ su0h + n3 ∧
      (has_lemB = true → u0q = 1 → s ≤ smc + su0h)) ∧
    (drop_u0 = false → su0h = 0) ∧
    (s * remN L N v_i ≤ sk4 + sk3 + su0h + smc + smo + 2 * seb) ∧
    (s * remN L N v_i + s * q ≤ sk4 + sk3 + su0h + 2 * smc + smo + 2 * seb) ∧
    (s * remN L N v_i ≤ sk4 + sk3 + su0h + smc + smo + s * r_unadj) ∧
    (s * remN L N v_i + s * q ≤ sk4 + sk3 + su0h + 2 * smc + smo + s * r_unadj) ∧
    (has_lemB = true → modeB = 2 → u0q = 1 →
      s * remN L N v_i + s ≤ sk4 + sk3 + smc + su0h + smo + 2 * seb ∧
      (q = 1 → s * remN L N v_i + s ≤ sk4 + sk3 + su0h + smc + smo + 2 * seb)) ∧
    sk4 ≤ 4 * sc4 ∧
    sk3 + su0h ≤ 3 * sc3 ∧
    sk4 + sk3 ≤ s * N2pp.card ∧
    4 * sc4 + 3 * sc3 ≤ sk4 + sk3 + su0h + s * (12 - N2p.card) ∧
    (has_lemA = true → modeA = 1 → sk4 + sk3 ≤ 2 * sc4 + 2 * sc3 + 2 * s) ∧
    (sk4 + sk3 ≤ spr + sc4 + sc3 ∧ 2 * sk4 + sk3 ≤ spr + 3 * sc4 + sc3 ∧
     2 * sk4 + 2 * sk3 ≤ spr + 3 * sc4 + 3 * sc3 ∧ 3 * sk4 + 2 * sk3 ≤ spr + 6 * sc4 + 3 * sc3 ∧
     sk4 ≤ spr + sc4 ∧ 2 * sk4 ≤ spr + 3 * sc4 ∧ 3 * sk4 ≤ spr + 6 * sc4 ∧
     sk3 ≤ spr + sc3 ∧ 2 * sk3 ≤ spr + 3 * sc3) ∧
    (W0 = 1 → (!is_s1) = true → d3v = 0 → debv = 0 → u0c = 0 → u0q = 1 → s = 4 →
      E_bad.card = 0 → Q_6.card = 1 → remN L N v_i = 7 → q = 2 →
      17 * s ≤ spr + 4 * sc4 + 4 * sc3) := by
  intro is_s1 d4v d3v n3 d3_u0 E_bad debv s q Q_6 Q_cov6 Q_oth6 N2v N_eb N2p drop_u0 N2pp
    B4c B3c N_nonBase sc4 sc3 sk4 sk3 spr sdpc_p smc smo seb su0h has_lemA has_lemB
    extra_blk_c0 max_eb_per_col r_unadj u0q
  have hN2p_no_vi : v_i ∉ N2p := fun h => by
    have h2 := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp h).1).2).2
    rw [pair_eq_singleton, card_singleton] at h2; omega
  have hAC_sub_N2p : A_uncov ∪ A_cov ⊆ N2p := fun w hw => by
    obtain ⟨hL2, hnotEb⟩ := mem_sdiff.mp (hAC_sub_L2 w hw)
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ w, hL2⟩, fun h => hnotEb (mem_filter.mp h).2⟩
  have hN2p_no_eb : ∀ w ∈ N2p, ({v_i, w} : Block13) ∉ E_bad := fun w hw hEb =>
    (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨mem_univ w, hEb⟩)
  have hdrop_props : drop_u0 = true → s1 ∈ N2p ∧ (L.filter fun b => b.card = 4 ∧ s1 ∈ b).card = 0 := by
    intro hd
    simp only [drop_u0, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hd
    have hW01 := hd.1.1; have hne : v_i ≠ s1 := fun h => by simp [is_s1, h] at hd
    have hd3v0 := hd.2; have hd4s1 := hW0_1_s1 hW01
    refine ⟨?_, hd4s1⟩
    obtain ⟨b, hbL, hvib, hs1b⟩ := hcov v_i s1 hne
    have hb2 := hsize b hbL; have hb4' := hb4 b hbL
    have hne4 : b.card ≠ 4 := fun h4 => by
      have : 0 < (L.filter fun a => a.card = 4 ∧ s1 ∈ a).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, h4, hs1b⟩⟩; omega
    have hne3 : b.card ≠ 3 := fun h3 => by
      have : 0 < (L.filter fun a => a.card = 3 ∧ v_i ∈ a).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, h3, hvib⟩⟩; omega
    have hbeq : b = {v_i, s1} := by
      symm; refine eq_of_subset_of_card_le ?_ (by rw [card_pair hne]; omega)
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ s1, mem_filter.mpr ⟨hbeq ▸ hbL, card_pair hne⟩⟩, fun hEb => ?_⟩
    obtain ⟨c, _, hc⟩ := mem_biUnion.mp (mem_filter.mp hEb).2
    exact hs1_notR (hNb_subR c {v_i, s1} hc (by simp))
  -- Apply per_color_bounds to every c ∈ C_reach!
  have hpc : ∀ c ∈ C_reach, _ := fun c hc =>
    per_color_bounds L hb4 c3 hc3 N_base R hNb_subR Q v_i N hV hmin A_uncov A_cov hdisj_AC
      N2p hN2p_no_vi hAC_sub_N2p hN2p_no_eb drop_u0 s1 hdrop_props c
      (hav_spec c (hCr_sub hc)).1 (hav_spec c (hCr_sub hc)).2 (hblock_u c hc) (hblock_c c hc) (hswap c hc)
  -- Helper: R_unadj cardinality ≤ r_unadj!
  let R_unadj_set := (R.erase v_i).filter fun w => ({v_i, w} : Block13) ∉ E_bad
  have hRunadj_le : R_unadj_set.card ≤ r_unadj := by
    by_cases his : is_s1 = true
    · simp only [r_unadj, his, ↓reduceIte]
      exact (card_le_card (filter_subset _ _)).trans (card_le_card (erase_subset _ _))
    · have hne : v_i ≠ s1 := fun h => by simp [is_s1, h] at his
      have hvR : v_i ∈ R := hvi_mem.elim (fun h => absurd h hne) id
      let Neb_vi := (R.erase v_i).filter fun w => ({v_i, w} : Block13) ∈ E_bad
      have hNeb_card : Neb_vi.card = debv := by
        refine Finset.card_bij (fun w _ => ({v_i, w} : Block13)) ?_ ?_ ?_
        · intro w hw; exact mem_filter.mpr ⟨(mem_filter.mp hw).2, mem_insert_self _ _⟩
        · intro w1 hw1 w2 hw2 heq
          have hne1 : w1 ≠ v_i := (mem_erase.mp (mem_filter.mp hw1).1).1
          have hm : w1 ∈ ({v_i, w2} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
          simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exact absurd h hne1; exact h
        · intro e he; obtain ⟨heE, hve⟩ := mem_filter.mp he
          obtain ⟨c, _, hec⟩ := mem_biUnion.mp heE
          obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp (hV.1 c (hV.2.2.2.2.1 c hec))).2
          have heR := hNb_subR c {a, b} hec
          simp only [mem_insert, mem_singleton] at hve
          rcases hve with rfl | rfl
          · exact ⟨b, mem_filter.mpr ⟨mem_erase.mpr ⟨hab.symm, heR (by simp)⟩, heE⟩, rfl⟩
          · exact ⟨a, mem_filter.mpr ⟨mem_erase.mpr ⟨hab, heR (by simp)⟩, pair_comm v_i a ▸ heE⟩, pair_comm _ _⟩
      have hd : Disjoint R_unadj_set Neb_vi := Finset.disjoint_left.mpr fun w h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
      have hu : R_unadj_set ∪ Neb_vi = R.erase v_i := by
        ext w; simp only [R_unadj_set, Neb_vi, mem_union, mem_filter]
        exact ⟨fun h => h.elim (fun x => x.1) (fun x => x.1),
          fun hw => by by_cases he : ({v_i, w} : Block13) ∈ E_bad; exact Or.inr ⟨hw, he⟩; exact Or.inl ⟨hw, he⟩⟩
      have hc := card_union_of_disjoint hd; rw [hu, card_erase_of_mem hvR, hNeb_card] at hc
      simp only [r_unadj, his, Bool.false_eq_true, ↓reduceIte]; omega
  -- 1. Block counts: sc4 ≤ 6 - d4v, sc3 + d3v ≤ n3, s ≤ sc4 + sc3, row 50!
  have hB4_disj : (C_reach : Set (Fin 7)).PairwiseDisjoint (fun c => (B4c c).image Subtype.val) := fun c1 _ c2 _ hne => by
    show Disjoint _ _; rw [Finset.disjoint_left]; intro b h1 h2
    obtain ⟨X1, hX1, rfl⟩ := mem_image.mp h1; obtain ⟨X2, hX2, heq⟩ := mem_image.mp h2
    exact hne ((mem_filter.mp (mem_filter.mp hX1).1).2.symm.trans ((Subtype.ext heq.symm : X1 = X2) ▸ (mem_filter.mp (mem_filter.mp hX2).1).2))
  have hB3_disj : (C_reach : Set (Fin 7)).PairwiseDisjoint (fun c => (B3c c).image Subtype.val) := fun c1 _ c2 _ hne => by
    show Disjoint _ _; rw [Finset.disjoint_left]; intro b h1 h2
    obtain ⟨X1, hX1, rfl⟩ := mem_image.mp h1; obtain ⟨X2, hX2, heq⟩ := mem_image.mp h2
    exact hne ((mem_filter.mp (mem_filter.mp hX1).1).2.symm.trans ((Subtype.ext heq.symm : X1 = X2) ▸ (mem_filter.mp (mem_filter.mp hX2).1).2))
  have hsc4_le : sc4 ≤ 6 - d4v := by
    let S4 := (L.filter fun b => b.card = 4).filter fun b => v_i ∉ b
    have hsub : (C_reach.biUnion fun c => (B4c c).image Subtype.val) ⊆ S4 := fun b hb => by
      obtain ⟨c, hcC, hb'⟩ := mem_biUnion.mp hb; obtain ⟨X, hX, rfl⟩ := mem_image.mp hb'
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp X.2).1, (mem_filter.mp hX).2⟩,
        fun hvi => (hav_spec c (hCr_sub hcC)).1 (mem_biUnion.mpr ⟨X, (mem_filter.mp hX).1, hvi⟩)⟩
    have hle := card_le_card hsub
    rw [card_biUnion hB4_disj, sum_congr rfl fun c _ => card_image_of_injective _ Subtype.val_injective] at hle
    have hd : Disjoint S4 (L.filter fun b => b.card = 4 ∧ v_i ∈ b) :=
      Finset.disjoint_left.mpr fun b h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2.2
    have hu : S4 ∪ (L.filter fun b => b.card = 4 ∧ v_i ∈ b) = L.filter fun b => b.card = 4 := by
      ext b; simp only [S4, mem_union, mem_filter]
      exact ⟨fun h => h.elim (fun x => x.1) (fun x => ⟨x.1, x.2.1⟩),
        fun ⟨hL, h4⟩ => by by_cases hv : v_i ∈ b; exact Or.inr ⟨hL, h4, hv⟩; exact Or.inl ⟨⟨hL, h4⟩, hv⟩⟩
    have hc := card_union_of_disjoint hd; rw [hu, hn4] at hc
    change 6 = S4.card + d4v at hc; clear * - hle hc; omega
  have hsc3_le : sc3 + d3v ≤ n3 := by
    let S3 := (L.filter fun b => b.card = 3).filter fun b => v_i ∉ b
    have hsub : (C_reach.biUnion fun c => (B3c c).image Subtype.val) ⊆ S3 := fun b hb => by
      obtain ⟨c, hcC, hb'⟩ := mem_biUnion.mp hb; obtain ⟨X, hX, rfl⟩ := mem_image.mp hb'
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp X.2).1, (mem_filter.mp hX).2⟩,
        fun hvi => (hav_spec c (hCr_sub hcC)).1 (mem_biUnion.mpr ⟨X, (mem_filter.mp hX).1, hvi⟩)⟩
    have hle := card_le_card hsub
    rw [card_biUnion hB3_disj, sum_congr rfl fun c _ => card_image_of_injective _ Subtype.val_injective] at hle
    have hd : Disjoint S3 (L.filter fun b => b.card = 3 ∧ v_i ∈ b) :=
      Finset.disjoint_left.mpr fun b h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2.2
    have hu : S3 ∪ (L.filter fun b => b.card = 3 ∧ v_i ∈ b) = L.filter fun b => b.card = 3 := by
      ext b; simp only [S3, mem_union, mem_filter]
      exact ⟨fun h => h.elim (fun x => x.1) (fun x => ⟨x.1, x.2.1⟩),
        fun ⟨hL, h3⟩ => by by_cases hv : v_i ∈ b; exact Or.inr ⟨hL, h3, hv⟩; exact Or.inl ⟨⟨hL, h3⟩, hv⟩⟩
    have hc := card_union_of_disjoint hd; rw [hu] at hc
    change n3 = S3.card + d3v at hc; clear * - hle hc; omega
  have hall_nonempty : ∀ c : Fin 7, 1 ≤ (colorBc c3 c).card := fun c =>
    min_sum_sq_nonempty_class L hL3_ge8 c3 hc3 hc3_min c
  have hBc_split : ∀ c : Fin 7, (colorBc c3 c).card = (B4c c).card + (B3c c).card := fun c => by
    have h := (color_class_basics L hb4 hno3 c3 hc3 c).2.1
    rw [show B4c c = _ from Finset.filter_congr_decidable _ _ _,
        show B3c c = _ from Finset.filter_congr_decidable _ _ _]; exact h
  have hs_le_blk : s ≤ sc4 + sc3 := by
    calc s = ∑ _c ∈ C_reach, 1 := by rw [sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ c ∈ C_reach, ((B4c c).card + (B3c c).card) := sum_le_sum fun c _ => by rw [← hBc_split c]; exact hall_nonempty c
      _ = sc4 + sc3 := sum_add_distrib
  have hrow50 : sc4 + sc3 + q + debv + d4v + d3v + extra_blk_c0 ≤ 6 + n3 := by
    have htot : ∑ c : Fin 7, (colorBc c3 c).card = 6 + n3 := by
      have hdisj_all : ((Finset.univ : Finset (Fin 7)) : Set (Fin 7)).PairwiseDisjoint (colorBc c3) := fun c1 _ c2 _ hne =>
        Finset.disjoint_left.mpr fun X h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hun_all : Finset.univ.biUnion (colorBc c3) = (L.filter fun b => 3 ≤ b.card).attach := by
        ext X; simp only [colorBc, mem_biUnion, mem_univ, true_and, mem_filter, mem_attach, iff_true]
        exact ⟨c3 X, rfl⟩
      rw [← card_biUnion hdisj_all, hun_all, card_attach]
      have hd : Disjoint (L.filter fun b => b.card = 4) (L.filter fun b => b.card = 3) :=
        Finset.disjoint_left.mpr fun b h4 h3 => by have := (mem_filter.mp h4).2; have := (mem_filter.mp h3).2; omega
      have hu : (L.filter fun b => b.card = 4) ∪ (L.filter fun b => b.card = 3) = L.filter fun b => 3 ≤ b.card := by
        ext b; simp only [mem_union, mem_filter]
        constructor
        · rintro (⟨h, h4⟩ | ⟨h, h3⟩) <;> exact ⟨h, by omega⟩
        · rintro ⟨h, h3⟩; have := hb4 b h; by_cases h4 : b.card = 4; exact Or.inl ⟨h, h4⟩; exact Or.inr ⟨h, by omega⟩
      rw [← hu, card_union_of_disjoint hd, hn4]
    have hsum_split : ∑ c ∈ C_reach, (colorBc c3 c).card + ∑ c ∈ Finset.univ \ C_reach, (colorBc c3 c).card = 6 + n3 := by
      rw [add_comm, sum_sdiff (subset_univ C_reach), htot]
    have hCr_sum : ∑ c ∈ C_reach, (colorBc c3 c).card = sc4 + sc3 := by
      rw [sum_congr rfl fun c _ => hBc_split c, sum_add_distrib]
    have hrest_card : (Finset.univ \ C_reach).card = 7 - s := by
      rw [card_sdiff_of_subset (subset_univ C_reach), card_univ, Fintype.card_fin]
    have hq_eq : q + s = av.card := card_sdiff_add_card_eq_card hCr_sub
    have hav_c : av.card + d4v + d3v + debv = 7 := by
      have heq : (E_bad.filter fun e => v_i ∈ e) = ((Finset.univ.biUnion N_base).filter fun e => v_i ∈ e) :=
        Finset.filter_congr_decidable _ _ _
      dsimp only [debv]; rw [heq]; exact hav_card
    by_cases hex : extra_blk_c0 = 1
    · have hex_c0 : ∃ c0 : Fin 7, c0 ∉ C_reach ∧ 2 ≤ (colorBc c3 c0).card := by
        have hcond : ((has_lemA && modeA == 0) || (has_lemB && modeB == 3)) = true := by
          by_contra h; have : extra_blk_c0 = 0 := by dsimp only [extra_blk_c0]; rw [if_neg h]
          omega
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨hA, hmA⟩ | ⟨hB, hmB⟩
        · simp only [has_lemA, Bool.and_eq_true, beq_iff_eq] at hA
          obtain ⟨c0, hc0_not, _, hc0_ge2⟩ := hlemA_0 hA.1 hA.2 hmA
          exact ⟨c0, fun h => hc0_not (hCr_sub h), hc0_ge2⟩
        · simp only [has_lemB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hB
          have hne : v_i ≠ s1 := fun h => by simp [is_s1, h] at hB
          obtain ⟨c0, hc0_not, _, hc0_ge2⟩ := hlemB_3 hB.1.1.1 hne hB.1.2 hB.2 hmB
          exact ⟨c0, fun h => hc0_not (hCr_sub h), hc0_ge2⟩
      obtain ⟨c0, hc0_not, hc0_ge2⟩ := hex_c0
      have hc0_in : c0 ∈ Finset.univ \ C_reach := mem_sdiff.mpr ⟨mem_univ c0, hc0_not⟩
      have hrest_lb : (Finset.univ \ C_reach).card + 1 ≤ ∑ c ∈ Finset.univ \ C_reach, (colorBc c3 c).card := by
        rw [← add_sum_erase _ _ hc0_in]
        have her : ((Finset.univ \ C_reach).erase c0).card ≤ ∑ c ∈ (Finset.univ \ C_reach).erase c0, (colorBc c3 c).card := by
          calc ((Finset.univ \ C_reach).erase c0).card = ∑ _c ∈ (Finset.univ \ C_reach).erase c0, 1 := by rw [sum_const, smul_eq_mul, mul_one]
            _ ≤ _ := sum_le_sum fun c _ => hall_nonempty c
        rw [card_erase_of_mem hc0_in] at her
        have hpos : 0 < (Finset.univ \ C_reach).card := card_pos.mpr ⟨c0, hc0_in⟩
        omega
      clear * - hsum_split hCr_sum hrest_card hrest_lb hav_c hq_eq hex; omega
    · have hex0 : extra_blk_c0 = 0 := by dsimp only [extra_blk_c0] at hex ⊢; split_ifs at hex ⊢ <;> omega
      have hrest_lb : (Finset.univ \ C_reach).card ≤ ∑ c ∈ Finset.univ \ C_reach, (colorBc c3 c).card := by
        calc (Finset.univ \ C_reach).card = ∑ _c ∈ Finset.univ \ C_reach, 1 := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ _ := sum_le_sum fun c _ => hall_nonempty c
      clear * - hsum_split hCr_sum hrest_card hrest_lb hav_c hq_eq hex0; omega
  have hsc4_sdpc : sc4 ≤ s + sdpc_p := by
    calc sc4 = ∑ c ∈ C_reach, (B4c c).card := rfl
      _ ≤ ∑ c ∈ C_reach, (1 + if (B4c c).card = 2 then 1 else 0) := sum_le_sum fun c _ => by
          have hle2 : (B4c c).card ≤ 2 := by
            rw [show B4c c = _ from Finset.filter_congr_decidable _ _ _]
            exact (color_class_basics L hb4 hno3 c3 hc3 c).2.2.2
          split_ifs <;> omega
      _ = s + sdpc_p := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  -- 2. seb bounds!
  have hseb_le_ebad : seb + debv ≤ E_bad.card := by
    have hdisj_C : (C_reach : Set (Fin 7)).PairwiseDisjoint (fun c => N c ∩ N_base c) := fun c1 _ c2 _ hne =>
      (hV.2.2.2.1 c1 c2 hne).mono inter_subset_left inter_subset_left
    have hdisj_vi : Disjoint (C_reach.biUnion fun c => N c ∩ N_base c) (E_bad.filter fun e => v_i ∈ e) :=
      Finset.disjoint_left.mpr fun e h1 h2 => by
        obtain ⟨c, hcC, he⟩ := mem_biUnion.mp h1
        exact (hav_spec c (hCr_sub hcC)).2 e (mem_inter.mp he).2 (mem_filter.mp h2).2
    have hsub : (C_reach.biUnion fun c => N c ∩ N_base c) ∪ (E_bad.filter fun e => v_i ∈ e) ⊆ E_bad :=
      union_subset (biUnion_subset.mpr fun c _ e he => mem_biUnion.mpr ⟨c, mem_univ c, (mem_inter.mp he).2⟩) (filter_subset _ _)
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdisj_vi, card_biUnion hdisj_C] at hle; exact hle
  have hseb_le_max : seb ≤ s * max_eb_per_col := by
    have hper : ∀ c ∈ C_reach, (N c ∩ N_base c).card ≤ max_eb_per_col := fun c hcC => by
      have hd : ((N c ∩ N_base c : Finset Block13) : Set Block13).PairwiseDisjoint id := fun e1 h1 e2 h2 hne =>
        hV.2.1 c e1 (mem_inter.mp h1).1 e2 (mem_inter.mp h2).1 hne
      have hsub : (N c ∩ N_base c).biUnion id ⊆ R.erase v_i := biUnion_subset.mpr fun e he x hx =>
        mem_erase.mpr ⟨fun h => (hav_spec c (hCr_sub hcC)).2 e (mem_inter.mp he).2 (h ▸ hx), hNb_subR c e (mem_inter.mp he).2 hx⟩
      have hle := card_le_card hsub; rw [card_biUnion hd] at hle
      have h2 : ∑ e ∈ N c ∩ N_base c, (id e).card = 2 * (N c ∩ N_base c).card := by
        change ∑ e ∈ N c ∩ N_base c, e.card = _
        rw [sum_congr rfl fun e he => (mem_filter.mp (hV.1 c (mem_inter.mp he).1)).2, sum_const, smul_eq_mul, mul_comm]
      by_cases his : is_s1 = true
      · have hleR : (R.erase v_i).card ≤ R.card := card_le_card (erase_subset _ _)
        simp only [max_eb_per_col, his, ↓reduceIte]; omega
      · have hne : v_i ≠ s1 := fun h => by simp [is_s1, h] at his
        have hvR : v_i ∈ R := hvi_mem.elim (fun h => absurd h hne) id
        rw [card_erase_of_mem hvR] at hle
        simp only [max_eb_per_col, his, Bool.false_eq_true, ↓reduceIte]; omega
    calc seb = ∑ c ∈ C_reach, (N c ∩ N_base c).card := rfl
      _ ≤ ∑ _c ∈ C_reach, max_eb_per_col := sum_le_sum hper
      _ = s * max_eb_per_col := by rw [sum_const, smul_eq_mul]
  -- 3. Summed packing, W0=1 2*c4+c3 ≤ 4, su0h, blocking, sk4/sk3, convex spr!
  have hpack_sum : 4 * sc4 + 3 * sc3 + 2 * seb + smc + smo ≤ 12 * s := by
    have hs := sum_le_sum fun c hc => (hpc c hc).2.2.2.2.2.2.1
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hs
    change 4 * sc4 + 3 * sc3 + 2 * seb + smc + smo ≤ s * 12 at hs; omega
  have htwo_c4 : W0 = 1 ∧ (is_s1 = true ∨ u0c = 0) → 2 * sc4 + sc3 ≤ 4 * s := by
    rintro ⟨hW01, hcase⟩
    have hd4s1 := hW0_1_s1 hW01
    have hper : ∀ c ∈ C_reach, 2 * (B4c c).card + (B3c c).card ≤ 4 := fun c hcC => by
      have hs1_not : s1 ∉ colorU c3 c := by
        rcases hcase with his | hu0c0
        · exact (of_decide_eq_true his) ▸ (hav_spec c (hCr_sub hcC)).1
        · by_cases his : is_s1 = true
          · exact (of_decide_eq_true his) ▸ (hav_spec c (hCr_sub hcC)).1
          · have hne : v_i ≠ s1 := fun h => by simp [is_s1, h] at his
            have hu0c_eq : u0c = min 3 (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card := by rw [hu0c_def, if_pos ⟨hW01, hne⟩]
            have hd3s1 : (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card = 0 := by omega
            intro hs1U; obtain ⟨A, _, hs1A⟩ := mem_biUnion.mp hs1U
            have hAL := (mem_filter.mp A.2).1; have hA3 := (mem_filter.mp A.2).2; have hA4 := hb4 A.1 hAL
            by_cases h4 : A.1.card = 4
            · have : 0 < (L.filter fun b => b.card = 4 ∧ s1 ∈ b).card := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨hAL, h4, hs1A⟩⟩; omega
            · have : 0 < (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨hAL, by omega, hs1A⟩⟩; omega
      have h24 := two_c4_add_c3_le_four_of_u0_not_mem L hlin hb4 hn4 hno3 c3 hc3 s1 hd4s1 c hs1_not
      rw [show B4c c = _ from Finset.filter_congr_decidable _ _ _,
          show B3c c = _ from Finset.filter_congr_decidable _ _ _]
      exact h24
    have hs := sum_le_sum hper
    rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hs
    change 2 * sc4 + sc3 ≤ s * 4 at hs; omega
  have hdrop_bounds : drop_u0 = true →
      su0h ≤ s ∧ su0h + (if has_lemB && modeB == 1 then 1 else 0) ≤ d3_u0 ∧
      su0h ≤ sc3 ∧ sc3 + d3_u0 ≤ su0h + n3 ∧ (has_lemB = true → u0q = 1 → s ≤ smc + su0h) := by
    intro hd
    have hhd := hd; simp only [drop_u0, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hhd
    have hW01 := hhd.1.1; have hns : (!is_s1) = true := by simp [hhd.1.2]
    have hne : v_i ≠ s1 := fun h => by simp [is_s1, h] at hns
    have hd3v0 := hhd.2; have hd4s1 := hW0_1_s1 hW01
    have hd3u0_eq : d3_u0 = (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card := if_pos ⟨hW01, hns⟩
    have h1 : su0h ≤ s := by
      calc su0h ≤ ∑ _c ∈ C_reach, 1 := sum_le_sum fun _ _ => by split_ifs <;> omega
        _ = s := by rw [sum_const, smul_eq_mul, mul_one]
    have hsu0h_eq : su0h = (C_reach.filter fun c => s1 ∈ colorU c3 c).card := by
      rw [card_filter]
      exact sum_congr rfl fun c _ => by simp [hd]
    have h2 : su0h + (if has_lemB && modeB == 1 then 1 else 0) ≤ d3_u0 := by
      rw [hsu0h_eq, hd3u0_eq]
      have hinj_set : ∀ S : Finset (Fin 7), (∀ c ∈ S, s1 ∈ colorU c3 c) → S.card ≤ (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card := by
        intro S hS
        have hex : ∀ c ∈ S, ∃ A, c3 A = c ∧ A.1 ∈ L.filter (fun b => b.card = 3 ∧ s1 ∈ b) := by
          intro c hc; obtain ⟨A, hA, hs1A⟩ := mem_biUnion.mp (hS c hc)
          have hAL := (mem_filter.mp A.2).1; have hA3 := (mem_filter.mp A.2).2; have hA4 := hb4 A.1 hAL
          have hne4 : A.1.card ≠ 4 := fun h4 => by
            have : 0 < (L.filter fun b => b.card = 4 ∧ s1 ∈ b).card := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨hAL, h4, hs1A⟩⟩; omega
          exact ⟨A, (mem_filter.mp hA).2, mem_filter.mpr ⟨hAL, by omega, hs1A⟩⟩
        choose AA hAAc hAAin using hex
        exact Finset.card_le_card_of_injOn (fun c => if h : c ∈ S then (AA c h).1 else ∅)
          (fun c hc => by have hc' := Finset.mem_coe.mp hc; simp only [Finset.mem_coe, dif_pos hc']; exact hAAin c hc')
          (fun c1 h1 c2 h2 heq => by
            have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
            simp only [dif_pos h1', dif_pos h2'] at heq
            exact (hAAc c1 h1').symm.trans ((congrArg c3 (Subtype.ext heq)).trans (hAAc c2 h2')))
      by_cases hmb1 : has_lemB && modeB == 1
      · simp only [hmb1, ↓reduceIte]
        simp only [has_lemB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmb1
        obtain ⟨c0, hc0_not, hs1Uc0⟩ := hlemB_1 hW01 hne hd3v0 hmb1.1.2 hmb1.2
        have hle := hinj_set (insert c0 (C_reach.filter fun c => s1 ∈ colorU c3 c)) fun c hc => by
          rcases mem_insert.mp hc with rfl | h'; exact hs1Uc0; exact (mem_filter.mp h').2
        rw [card_insert_of_notMem (fun h => hc0_not (mem_filter.mp h).1)] at hle; omega
      · simp only [hmb1, Bool.false_eq_true, ↓reduceIte, add_zero]
        exact hinj_set _ fun c hc => (mem_filter.mp hc).2
    have h3 : su0h ≤ sc3 := sum_le_sum fun c hc => (hpc c hc).2.1
    have h4 : sc3 + d3_u0 ≤ su0h + n3 := by
      let B3_all := C_reach.biUnion fun c => (B3c c).image Subtype.val
      let T_u0 := L.filter fun b => b.card = 3 ∧ s1 ∈ b
      have hB3_card : B3_all.card = sc3 := by
        rw [card_biUnion hB3_disj]; exact sum_congr rfl fun c _ => card_image_of_injective _ Subtype.val_injective
      have hinter_card : (B3_all ∩ T_u0).card = su0h := by
        rw [hsu0h_eq]; symm
        let Sc := C_reach.filter fun c => s1 ∈ colorU c3 c
        rw [show (C_reach.filter fun c => s1 ∈ colorU c3 c) = Sc from Finset.filter_congr_decidable _ _ _]
        have hex1 : ∀ c ∈ Sc, ∃ A, c3 A = c ∧ A.1 ∈ B3_all ∩ T_u0 := fun c hc => by
          obtain ⟨A, hA, hs1A⟩ := mem_biUnion.mp (mem_filter.mp hc).2
          have hAL := (mem_filter.mp A.2).1; have hA3 := (mem_filter.mp A.2).2; have hA4 := hb4 A.1 hAL
          have hne4 : A.1.card ≠ 4 := fun h4 => by
            have : 0 < (L.filter fun b => b.card = 4 ∧ s1 ∈ b).card := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨hAL, h4, hs1A⟩⟩; omega
          have hA3c : A.1.card = 3 := by omega
          exact ⟨A, (mem_filter.mp hA).2, mem_inter.mpr ⟨mem_biUnion.mpr ⟨c, (mem_filter.mp hc).1, mem_image.mpr ⟨A, mem_filter.mpr ⟨hA, hA3c⟩, rfl⟩⟩,
            mem_filter.mpr ⟨hAL, hA3c, hs1A⟩⟩⟩
        choose AA hAAc hAAin using hex1
        have hex2 : ∀ b ∈ B3_all ∩ T_u0, ∃ A, c3 A ∈ Sc ∧ A.1 = b := fun b hb => by
          obtain ⟨hbB3, hbTu0⟩ := mem_inter.mp hb
          obtain ⟨c, hcC, hb''⟩ := mem_biUnion.mp hbB3
          obtain ⟨X, hX, rfl⟩ := mem_image.mp hb''
          have hXc : c3 X = c := (mem_filter.mp (mem_filter.mp hX).1).2
          exact ⟨X, hXc ▸ mem_filter.mpr ⟨hcC, mem_biUnion.mpr ⟨X, (mem_filter.mp hX).1, (mem_filter.mp hbTu0).2.2⟩⟩, rfl⟩
        choose BB hBBc hBBval using hex2
        refine le_antisymm ?_ ?_
        · exact Finset.card_le_card_of_injOn (fun c => if h : c ∈ Sc then (AA c h).1 else ∅)
            (fun c hc => by have hc' := Finset.mem_coe.mp hc; simp only [Finset.mem_coe, dif_pos hc']; exact hAAin c hc')
            (fun c1 h1 c2 h2 heq => by
              have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
              simp only [dif_pos h1', dif_pos h2'] at heq
              exact (hAAc c1 h1').symm.trans ((congrArg c3 (Subtype.ext heq)).trans (hAAc c2 h2')))
        · exact Finset.card_le_card_of_injOn (fun b => if h : b ∈ B3_all ∩ T_u0 then c3 (BB b h) else 0)
            (fun b hb => by have hb' := Finset.mem_coe.mp hb; simp only [Finset.mem_coe, dif_pos hb']; exact hBBc b hb')
            (fun b1 h1 b2 h2 heq => by
              have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
              simp only [dif_pos h1', dif_pos h2'] at heq
              by_contra hne_b
              have hne_B : BB b1 h1' ≠ BB b2 h2' := fun h => hne_b ((hBBval b1 h1').symm.trans ((congrArg Subtype.val h).trans (hBBval b2 h2')))
              exact hc3 (BB b1 h1') (BB b2 h2') hne_B
                ⟨s1, mem_inter.mpr ⟨(hBBval b1 h1').symm ▸ (mem_filter.mp (mem_inter.mp h1').2).2.2,
                  (hBBval b2 h2').symm ▸ (mem_filter.mp (mem_inter.mp h2').2).2.2⟩⟩ heq)
      have hun_sub : B3_all ∪ T_u0 ⊆ L.filter fun b => b.card = 3 := union_subset
        (biUnion_subset.mpr fun c _ b hb => by obtain ⟨X, hX, rfl⟩ := mem_image.mp hb; exact mem_filter.mpr ⟨(mem_filter.mp X.2).1, (mem_filter.mp hX).2⟩)
        (fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.1⟩)
      have hle' : (B3_all ∪ T_u0).card ≤ n3 :=
        (card_le_card hun_sub).trans (le_of_eq (congrArg Finset.card (Finset.filter_congr_decidable _ _ _)))
      have hinc := card_union_add_card_inter B3_all T_u0
      rw [hB3_card, hinter_card] at hinc
      have hTu0 : T_u0.card = d3_u0 := hd3u0_eq.symm
      clear * - hle' hinc hTu0; omega
    have h5 : has_lemB = true → u0q = 1 → s ≤ smc + su0h := by
      intro _ hu0q1
      have hs1_Qc : s1 ∈ Q_cov6 := by by_contra h; have : u0q = 0 := if_neg (fun h' => h h'.2.2.2); omega
      have hper : ∀ c ∈ C_reach, 1 ≤ (Q_cov6.filter fun x => ∃ e ∈ N_nonBase c, x ∈ e).card +
          (if drop_u0 = true ∧ s1 ∈ colorU c3 c then 1 else 0) := fun c hcC => by
        rcases hblock_c c hcC s1 (mem_inter.mp hs1_Qc).2 with hU | ⟨e, he_nv, hs1e⟩
        · simp [hd, hU]
        · have hnot_nb : e ∉ N_base c := fun hnb => hs1_notR (hNb_subR c e hnb hs1e)
          have hpos : 1 ≤ (Q_cov6.filter fun x => ∃ e ∈ N_nonBase c, x ∈ e).card :=
            card_pos.mpr ⟨s1, mem_filter.mpr ⟨hs1_Qc, e, mem_sdiff.mpr ⟨he_nv, hnot_nb⟩, hs1e⟩⟩
          omega
      calc s = ∑ _c ∈ C_reach, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ c ∈ C_reach, ((Q_cov6.filter fun x => ∃ e ∈ N_nonBase c, x ∈ e).card +
            (if drop_u0 = true ∧ s1 ∈ colorU c3 c then 1 else 0)) := sum_le_sum hper
        _ = smc + su0h := sum_add_distrib
    exact ⟨h1, h2, h3, h4, h5⟩
  have hnodrop : drop_u0 = false → su0h = 0 := fun hd => sum_eq_zero fun c _ => by simp [hd]
  -- 4. Blocking sums (rows 70-73)!
  have hblk_70 : s * remN L N v_i ≤ sk4 + sk3 + su0h + smc + smo + 2 * seb := by
    have hs := sum_le_sum fun c hc => (hpc c hc).2.2.2.2.2.2.2.1
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hAu_card] at hs; exact hs
  have hblk_71 : s * remN L N v_i + s * q ≤ sk4 + sk3 + su0h + 2 * smc + smo + 2 * seb := by
    have hs := sum_le_sum fun c hc => (hpc c hc).2.2.2.2.2.2.2.2.2.1
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hAu_card, hAc_card] at hs; exact hs
  have hblk_72 : s * remN L N v_i ≤ sk4 + sk3 + su0h + smc + smo + s * r_unadj := by
    have hs := sum_le_sum fun c hc => (hpc c hc).2.2.2.2.2.2.2.2.1
    simp only [sum_add_distrib, sum_const, smul_eq_mul, hAu_card] at hs
    change s * remN L N v_i ≤ sk4 + sk3 + su0h + smc + smo + s * R_unadj_set.card at hs
    have hmul : s * R_unadj_set.card ≤ s * r_unadj := Nat.mul_le_mul_left s hRunadj_le
    clear * - hs hmul; omega
  have hblk_73 : s * remN L N v_i + s * q ≤ sk4 + sk3 + su0h + 2 * smc + smo + s * r_unadj := by
    have hs := sum_le_sum fun c hc => (hpc c hc).2.2.2.2.2.2.2.2.2.2.1
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hAu_card, hAc_card] at hs
    change s * remN L N v_i + s * q ≤ sk4 + sk3 + su0h + 2 * smc + smo + s * R_unadj_set.card at hs
    have hmul : s * R_unadj_set.card ≤ s * r_unadj := Nat.mul_le_mul_left s hRunadj_le
    clear * - hs hmul; omega
  have hblk_mB2 : has_lemB = true → modeB = 2 → u0q = 1 →
      s * remN L N v_i + s ≤ sk4 + sk3 + smc + su0h + smo + 2 * seb ∧
      (q = 1 → s * remN L N v_i + s ≤ sk4 + sk3 + su0h + smc + smo + 2 * seb) := by
    intro hB hmB2 hu0q1
    have hB' := hB; simp only [has_lemB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hB'
    have hW01 := hB'.1.1.1; have hne : v_i ≠ s1 := fun h => by simp [is_s1, h] at hB'
    have hd : drop_u0 = true := by simp [drop_u0, hW01, hB'.1.1.2, hB'.1.2]
    have hs1_Qc : s1 ∈ Q_cov6 := by by_contra h; have : u0q = 0 := if_neg (fun h' => h h'.2.2.2); omega
    have hnoAu := hlemB_2 hW01 hne hB'.1.2 hB'.2 hmB2
    have hnoEb : ∀ c : Fin 7, ∀ e ∈ N_base c, s1 ∉ e := fun c e he hs1e => hs1_notR (hNb_subR c e he hs1e)
    have h1 : s * remN L N v_i + s ≤ sk4 + sk3 + smc + su0h + smo + 2 * seb := by
      have hs := sum_le_sum fun c hc => ((hpc c hc).2.2.2.2.2.2.2.2.2.2.2.1 hd hs1_Qc (hnoAu c hc) (hnoEb c)).1
      simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hAu_card, mul_one] at hs; exact hs
    exact ⟨h1, fun _ => by omega⟩
  -- 5. Summed sk4/sk3 bounds (rows 74-76, 79)!
  have h74 : sk4 ≤ 4 * sc4 := by
    have hs := sum_le_sum fun c hc => (hpc c hc).2.2.1; rw [← mul_sum] at hs; exact hs
  have h75 : sk3 + su0h ≤ 3 * sc3 := by
    have hs := sum_le_sum fun c hc => (hpc c hc).2.2.2.1; rw [sum_add_distrib, ← mul_sum] at hs; exact hs
  have h76 : sk4 + sk3 ≤ s * N2pp.card := by
    have hs := sum_le_sum fun c hc => (hpc c hc).2.2.2.2.1; rw [sum_add_distrib, sum_const, smul_eq_mul] at hs; exact hs
  have h79 : 4 * sc4 + 3 * sc3 ≤ sk4 + sk3 + su0h + s * (12 - N2p.card) := by
    have hs := sum_le_sum fun c hc => (hpc c hc).2.2.2.2.2.1
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hs; exact hs
  -- 6. Lemma A (modeA = 1): sk4 + sk3 ≤ 2 * sc4 + 2 * sc3 + 2 * s!
  have hlemA_bound : has_lemA = true → modeA = 1 → sk4 + sk3 ≤ 2 * sc4 + 2 * sc3 + 2 * s := by
    intro hA hmA1
    simp only [has_lemA, Bool.and_eq_true, beq_iff_eq] at hA
    obtain ⟨c0, t0, _, hc0_not, hvit0, ht03, hc0_only⟩ := hlemA_1 hA.1 hA.2 hmA1
    have hdrop0 : drop_u0 = false := by simp [drop_u0, hA.2]
    have hper : ∀ c ∈ C_reach, (∑ X ∈ B4c c, (X.1 ∩ N2pp).card) + (∑ X ∈ B3c c, (X.1 ∩ N2pp).card) ≤
        2 * (B4c c).card + 2 * (B3c c).card + 2 := fun c hcC => by
      have hcne : c ≠ c0 := fun h => hc0_not (h ▸ hCr_sub hcC)
      have hst := single_t0_linear_bound L hb4 hno3 c3 hc3 hc3_min c0 c hcne t0 ht03 hc0_only
      have hsub : colorU c3 c ∩ N2pp ⊆ colorU c3 c \ t0.1 := fun x hx => by
        obtain ⟨hxU, hxN⟩ := mem_inter.mp hx
        refine mem_sdiff.mpr ⟨hxU, fun hxt0 => ?_⟩
        have hN2v : x ∈ N2v := by
          dsimp only [N2pp] at hxN; rw [hdrop0] at hxN; exact (mem_sdiff.mp hxN).1
        have hL2 := (mem_filter.mp hN2v).2
        have hne : v_i ≠ x := fun h => by have := (mem_filter.mp hL2).2; rw [h, pair_eq_singleton, card_singleton] at this; omega
        have hne_b : ({v_i, x} : Block13) ≠ t0.1 := fun h => by have := (mem_filter.mp hL2).2; rw [h, ht03] at this; omega
        have h2 : 2 ≤ ({v_i, x} ∩ t0.1).card := by
          have hs : ({v_i, x} : Block13) ⊆ {v_i, x} ∩ t0.1 := subset_inter Subset.rfl fun z hz => by
            simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
          exact card_pair hne ▸ card_le_card hs
        have := hlin {v_i, x} (mem_filter.mp hL2).1 t0.1 (mem_filter.mp t0.2).1 hne_b; omega
      have hU_eq : (colorU c3 c ∩ N2p).card = (∑ X ∈ B4c c, (X.1 ∩ N2pp).card) + (∑ X ∈ B3c c, (X.1 ∩ N2pp).card) := by
        have h1 := (hpc c hcC).1
        change (colorU c3 c ∩ N2p).card = (∑ X ∈ B4c c, (X.1 ∩ N2pp).card) + (∑ X ∈ B3c c, (X.1 ∩ N2pp).card) +
          (if drop_u0 = true ∧ s1 ∈ colorU c3 c then 1 else 0) at h1
        simp only [hdrop0, Bool.false_eq_true, false_and, ↓reduceIte, add_zero] at h1; exact h1
      have hst' : (colorU c3 c \ t0.1).card ≤ 2 * (B4c c).card + 2 * (B3c c).card + 2 := by
        rw [show B4c c = _ from Finset.filter_congr_decidable _ _ _,
            show B3c c = _ from Finset.filter_congr_decidable _ _ _]
        exact hst
      have hNpp_eq : N2pp = N2p := by simp [N2pp, hdrop0]
      have hle := card_le_card hsub; rw [hNpp_eq] at hle; clear * - hle hU_eq hst'; omega
    have hs := sum_le_sum hper
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hs
    change sk4 + sk3 ≤ 2 * sc4 + 2 * sc3 + s * 2 at hs; omega
  -- 7. Summed convex spr bounds (rows 86-94)!
  have hconv : sk4 + sk3 ≤ spr + sc4 + sc3 ∧ 2 * sk4 + sk3 ≤ spr + 3 * sc4 + sc3 ∧
      2 * sk4 + 2 * sk3 ≤ spr + 3 * sc4 + 3 * sc3 ∧ 3 * sk4 + 2 * sk3 ≤ spr + 6 * sc4 + 3 * sc3 ∧
      sk4 ≤ spr + sc4 ∧ 2 * sk4 ≤ spr + 3 * sc4 ∧ 3 * sk4 ≤ spr + 6 * sc4 ∧
      sk3 ≤ spr + sc3 ∧ 2 * sk3 ≤ spr + 3 * sc3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hs := sum_le_sum fun c hc => (hpc c hc).2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [sum_add_distrib] at hs; exact hs
    · have hs := sum_le_sum fun c hc => (hpc c hc).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [sum_add_distrib, ← mul_sum] at hs; exact hs
    · have hs := sum_le_sum fun c hc => (hpc c hc).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [sum_add_distrib, ← mul_sum] at hs; exact hs
    · have hs := sum_le_sum fun c hc => (hpc c hc).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [sum_add_distrib, ← mul_sum] at hs; exact hs
    · have hs := sum_le_sum fun c hc => (hpc c hc).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [sum_add_distrib] at hs; exact hs
    · have hs := sum_le_sum fun c hc => (hpc c hc).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [sum_add_distrib, ← mul_sum] at hs; exact hs
    · have hs := sum_le_sum fun c hc => (hpc c hc).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [sum_add_distrib, ← mul_sum] at hs; exact hs
    · have hs := sum_le_sum fun c hc => (hpc c hc).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [sum_add_distrib] at hs; exact hs
    · have hs := sum_le_sum fun c hc => (hpc c hc).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [sum_add_distrib, ← mul_sum] at hs; exact hs
  -- 8. Tightness row 95!
  have htight : W0 = 1 → (!is_s1) = true → d3v = 0 → debv = 0 → u0c = 0 → u0q = 1 → s = 4 →
      E_bad.card = 0 → Q_6.card = 1 → remN L N v_i = 7 → q = 2 →
      17 * s ≤ spr + 4 * sc4 + 4 * sc3 := by
    intro hW01 hns hd3v0 hdeb0 hu0c0 hu0q1 hs4 hEb0 hQ61 hrem7 hq2
    have hne : v_i ≠ s1 := fun h => by simp [is_s1, h] at hns
    have hs1_Qc : s1 ∈ Q_cov6 := by by_contra h; have : u0q = 0 := if_neg (fun h' => h h'.2.2.2); omega
    have hQc1 : Q_cov6.card = 1 := by
      have h1 : 1 ≤ Q_cov6.card := card_pos.mpr ⟨s1, hs1_Qc⟩
      have h2 : Q_cov6.card ≤ Q_6.card := card_le_card inter_subset_left
      omega
    have hQo0 : Q_oth6 = ∅ := by
      have hpart := card_sdiff_add_card_inter Q_6 A_cov
      change Q_oth6.card + Q_cov6.card = Q_6.card at hpart
      exact card_eq_zero.mp (by clear * - hpart hQc1 hQ61; omega)
    have hper : ∀ c ∈ C_reach, 17 ≤ (∑ X ∈ colorBc c3 c, (X.1 ∩ N2pp).card.choose 2) + 4 * (B4c c).card + 4 * (B3c c).card := by
      intro c hcC
      have h2c4 : 2 * (B4c c).card + (B3c c).card ≤ 4 := by
        have hd4s1 := hW0_1_s1 hW01
        have hu0c_eq : u0c = min 3 (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card := by rw [hu0c_def, if_pos ⟨hW01, hne⟩]
        have hd3s1 : (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card = 0 := by omega
        have hs1_not : s1 ∉ colorU c3 c := fun hU => by
          obtain ⟨A, _, hs1A⟩ := mem_biUnion.mp hU
          have hAL := (mem_filter.mp A.2).1; have hA3 := (mem_filter.mp A.2).2; have hA4 := hb4 A.1 hAL
          by_cases h4 : A.1.card = 4
          · have : 0 < (L.filter fun b => b.card = 4 ∧ s1 ∈ b).card := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨hAL, h4, hs1A⟩⟩; omega
          · have : 0 < (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨hAL, by omega, hs1A⟩⟩; omega
        have h24 := two_c4_add_c3_le_four_of_u0_not_mem L hlin hb4 hn4 hno3 c3 hc3 s1 hd4s1 c hs1_not
        rw [show B4c c = _ from Finset.filter_congr_decidable _ _ _,
            show B3c c = _ from Finset.filter_congr_decidable _ _ _]
        exact h24
      have hbl := (hpc c hcC).2.2.2.2.2.2.2.2.2.1
      have hmc1 : (Q_cov6.filter fun x => ∃ e ∈ N_nonBase c, x ∈ e).card ≤ 1 :=
        (card_le_card (filter_subset _ _)).trans (le_of_eq hQc1)
      have hmo0 : (Q_oth6.filter fun x => ∃ e ∈ N_nonBase c, x ∈ e).card = 0 := by simp [hQo0]
      have heb0 : (N c ∩ N_base c).card = 0 := by
        have hle : (N c ∩ N_base c).card ≤ E_bad.card := card_le_card fun e he => mem_biUnion.mpr ⟨c, mem_univ c, (mem_inter.mp he).2⟩
        omega
      have hu0h0 : (if drop_u0 = true ∧ s1 ∈ colorU c3 c then 1 else 0) = 0 := by
        have hu0c_eq : u0c = min 3 (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card := by rw [hu0c_def, if_pos ⟨hW01, hne⟩]
        have hd3s1 : (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card = 0 := by omega
        have hd4s1 := hW0_1_s1 hW01
        have hnot : s1 ∉ colorU c3 c := fun hU => by
          obtain ⟨A, _, hs1A⟩ := mem_biUnion.mp hU
          have hAL := (mem_filter.mp A.2).1; have hA3 := (mem_filter.mp A.2).2; have hA4 := hb4 A.1 hAL
          by_cases h4 : A.1.card = 4
          · have : 0 < (L.filter fun b => b.card = 4 ∧ s1 ∈ b).card := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨hAL, h4, hs1A⟩⟩; omega
          · have : 0 < (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨hAL, by omega, hs1A⟩⟩; omega
        simp [hnot]
      have hge7 : 7 ≤ (∑ X ∈ B4c c, (X.1 ∩ N2pp).card) + ∑ X ∈ B3c c, (X.1 ∩ N2pp).card := by
        rw [hAu_card, hAc_card] at hbl
        change remN L N v_i + q ≤ (∑ X ∈ B4c c, (X.1 ∩ N2pp).card) + (∑ X ∈ B3c c, (X.1 ∩ N2pp).card) +
          (if drop_u0 = true ∧ s1 ∈ colorU c3 c then 1 else 0) +
          2 * (Q_cov6.filter fun x => ∃ e ∈ N_nonBase c, x ∈ e).card +
          (Q_oth6.filter fun x => ∃ e ∈ N_nonBase c, x ∈ e).card + 2 * (N c ∩ N_base c).card at hbl
        clear * - hbl hrem7 hq2 hmc1 hmo0 heb0 hu0h0; omega
      have hc := hpc c hcC
      have hconv_c := hc.2.2.2.2.2.2.2.2.2.2.2.2
      have hk3_le : (∑ X ∈ B3c c, (X.1 ∩ N2pp).card) ≤ 3 * (B3c c).card := by
        have h1 : (∑ X ∈ B3c c, (X.1 ∩ N2pp).card) + (if drop_u0 = true ∧ s1 ∈ colorU c3 c then 1 else 0) ≤ 3 * (B3c c).card :=
          hc.2.2.2.1
        clear * - h1; omega
      exact per_color_ge7_tight (B4c c).card (B3c c).card
        (∑ X ∈ B4c c, (X.1 ∩ N2pp).card) (∑ X ∈ B3c c, (X.1 ∩ N2pp).card)
        (∑ X ∈ colorBc c3 c, (X.1 ∩ N2pp).card.choose 2)
        h2c4 hc.2.2.1 hk3_le hge7
        hconv_c.1 hconv_c.2.1 hconv_c.2.2.1 hconv_c.2.2.2.1
        hconv_c.2.2.2.2.2.2.2.2.2.1 hconv_c.2.2.2.2.2.2.2.2.2.2
    have hs := sum_le_sum hper
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hs
    change s * 17 ≤ spr + 4 * sc4 + 4 * sc3 at hs; omega
  exact ⟨hsc4_le, hsc3_le, hs_le_blk, hrow50, hsc4_sdpc, hseb_le_ebad, hseb_le_max, hpack_sum,
    htwo_c4, hdrop_bounds, hnodrop, hblk_70, hblk_71, hblk_72, hblk_73, hblk_mB2,
    h74, h75, h76, h79, hlemA_bound, hconv, htight⟩
end

section
/-
## Pure-`ℕ` `rowsOf` verification bridge (split into fast opaque-`ℕ` helpers)
-/

def mkX (n3 t0 t1 t2 t3 sum_d3_P d3_u0 ebad sum_deb_r0 eb_d3_sum
    remv q6 qcov6 qoth6 qr1c qr1o sc4 sc3 sk4 sk3 spr sdpc_p sdpc_b
    smc smo seb su0h min_cov eb_qcov : ℕ) : ℕ → ℕ
  | 0 => n3 | 1 => t0 | 2 => t1 | 3 => t2 | 4 => t3
  | 5 => sum_d3_P | 6 => d3_u0 | 7 => ebad | 8 => sum_deb_r0 | 9 => eb_d3_sum
  | 10 => remv | 11 => q6 | 12 => qcov6 | 13 => qoth6 | 14 => qr1c | 15 => qr1o
  | 16 => sc4 | 17 => sc3 | 18 => sk4 | 19 => sk3 | 20 => spr
  | 21 => sdpc_p | 22 => sdpc_b | 23 => smc | 24 => smo | 25 => seb | 26 => su0h
  | 27 => smc | 28 => min_cov | 29 => smo | 30 => eb_qcov
  | _ => 0

private lemma forall_mem_append_iff {α : Type*} {P : α → Prop} {l₁ l₂ : List α}
    (h₁ : ∀ r ∈ l₁, P r) (h₂ : ∀ r ∈ l₂, P r) : ∀ r ∈ l₁ ++ l₂, P r := fun r hr =>
  (List.mem_append.mp hr).elim (h₁ r) (h₂ r)

private lemma forall_mem_cons_iff {α : Type*} {P : α → Prop} {a : α} {l : List α}
    (ha : P a) (hl : ∀ r ∈ l, P r) : ∀ r ∈ a :: l, P r := fun r hr =>
  (List.mem_cons.mp hr).elim (fun h => h ▸ ha) (hl r)

private lemma min_cov_row_aux (s qcov6 qr1c u0q u0_mc min_cov : ℕ)
    (hs_pos : 1 ≤ s) (hu0q_le1 : u0q ≤ 1) (h33 : qr1c + u0q ≤ qcov6)
    (h41 : min_cov = u0q * u0_mc + (qcov6 - qr1c - u0q) * (s - 1) + qr1c * (s - 2)) :
    (0 : ℤ) + -1 * (min_cov : ℤ) + ((s - 1 : ℕ) : ℤ) * (qcov6 : ℤ) +
      -(((s - 1 : ℕ) : ℤ) - ((s - 2 : ℕ) : ℤ)) * (qr1c : ℤ) ≤
      -((u0_mc : ℤ) - ((u0q * (s - 1) : ℕ) : ℤ)) ∨ u0q = 0 := by
  by_cases hu : u0q = 0
  · exact Or.inr hu
  · left
    have hu1 : u0q = 1 := by omega
    subst hu1
    by_cases hs1 : s = 1
    · subst hs1; simp at h41 ⊢; omega
    · have hs2 : 2 ≤ s := by omega
      have h1 : (((s - 1 : ℕ) : ℤ) - ((s - 2 : ℕ) : ℤ)) = 1 := by omega
      have h2 : (qcov6 - qr1c - 1) * (s - 1) + qr1c * (s - 2) + qr1c + (s - 1) = qcov6 * (s - 1) := by
        have hsplit : qcov6 = (qcov6 - qr1c - 1) + qr1c + 1 := by omega
        have hs' : s - 1 = (s - 2) + 1 := by omega
        calc (qcov6 - qr1c - 1) * (s - 1) + qr1c * (s - 2) + qr1c + (s - 1)
            = (qcov6 - qr1c - 1) * (s - 1) + qr1c * ((s - 2) + 1) + 1 * (s - 1) := by ring
          _ = (qcov6 - qr1c - 1) * (s - 1) + qr1c * (s - 1) + 1 * (s - 1) := by rw [← hs']
          _ = ((qcov6 - qr1c - 1) + qr1c + 1) * (s - 1) := by ring
          _ = qcov6 * (s - 1) := by rw [← hsplit]
      have hm : ((qcov6 * (s - 1) : ℕ) : ℤ) = ((s - 1 : ℕ) : ℤ) * (qcov6 : ℤ) := by push_cast; ring
      rw [h1]; simp only [one_mul] at h41 ⊢; omega

private lemma min_cov_row_zero (s qcov6 qr1c min_cov : ℕ)
    (hs_pos : 1 ≤ s) (h33 : qr1c ≤ qcov6)
    (h41 : min_cov = (qcov6 - qr1c) * (s - 1) + qr1c * (s - 2)) :
    (0 : ℤ) + -1 * (min_cov : ℤ) + ((s - 1 : ℕ) : ℤ) * (qcov6 : ℤ) +
      -(((s - 1 : ℕ) : ℤ) - ((s - 2 : ℕ) : ℤ)) * (qr1c : ℤ) ≤ 0 := by
  by_cases hs1 : s = 1
  · subst hs1; simp at h41 ⊢
  · have hs2 : 2 ≤ s := by omega
    have h1 : (((s - 1 : ℕ) : ℤ) - ((s - 2 : ℕ) : ℤ)) = 1 := by omega
    have h2 : (qcov6 - qr1c) * (s - 1) + qr1c * (s - 2) + qr1c = qcov6 * (s - 1) := by
      have hsplit : qcov6 = (qcov6 - qr1c) + qr1c := by omega
      have hs' : s - 1 = (s - 2) + 1 := by omega
      calc (qcov6 - qr1c) * (s - 1) + qr1c * (s - 2) + qr1c
          = (qcov6 - qr1c) * (s - 1) + qr1c * ((s - 2) + 1) := by ring
        _ = (qcov6 - qr1c) * (s - 1) + qr1c * (s - 1) := by rw [← hs']
        _ = ((qcov6 - qr1c) + qr1c) * (s - 1) := by ring
        _ = qcov6 * (s - 1) := by rw [← hsplit]
    have hm : ((qcov6 * (s - 1) : ℕ) : ℤ) = ((s - 1 : ℕ) : ℤ) * (qcov6 : ℤ) := by push_cast; ring
    rw [h1]; omega

-- Helper 1: rows 0..7
private lemma rows_b1 (x : ℕ → ℕ) (W1 p : ℕ) (d3_u0_is0 : Bool)
    (hp13 : p ≤ 13) (hW124 : W1 ≤ 24)
    (hn3_lo : 2 ≤ x 0) (hn3_hi : x 0 ≤ 7)
    (ht_sum : x 1 + x 2 + x 3 + x 4 = x 0)
    (hd3_sum : x 2 + 2 * x 3 + 3 * x 4 = x 5)
    (ht01 : 3 * x 1 + x 2 + 36 ≤ ch2 (13 - p) + 3 * W1)
    (hS : 6 * x 0 + 3 * (24 - W1) + (if d3_u0_is0 then 13 - p else 0) ≤ 12 * (13 - p) + 2 * x 5) :
    ∀ r ∈ [ ([(0, -1)], -2), ([(0, 1)], 7),
      ([(1, 1), (2, 1), (3, 1), (4, 1), (0, -1)], 0),
      ([(1, -1), (2, -1), (3, -1), (4, -1), (0, 1)], 0),
      ([(2, 1), (3, 2), (4, 3), (5, -1)], 0),
      ([(2, -1), (3, -2), (4, -3), (5, 1)], 0),
      ([(1, 3), (2, 1)], (ch2 (13 - p) : ℤ) - 36 + ((3 * W1 : ℕ) : ℤ)),
      ([(0, 6), (5, -2)], (12 * (13 - p) : ℤ) - (3 * (24 - W1) : ℤ) - (if d3_u0_is0 then (13 - p : ℤ) else 0)) ],
      dotS r.1 x ≤ r.2 := by
  intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (dsimp only [dotS, List.foldl_cons, List.foldl_nil]; try split_ifs at hS ⊢)
  all_goals omega

-- Helper 2: rows 8..13 (all 3 branches unified!)
private lemma rows_b2_A (x : ℕ → ℕ) (u0c r1 r2 max_d3_r2 p_pos : ℕ)
    (h1 : u0c ≤ 2 → x 6 = u0c) (h2 : 3 ≤ u0c → 3 ≤ x 6 ∧ x 6 ≤ 6)
    (h3 : r1 + 2 * r2 + x 6 ≤ x 5) (h4 : x 5 ≤ x 6 + r1 + max_d3_r2 * r2)
    (h5 : x 1 + x 6 ≤ x 0) (h6 : x 3 + 3 * x 4 ≤ ch2 p_pos) :
    ∀ r ∈ [ ([(6, 1)], if u0c ≤ 2 then (u0c : ℤ) else 6),
      ([(6, -1)], -(if u0c ≤ 2 then (u0c : ℤ) else 3)),
      ([(5, -1), (6, 1)], -((r1 + 2 * r2 : ℕ) : ℤ)),
      ([(5, 1), (6, -1)], ((r1 + max_d3_r2 * r2 : ℕ) : ℤ)),
      ([(0, -1), (1, 1), (6, 1)], 0),
      ([(3, 1), (4, 3)], (ch2 p_pos : ℤ)) ], dotS r.1 x ≤ r.2 := by
  intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (dsimp only [dotS, List.foldl_cons, List.foldl_nil]; try split_ifs)
  all_goals omega

private lemma rows_b2_BC (x : ℕ → ℕ) (c_lo c_hi c_t0 r1 r2 max_d3_r2 p_pos : ℕ)
    (h1 : x 6 = 0) (h2 : c_lo + r1 + 2 * r2 ≤ x 5) (h3 : x 5 ≤ c_hi + r1 + max_d3_r2 * r2)
    (h4 : x 1 + c_t0 ≤ x 0) (h5 : x 3 + 3 * x 4 ≤ ch2 p_pos) :
    ∀ r ∈ [ ([(6, 1)], 0), ([(6, -1)], 0),
      ([(5, -1)], -((c_lo + r1 + 2 * r2 : ℕ) : ℤ)),
      ([(5, 1)], ((c_hi + r1 + max_d3_r2 * r2 : ℕ) : ℤ)),
      ([(0, -1), (1, 1)], -(c_t0 : ℤ)),
      ([(3, 1), (4, 3)], (ch2 p_pos : ℤ)) ], dotS r.1 x ≤ r.2 := by
  intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega)

-- Helper 3: rows 14..21
private lemma rows_b3 (x : ℕ → ℕ) (debv r0 r1 max_eb m_sh : ℕ)
    (h1 : max_eb ≤ x 7 + m_sh) (h2 : debv ≤ x 7) (h3 : x 7 ≤ max_eb)
    (h4 : 2 * ch2 r0 + r0 * r1 ≤ x 8 + 2 * m_sh) (h5 : 2 * x 7 ≤ x 8 + r0 * r1)
    (h6 : x 7 + ch2 r0 ≤ x 8 + m_sh) (h7 : x 7 ≤ x 8) (h8 : x 8 ≤ 2 * x 7) :
    ∀ r ∈ [ ([(7, -1)], -((max_eb : ℤ) - (m_sh : ℤ))),
      ([(7, -1)], -(debv : ℤ)), ([(7, 1)], (max_eb : ℤ)),
      ([(8, -1)], -(((2 * ch2 r0 + r0 * r1 : ℕ) : ℤ) - ((2 * m_sh : ℕ) : ℤ))),
      ([(8, -1), (7, 2)], ((r0 * r1 : ℕ) : ℤ)),
      ([(8, -1), (7, 1)], -((ch2 r0 : ℤ) - (m_sh : ℤ))),
      ([(8, -1), (7, 1)], 0), ([(8, 1), (7, -2)], 0) ], dotS r.1 x ≤ r.2 := by
  intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega)

-- Helper 4: rows 22..29
private lemma rows_b5 (x : ℕ → ℕ) (d2v_rem q : ℕ)
    (h1 : 7 ≤ x 10) (h2 : x 10 + q ≤ d2v_rem) (h3 : x 11 = x 12 + x 13) (h4 : x 12 ≤ q) :
    ∀ r ∈ [ ([(10, -1)], -7), ([(10, 1)], (d2v_rem : ℤ) - (q : ℤ)),
      ([(11, 1), (12, -1), (13, -1)], 0), ([(11, -1), (12, 1), (13, 1)], 0),
      ([(12, 1)], (q : ℤ)) ], dotS r.1 x ≤ r.2 := by
  intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals (dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega)

-- Helper 5: base30_37
private lemma rows_base30_37 (x : ℕ → ℕ) (r0 r1 r_unadj u0q_eff u0_in_Q6_lb u0_in_Q6_ub r0_rem r1_rem q_r1_extra : ℕ)
    (h30 : u0q_eff ≤ x 12) (h31 : x 12 ≤ r_unadj + u0q_eff)
    (h32 : u0_in_Q6_lb - u0q_eff ≤ x 13) (h33 : x 14 + u0q_eff ≤ x 12)
    (h34 : x 15 + (u0_in_Q6_lb - u0q_eff) ≤ x 13) (h35 : x 14 + x 15 ≤ r1_rem)
    (h36 : x 11 ≤ u0_in_Q6_ub + r0_rem + x 14 + x 15)
    (h37 : x 7 + r0 * (x 14 + x 15) ≤ ch2 r0 + r0 * (r1 - q_r1_extra)) :
    ∀ r ∈ [ ([(12, -1)], -(u0q_eff : ℤ)),
      ([(12, 1)], ((r_unadj + u0q_eff : ℕ) : ℤ)),
      ([(13, -1)], -((u0_in_Q6_lb - u0q_eff : ℕ) : ℤ)),
      ([(14, 1), (12, -1)], -(u0q_eff : ℤ)),
      ([(15, 1), (13, -1)], -((u0_in_Q6_lb - u0q_eff : ℕ) : ℤ)),
      ([(14, 1), (15, 1)], (r1_rem : ℤ)),
      ([(11, 1), (14, -1), (15, -1)], ((u0_in_Q6_ub + r0_rem : ℕ) : ℤ)),
      ([(7, 1), (14, (r0 : ℤ)), (15, (r0 : ℤ))], ((ch2 r0 + r0 * (r1 - q_r1_extra) : ℕ) : ℤ)) ],
      dotS r.1 x ≤ r.2 := by
  intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]
    have hm : (r0 : ℤ) * (x 14 : ℤ) + (r0 : ℤ) * (x 15 : ℤ) = ((r0 * (x 14 + x 15) : ℕ) : ℤ) := by push_cast; ring
    omega

-- Helper 6: rows 38..42 (is_s1 = false)
private lemma rows_b6_false (x : ℕ → ℕ) (W0 r0 r1 u0c s u0q_eff u0_cc u0_co u0_mc c_r0_cov c_r0_oth r0_rem debv_in_r0 : ℕ)
    (hs_pos : 1 ≤ s) (hu0q_le1 : u0q_eff ≤ 1) (hu0mc0 : u0q_eff = 0 → u0_mc = 0)
    (h33 : x 14 + u0q_eff ≤ x 12)
    (h38 : x 27 + x 14 * c_r0_cov + u0q_eff * c_r0_cov ≤ x 12 * c_r0_cov + u0_cc)
    (h39 : if W0 == 1 && u0c ≤ 1 then
        x 29 + x 15 * (c_r0_oth - 1) + (1 - u0q_eff) * c_r0_oth ≤ x 13 * c_r0_oth + u0_co
      else x 29 + x 15 * (c_r0_oth - 1) ≤ x 13 * c_r0_oth + (u0_co - c_r0_oth))
    (h40a : r0 + r1 ≤ 4 → x 27 + x 29 + x 12 + x 8 ≤ u0_cc + u0_co + u0q_eff + 3 * r0_rem + debv_in_r0 + x 14 + x 15)
    (h40b : 5 ≤ r0 + r1 → 1 ≤ r0 → x 11 = 0)
    (h41 : x 28 = u0q_eff * u0_mc + (x 12 - x 14 - u0q_eff) * (s - 1) + x 14 * (s - 2))
    (h42a : 2 < s → x 14 = 0) (h42b : 3 < s → x 12 = u0q_eff) :
    ∀ r ∈ [ ([(27, 1), (12, -(c_r0_cov : ℤ)), (14, (c_r0_cov : ℤ))], (u0_cc : ℤ) - (u0q_eff * c_r0_cov : ℤ)),
      if W0 == 1 && u0c ≤ 1 then
        ([(29, 1), (13, -(c_r0_oth : ℤ)), (15, ((c_r0_oth - 1 : ℕ) : ℤ))], (u0_co : ℤ) - (((1 - u0q_eff) * c_r0_oth : ℕ) : ℤ))
      else
        ([(29, 1), (13, -(c_r0_oth : ℤ)), (15, ((c_r0_oth - 1 : ℕ) : ℤ))], ((u0_co - c_r0_oth : ℕ) : ℤ)),
      if r0 + r1 ≤ 4 then
        ([(27, 1), (29, 1), (12, 1), (8, 1), (14, -1), (15, -1)], ((u0_cc + u0_co + u0q_eff + 3 * r0_rem + debv_in_r0 : ℕ) : ℤ))
      else if 1 ≤ r0 then ([(11, 1)], 0) else ([], 0),
      ([(28, -1), (12, ((s - 1 : ℕ) : ℤ)), (14, -(((s - 1 : ℕ) : ℤ) - ((s - 2 : ℕ) : ℤ)))],
       -((u0_mc : ℤ) - ((u0q_eff * (s - 1) : ℕ) : ℤ))),
      if 3 < s then ([(12, 1)], (u0q_eff : ℤ)) else if 2 < s then ([(14, 1)], 0) else ([], 0) ],
      dotS r.1 x ≤ r.2 := by
  intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; simp only [Int.neg_mul]
    have hm1 : ((x 12 * c_r0_cov : ℕ) : ℤ) = (c_r0_cov : ℤ) * (x 12 : ℤ) := by push_cast; ring
    have hm2 : ((x 14 * c_r0_cov : ℕ) : ℤ) = (c_r0_cov : ℤ) * (x 14 : ℤ) := by push_cast; ring
    have hm3 : ((u0q_eff * c_r0_cov : ℕ) : ℤ) = (u0q_eff : ℤ) * (c_r0_cov : ℤ) := by push_cast; ring
    omega
  · by_cases hW1u1 : (W0 == 1 && u0c ≤ 1) = true
    · rw [if_pos hW1u1]; rw [if_pos hW1u1] at h39
      dsimp only [dotS, List.foldl_cons, List.foldl_nil]; simp only [Int.neg_mul]
      have hm1 : ((x 13 * c_r0_oth : ℕ) : ℤ) = (c_r0_oth : ℤ) * (x 13 : ℤ) := by push_cast; ring
      have hm2 : ((x 15 * (c_r0_oth - 1) : ℕ) : ℤ) = ((c_r0_oth - 1 : ℕ) : ℤ) * (x 15 : ℤ) := by push_cast; ring
      omega
    · rw [if_neg hW1u1]; rw [if_neg hW1u1] at h39
      dsimp only [dotS, List.foldl_cons, List.foldl_nil]; simp only [Int.neg_mul]
      have hm1 : ((x 13 * c_r0_oth : ℕ) : ℤ) = (c_r0_oth : ℤ) * (x 13 : ℤ) := by push_cast; ring
      have hm2 : ((x 15 * (c_r0_oth - 1) : ℕ) : ℤ) = ((c_r0_oth - 1 : ℕ) : ℤ) * (x 15 : ℤ) := by push_cast; ring
      omega
  · by_cases hle4 : r0 + r1 ≤ 4
    · rw [if_pos hle4]; have h40 := h40a hle4
      dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
    · rw [if_neg hle4]; by_cases hr0p : 1 ≤ r0
      · rw [if_pos hr0p]; have h0 := h40b (by omega) hr0p
        dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
      · rw [if_neg hr0p]; rfl
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]
    rcases min_cov_row_aux s (x 12) (x 14) u0q_eff u0_mc (x 28) hs_pos hu0q_le1 h33 h41 with hle | hz
    · exact hle
    · have hm0 := hu0mc0 hz
      rw [hz, hm0]; simp only [zero_mul, Nat.cast_zero, sub_self, neg_zero]
      simp only [hz, zero_mul, zero_add, Nat.sub_zero, add_zero] at h41 h33
      exact min_cov_row_zero s (x 12) (x 14) (x 28) hs_pos h33 h41
  · by_cases hs3 : 3 < s
    · rw [if_pos hs3]; have h0 := h42b hs3; dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
    · rw [if_neg hs3]; by_cases hs2 : 2 < s
      · rw [if_pos hs2]; have h0 := h42a hs2; dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
      · rw [if_neg hs2]; rfl

-- Helper 7: rows 47..64
private lemma rows_b9 (x : ℕ → ℕ) (W0 : ℕ) (is_s1 : Bool) (d4v d3v debv u0c s q extra_blk_c0 dp_budget debv_in_r0 u0q_eff max_eb_per_col : ℕ)
    (hx27 : x 27 = x 23) (hx29 : x 29 = x 24)
    (h1 : x 16 ≤ 6 - d4v) (h2 : x 17 + d3v ≤ x 0) (h3 : s ≤ x 16 + x 17)
    (h4 : x 16 + x 17 + q + debv + d4v + d3v + extra_blk_c0 ≤ 6 + x 0)
    (h5 : x 21 + x 22 ≤ dp_budget) (h6 : x 16 ≤ s + x 21)
    (h7 : x 28 ≤ x 23 + x 30) (h8 : x 30 ≤ 2 * x 25) (h9 : x 30 + debv_in_r0 ≤ x 8)
    (h10 : x 30 + s * (x 14 + u0q_eff) ≤ s * x 12)
    (h11 : x 23 ≤ s * x 12) (h12 : x 24 ≤ s * x 13)
    (h13 : x 25 + debv ≤ x 7) (h14 : x 25 ≤ s * max_eb_per_col)
    (h15 : 4 * x 16 + 3 * x 17 + 2 * x 25 + x 23 + x 24 ≤ 12 * s)
    (h16 : (W0 == 1 && (is_s1 || u0c == 0)) = true → 2 * x 16 + x 17 ≤ 4 * s) :
    ∀ r ∈ [ ([(16, 1)], ((6 - d4v : ℕ) : ℤ)),
      ([(17, 1), (0, -1)], -(d3v : ℤ)), ([(16, -1), (17, -1)], -(s : ℤ)),
      ([(16, 1), (17, 1), (0, -1)], (6 : ℤ) - (d4v : ℤ) - (d3v : ℤ) - (q : ℤ) - (debv : ℤ) - (extra_blk_c0 : ℤ)),
      ([(21, 1), (22, 1)], (dp_budget : ℤ)), ([(16, 1), (21, -1)], (s : ℤ)),
      ([(23, -1), (30, -1), (28, 1)], 0), ([(30, 1), (25, -2)], 0),
      ([(30, 1), (8, -1)], -(debv_in_r0 : ℤ)),
      ([(30, 1), (12, -(s : ℤ)), (14, (s : ℤ))], -((s * u0q_eff : ℕ) : ℤ)),
      ([(23, 1), (27, -1)], 0), ([(23, 1), (12, -(s : ℤ))], 0),
      ([(24, 1), (29, -1)], 0), ([(24, 1), (13, -(s : ℤ))], 0),
      ([(25, 1), (7, -1)], -(debv : ℤ)), ([(25, 1)], ((s * max_eb_per_col : ℕ) : ℤ)),
      ([(16, 4), (17, 3), (25, 2), (23, 1), (24, 1)], ((12 * s : ℕ) : ℤ)),
      if W0 == 1 && (is_s1 || u0c == 0) then ([(16, 2), (17, 1)], ((4 * s : ℕ) : ℤ)) else ([], 0) ],
      dotS r.1 x ≤ r.2 := by
  intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; simp only [Int.neg_mul]
    have hm1 : ((s * (x 14 + u0q_eff) : ℕ) : ℤ) = (s : ℤ) * (x 14 : ℤ) + ((s * u0q_eff : ℕ) : ℤ) := by push_cast; ring
    have hm2 : ((s * x 12 : ℕ) : ℤ) = (s : ℤ) * (x 12 : ℤ) := by push_cast; ring
    omega
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; simp only [Int.neg_mul]
    have hm : ((s * x 12 : ℕ) : ℤ) = (s : ℤ) * (x 12 : ℤ) := by push_cast; ring
    omega
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; simp only [Int.neg_mul]
    have hm : ((s * x 13 : ℕ) : ℤ) = (s : ℤ) * (x 13 : ℤ) := by push_cast; ring
    omega
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
  · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
  · by_cases h : (W0 == 1 && (is_s1 || u0c == 0)) = true
    · rw [if_pos h]; have h' := h16 h; dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
    · rw [if_neg h]; rfl

-- Helper 8: rows 70..79
private lemma rows_b11_12 (x : ℕ → ℕ) (d4v d3v debv s q r_unadj d2v_eff d2v_rem : ℕ)
    (has_lemB : Bool) (modeB u0q : ℕ)
    (hblk70 : s * x 10 ≤ x 18 + x 19 + x 26 + x 23 + x 24 + 2 * x 25)
    (hblk71 : s * x 10 + s * q ≤ x 18 + x 19 + x 26 + 2 * x 23 + x 24 + 2 * x 25)
    (hblk72 : s * x 10 ≤ x 18 + x 19 + x 26 + x 23 + x 24 + s * r_unadj)
    (hblk73 : s * x 10 + s * q ≤ x 18 + x 19 + x 26 + 2 * x 23 + x 24 + s * r_unadj)
    (hblkmB2 : has_lemB = true → modeB = 2 → u0q = 1 →
      s * x 10 + s ≤ x 18 + x 19 + x 23 + x 26 + x 24 + 2 * x 25)
    (h74 : x 18 ≤ 4 * x 16) (h75 : x 19 + x 26 ≤ 3 * x 17)
    (h76 : x 18 + x 19 ≤ s * d2v_eff)
    (h77 : (4 - d4v - d3v) * x 16 ≤ x 18 + debv)
    (h78 : (3 - d4v - d3v) * x 17 ≤ x 19 + x 26 + x 9)
    (h79 : 4 * x 16 + 3 * x 17 ≤ x 18 + x 19 + x 26 + s * (12 - d2v_rem)) :
    ∀ r ∈ ((if has_lemB && modeB == 2 && u0q == 1 then
        [([(18, -1), (19, -1), (23, -1), (26, -1), (24, -1), (25, -2), (10, (s : ℤ))], -(s : ℤ)),
         if q == 1 then ([(18, -1), (19, -1), (26, -1), (23, -1), (24, -1), (25, -2), (10, (s : ℤ))], -(s : ℤ))
         else ([(18, -1), (19, -1), (26, -1), (23, -2), (24, -1), (25, -2), (10, (s : ℤ))], -((s * q : ℕ) : ℤ))]
      else
        [([(18, -1), (19, -1), (26, -1), (23, -1), (24, -1), (25, -2), (10, (s : ℤ))], 0),
         ([(18, -1), (19, -1), (26, -1), (23, -2), (24, -1), (25, -2), (10, (s : ℤ))], -((s * q : ℕ) : ℤ))]) ++
      [([(18, -1), (19, -1), (26, -1), (23, -1), (24, -1), (10, (s : ℤ))], ((s * r_unadj : ℕ) : ℤ)),
       ([(18, -1), (19, -1), (26, -1), (23, -2), (24, -1), (10, (s : ℤ))], (s : ℤ) * ((r_unadj : ℤ) - (q : ℤ)))]) ++
      [ ([(18, 1), (16, -4)], 0), ([(19, 1), (17, -3), (26, 1)], 0),
        ([(18, 1), (19, 1)], ((s * d2v_eff : ℕ) : ℤ)),
        ([(18, -1), (16, ((4 - d4v - d3v : ℕ) : ℤ))], (debv : ℤ)),
        ([(19, -1), (26, -1), (17, ((3 - d4v - d3v : ℕ) : ℤ)), (9, -1)], 0),
        ([(18, -1), (19, -1), (26, -1), (16, 4), (17, 3)], ((s * (12 - d2v_rem) : ℕ) : ℤ)) ],
      dotS r.1 x ≤ r.2 := by
  have hm1 : ((s * x 10 : ℕ) : ℤ) = (s : ℤ) * (x 10 : ℤ) := by push_cast; ring
  apply forall_mem_append_iff
  · apply forall_mem_append_iff
    · by_cases h : (has_lemB && modeB == 2 && u0q == 1) = true
      · rw [if_pos h]
        have h' := h; simp only [Bool.and_eq_true, beq_iff_eq] at h'
        have hm := hblkmB2 h'.1.1 h'.1.2 h'.2
        refine forall_mem_cons_iff ?_ (forall_mem_cons_iff ?_ (fun _ h => absurd h (List.not_mem_nil)))
        · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
        · by_cases hq1 : (q == 1) = true
          · rw [if_pos hq1]; dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
          · rw [if_neg hq1]; dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
      · rw [if_neg h]
        refine forall_mem_cons_iff ?_ (forall_mem_cons_iff ?_ (fun _ h => absurd h (List.not_mem_nil)))
        · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
        · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
    · refine forall_mem_cons_iff ?_ (forall_mem_cons_iff ?_ (fun _ h => absurd h (List.not_mem_nil)))
      · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
      · dsimp only [dotS, List.foldl_cons, List.foldl_nil]
        have hm2 : (s : ℤ) * ((r_unadj : ℤ) - (q : ℤ)) = ((s * r_unadj : ℕ) : ℤ) - ((s * q : ℕ) : ℤ) := by push_cast; ring
        omega
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
    · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
    · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
    · dsimp only [dotS, List.foldl_cons, List.foldl_nil]
      have hm : (((4 - d4v - d3v) * x 16 : ℕ) : ℤ) = ((4 - d4v - d3v : ℕ) : ℤ) * (x 16 : ℤ) := by push_cast; ring
      omega
    · dsimp only [dotS, List.foldl_cons, List.foldl_nil]
      have hm : (((3 - d4v - d3v) * x 17 : ℕ) : ℤ) = ((3 - d4v - d3v : ℕ) : ℤ) * (x 17 : ℤ) := by push_cast; ring
      omega
    · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega

-- Helper 9: rows 86..99
private lemma rows_b15_16 (x : ℕ → ℕ) (W0 : ℕ) (is_s1 drop_u0 : Bool)
    (d4v d3v debv r0 r1 u0c u0q s mp r4p r3p l4 l3 : ℕ)
    (hsc4_le : x 16 ≤ 6 - d4v) (hsc3_le : x 17 + d3v ≤ x 0)
    (hsu_le : drop_u0 = true → x 26 ≤ x 6)
    (hconv : x 18 + x 19 ≤ x 20 + x 16 + x 17 ∧ 2 * x 18 + x 19 ≤ x 20 + 3 * x 16 + x 17 ∧
      2 * x 18 + 2 * x 19 ≤ x 20 + 3 * x 16 + 3 * x 17 ∧ 3 * x 18 + 2 * x 19 ≤ x 20 + 6 * x 16 + 3 * x 17 ∧
      x 18 ≤ x 20 + x 16 ∧ 2 * x 18 ≤ x 20 + 3 * x 16 ∧ 3 * x 18 ≤ x 20 + 6 * x 16 ∧
      x 19 ≤ x 20 + x 17 ∧ 2 * x 19 ≤ x 20 + 3 * x 17)
    (htight : (W0 == 1 && !is_s1 && d3v == 0 && debv == 0 && r0 == 1 && r1 == 0 && u0c == 0 && u0q == 1 && s == 4) = true →
      17 * s ≤ x 20 + 4 * x 16 + 4 * x 17)
    (h96 : x 20 ≤ mp) (h97 : x 20 + (6 - d4v - x 16) * r4p ≤ mp + l4 * debv)
    (h98 : x 20 + (x 0 - d3v - x 17) * r3p ≤ mp + l3 * (x 9 + if drop_u0 then x 6 - x 26 else 0))
    (h99 : x 20 + (6 - d4v - x 16) * r4p + (x 0 - d3v - x 17) * r3p ≤
      mp + l4 * debv + l3 * (x 9 + if drop_u0 then x 6 - x 26 else 0)) :
    ∀ r ∈ [ ([(20, -1), (18, 1), (16, -1), (19, 1), (17, -1)], 0),
      ([(20, -1), (18, 2), (16, -3), (19, 1), (17, -1)], 0),
      ([(20, -1), (18, 2), (16, -3), (19, 2), (17, -3)], 0),
      ([(20, -1), (18, 3), (16, -6), (19, 2), (17, -3)], 0),
      ([(20, -1), (18, 1), (16, -1)], 0),
      ([(20, -1), (18, 2), (16, -3)], 0),
      ([(20, -1), (18, 3), (16, -6)], 0),
      ([(20, -1), (19, 1), (17, -1)], 0),
      ([(20, -1), (19, 2), (17, -3)], 0),
      if W0 == 1 && !is_s1 && d3v == 0 && debv == 0 && r0 == 1 && r1 == 0 && u0c == 0 && u0q == 1 && s == 4
      then ([(20, -1), (16, -4), (17, -4)], -((17 * s : ℕ) : ℤ)) else ([], 0),
      ([(20, 1)], (mp : ℤ)),
      ([(20, 1), (16, -(r4p : ℤ))], (mp : ℤ) - (((6 - d4v) * r4p : ℕ) : ℤ) + ((l4 * debv : ℕ) : ℤ)) ] ++
      (if drop_u0 then
        [([(20, 1), (17, -(r3p : ℤ)), (0, (r3p : ℤ)), (9, -(l3 : ℤ)), (26, (l3 : ℤ)), (6, -(l3 : ℤ))], ((mp + d3v * r3p : ℕ) : ℤ)),
         ([(20, 1), (16, -(r4p : ℤ)), (17, -(r3p : ℤ)), (0, (r3p : ℤ)), (9, -(l3 : ℤ)), (26, (l3 : ℤ)), (6, -(l3 : ℤ))],
          (mp : ℤ) - (((6 - d4v) * r4p : ℕ) : ℤ) + ((d3v * r3p + l4 * debv : ℕ) : ℤ))]
      else
        [([(20, 1), (17, -(r3p : ℤ)), (0, (r3p : ℤ)), (9, -(l3 : ℤ))], ((mp + d3v * r3p : ℕ) : ℤ)),
         ([(20, 1), (16, -(r4p : ℤ)), (17, -(r3p : ℤ)), (0, (r3p : ℤ)), (9, -(l3 : ℤ))],
          (mp : ℤ) - (((6 - d4v) * r4p : ℕ) : ℤ) + ((d3v * r3p + l4 * debv : ℕ) : ℤ))]),
      dotS r.1 x ≤ r.2 := by
  have hm4 : (((6 - d4v - x 16) * r4p : ℕ) : ℤ) + (r4p : ℤ) * (x 16 : ℤ) = (((6 - d4v) * r4p : ℕ) : ℤ) := by
    have : (6 - d4v - x 16) * r4p + r4p * x 16 = (6 - d4v) * r4p := by
      rw [Nat.mul_comm r4p, ← Nat.add_mul, Nat.sub_add_cancel hsc4_le]
    have hcast := congrArg (Nat.cast (R := ℤ)) this
    simpa only [Nat.cast_add, Nat.cast_mul] using hcast
  have hm3 : (((x 0 - d3v - x 17) * r3p : ℕ) : ℤ) + (r3p : ℤ) * (x 17 : ℤ) + ((d3v * r3p : ℕ) : ℤ) = (r3p : ℤ) * (x 0 : ℤ) := by
    have : (x 0 - d3v - x 17) * r3p + r3p * x 17 + d3v * r3p = r3p * x 0 := by
      have h1 : x 0 - d3v - x 17 + x 17 + d3v = x 0 := by omega
      calc (x 0 - d3v - x 17) * r3p + r3p * x 17 + d3v * r3p
          = (x 0 - d3v - x 17 + x 17 + d3v) * r3p := by ring
        _ = x 0 * r3p := by rw [h1]
        _ = r3p * x 0 := by ring
    have hcast := congrArg (Nat.cast (R := ℤ)) this
    simpa only [Nat.cast_add, Nat.cast_mul] using hcast
  apply forall_mem_append_iff
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hconv
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
    · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
    · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
    · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
    · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
    · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
    · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
    · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
    · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
    · by_cases ht : (W0 == 1 && !is_s1 && d3v == 0 && debv == 0 && r0 == 1 && r1 == 0 && u0c == 0 && u0q == 1 && s == 4) = true
      · rw [if_pos ht]; have h' := htight ht; dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
      · rw [if_neg ht]; rfl
    · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; omega
    · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; simp only [Int.neg_mul]; omega
  · by_cases hd : drop_u0 = true
    · rw [if_pos hd]; simp only [hd, ↓reduceIte] at h98 h99
      have hsu := hsu_le hd
      have hml3 : ((l3 * (x 9 + (x 6 - x 26)) : ℕ) : ℤ) =
          (l3 : ℤ) * (x 9 : ℤ) + (l3 : ℤ) * (x 6 : ℤ) - (l3 : ℤ) * (x 26 : ℤ) := by
        have : l3 * (x 9 + (x 6 - x 26)) + l3 * x 26 = l3 * x 9 + l3 * x 6 := by
          have h1 : x 9 + (x 6 - x 26) + x 26 = x 9 + x 6 := by omega
          calc l3 * (x 9 + (x 6 - x 26)) + l3 * x 26
              = l3 * (x 9 + (x 6 - x 26) + x 26) := by ring
            _ = l3 * (x 9 + x 6) := by rw [h1]
            _ = l3 * x 9 + l3 * x 6 := by ring
        have hcast := congrArg (Nat.cast (R := ℤ)) this
        have hcast' : ((l3 * (x 9 + (x 6 - x 26)) : ℕ) : ℤ) + (l3 : ℤ) * (x 26 : ℤ) =
            (l3 : ℤ) * (x 9 : ℤ) + (l3 : ℤ) * (x 6 : ℤ) := by
          simpa only [Nat.cast_add, Nat.cast_mul] using hcast
        omega
      refine forall_mem_cons_iff ?_ (forall_mem_cons_iff ?_ (fun _ h => absurd h (List.not_mem_nil)))
      · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; simp only [Int.neg_mul]; omega
      · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; simp only [Int.neg_mul]; omega
    · rw [if_neg hd]; rw [if_neg hd, add_zero] at h98 h99
      have hml3 : ((l3 * x 9 : ℕ) : ℤ) = (l3 : ℤ) * (x 9 : ℤ) := by push_cast; ring
      refine forall_mem_cons_iff ?_ (forall_mem_cons_iff ?_ (fun _ h => absurd h (List.not_mem_nil)))
      · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; simp only [Int.neg_mul]; omega
      · dsimp only [dotS, List.foldl_cons, List.foldl_nil]; simp only [Int.neg_mul]; omega

set_option maxHeartbeats 800000 in
lemma rowsOf_all_hold
    (W0 : ℕ) (is_s1 : Bool) (W1 d3v debv r0 r1 u0c u0q s modeA modeB : ℕ)
    (n3 t0 t1 t2 t3 sum_d3_P d3_u0 ebad sum_deb_r0 eb_d3_sum
     remv q6 qcov6 qoth6 qr1c qr1o sc4 sc3 sk4 sk3 spr sdpc_p sdpc_b
     smc smo seb su0h min_cov eb_qcov : ℕ)
    (hW0_le1 : W0 ≤ 1)
    (h3W0_W1 : 3 * W0 + W1 ≤ 6)
    (hW1_pos_0 : W0 = 0 → 1 ≤ W1)
    (hdeb_le_d2 : debv ≤ (if (if W0 == 1 && is_s1 then 0 else 1) == 0 then 12 else 9) - 2 * d3v)
    (h2d3_le : 2 * d3v ≤ (if (if W0 == 1 && is_s1 then 0 else 1) == 0 then 12 else 9))
    (hr01_le : r0 + r1 ≤ if W0 == 1 then W1 else W1 - 1)
    (hs_pos : 1 ≤ s)
    (hs_le_av : s ≤ 7 - (if W0 == 1 && is_s1 then 0 else 1) - d3v - debv)
    (hu0q_le1 : u0q ≤ 1)
    (hu0q_eq : (if W0 == 1 && !is_s1 && u0c ≤ 2 then u0q else 0) = u0q)
    (hn3_lo : 2 ≤ n3) (hn3_hi : n3 ≤ 7)
    (ht_sum : t0 + t1 + t2 + t3 = n3)
    (hd3_sum : t1 + 2 * t2 + 3 * t3 = sum_d3_P)
    (ht01 : 3 * t0 + t1 + 36 ≤ ch2 (13 - (W0 + W1)) + 3 * W1)
    (hS_bound : 6 * n3 + 3 * (24 - W1) +
      (if (W0 == 1 && ((is_s1 && d3v == 0) || (!is_s1 && u0c == 0))) then 13 - (W0 + W1) else 0) ≤
      12 * (13 - (W0 + W1)) + 2 * sum_d3_P)
    (h8_13_A : W0 = 1 → is_s1 = false →
      (u0c ≤ 2 → d3_u0 = u0c) ∧ (3 ≤ u0c → 3 ≤ d3_u0 ∧ d3_u0 ≤ 6) ∧
      r1 + 2 * ((if W0 == 1 then W1 else W1 - 1) - r0 - r1) + d3_u0 ≤ sum_d3_P ∧
      sum_d3_P ≤ d3_u0 + r1 + ((9 - ((if (W0 == 1 && ((is_s1 && d3v == 0) || (!is_s1 && u0c == 0))) then 1 else 0) +
        ((r0 + (if W0 == 0 && is_s1 && d3v == 0 then 1 else 0)) -
          (if (6 - 3 * W0 - W1) == 0 then 0 else if (6 - 3 * W0 - W1) ≤ 2 then 1 else 3)))) / 2) *
        ((if W0 == 1 then W1 else W1 - 1) - r0 - r1) ∧
      t0 + d3_u0 ≤ n3 ∧
      t2 + 3 * t3 ≤ ch2 ((if 1 ≤ u0c then 1 else 0) + r1 + ((if W0 == 1 then W1 else W1 - 1) - r0 - r1)))
    (h8_13_B : is_s1 = true →
      d3_u0 = 0 ∧
      d3v + r1 + 2 * ((if W0 == 1 then W1 else W1 - 1) - r0 - r1) ≤ sum_d3_P ∧
      sum_d3_P ≤ d3v + r1 + ((9 - ((if (W0 == 1 && ((is_s1 && d3v == 0) || (!is_s1 && u0c == 0))) then 1 else 0) +
        ((r0 + (if W0 == 0 && is_s1 && d3v == 0 then 1 else 0)) -
          (if (6 - 3 * W0 - W1) == 0 then 0 else if (6 - 3 * W0 - W1) ≤ 2 then 1 else 3)))) / 2) *
        ((if W0 == 1 then W1 else W1 - 1) - r0 - r1) ∧
      t0 + d3v ≤ n3 ∧
      t2 + 3 * t3 ≤ ch2 ((if 1 ≤ d3v then 1 else 0) + r1 + ((if W0 == 1 then W1 else W1 - 1) - r0 - r1)))
    (h8_13_C : W0 = 0 → is_s1 = false →
      d3_u0 = 0 ∧
      r1 + 2 * ((if W0 == 1 then W1 else W1 - 1) - r0 - r1) ≤ sum_d3_P ∧
      sum_d3_P ≤ (if 1 ≤ r0 then 0 else min d3v (if 1 ≤ r1 then 1 else 4)) + r1 +
        ((9 - ((if (W0 == 1 && ((is_s1 && d3v == 0) || (!is_s1 && u0c == 0))) then 1 else 0) +
        ((r0 + (if W0 == 0 && is_s1 && d3v == 0 then 1 else 0)) -
          (if (6 - 3 * W0 - W1) == 0 then 0 else if (6 - 3 * W0 - W1) ≤ 2 then 1 else 3)))) / 2) *
        ((if W0 == 1 then W1 else W1 - 1) - r0 - r1) ∧
      t2 + 3 * t3 ≤ ch2 ((if 1 ≤ (if 1 ≤ r0 then 0 else min d3v (if 1 ≤ r1 then 1 else 4)) then 1 else 0) +
        r1 + ((if W0 == 1 then W1 else W1 - 1) - r0 - r1)))
    (heb_lo : ch2 r0 + r0 * r1 ≤ ebad +
      (if (6 - 3 * W0 - W1) == 0 || (if W0 == 1 then W1 else W1 - 1) ≤ 1 then 0
       else if (if W0 == 1 then W1 else W1 - 1) ≤ 3 then 1 else 2))
    (hdeb_le_eb : debv ≤ ebad)
    (heb_hi : ebad ≤ ch2 r0 + r0 * r1)
    (hsdeb_lo : 2 * ch2 r0 + r0 * r1 ≤ sum_deb_r0 +
      2 * (if (6 - 3 * W0 - W1) == 0 || (if W0 == 1 then W1 else W1 - 1) ≤ 1 then 0
           else if (if W0 == 1 then W1 else W1 - 1) ≤ 3 then 1 else 2))
    (hsdeb_eb1 : 2 * ebad ≤ sum_deb_r0 + r0 * r1)
    (hsdeb_eb2 : ebad + ch2 r0 ≤ sum_deb_r0 +
      (if (6 - 3 * W0 - W1) == 0 || (if W0 == 1 then W1 else W1 - 1) ≤ 1 then 0
       else if (if W0 == 1 then W1 else W1 - 1) ≤ 3 then 1 else 2))
    (heb_le_sdeb : ebad ≤ sum_deb_r0)
    (hsdeb_le_2eb : sum_deb_r0 ≤ 2 * ebad)
    (hebd3_zero : (is_s1 || 1 ≤ d3v) = true → eb_d3_sum = 0)
    (hebd3_pos : (is_s1 || 1 ≤ d3v) = false → eb_d3_sum ≤ debv ∧ eb_d3_sum ≤ r1 ∧ debv + 1 ≤ eb_d3_sum + r0)
    (hrem_ge7 : 7 ≤ remv)
    (hrem_le : remv + ((7 - (if W0 == 1 && is_s1 then 0 else 1) - d3v - debv) - s) ≤
      ((if (if W0 == 1 && is_s1 then 0 else 1) == 0 then 12 else 9) - 2 * d3v) - debv)
    (hq6_eq : q6 = qcov6 + qoth6)
    (hqcov_le_q : qcov6 ≤ (7 - (if W0 == 1 && is_s1 then 0 else 1) - d3v - debv) - s)
    (hcase11 : W0 = 1 → is_s1 = true → q6 = 0 ∧ qr1c = 0 ∧ qr1o = 0 ∧ smc = 0 ∧ min_cov = 0 ∧ smo = 0)
    (hnot11 : ¬ (W0 = 1 ∧ is_s1 = true) →
      let d4v := if W0 == 1 && is_s1 then 0 else 1
      let d2v_rem := ((if d4v == 0 then 12 else 9) - 2 * d3v) - debv
      let r_len := if W0 == 1 then W1 else W1 - 1
      let r_unadj := if is_s1 then r_len else r_len - 1 - debv
      let r0_rem := r0 - (if !is_s1 && d3v == 0 then 1 else 0)
      let r1_rem := r1 - (if !is_s1 && d3v == 1 then 1 else 0)
      let q_r1_extra := if !is_s1 && d3v == 1 then 1 else 0
      let debv_in_r0 := if !is_s1 && d3v == 0 then debv else 0
      let ndv := d2v_rem - 6
      let has_lemB : Bool := W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1
      let u0_in_Q6_lb := if W0 == 1 && !is_s1 && u0c ≤ 1 then 1 else u0q
      let u0_in_Q6_ub := if W0 == 1 && !is_s1 && u0c ≤ 2 then 1 else 0
      let u0_nd_eff := if u0_in_Q6_ub == 1 then (6 - 2 * u0c) - (if has_lemB && modeB == 0 then 1 else 0) else 0
      let u0_deg_eff := if u0_in_Q6_ub == 1 then u0c - (if has_lemB && modeB == 1 then 1 else 0) else 0
      let u0_cc := if u0q == 1 then min s (u0_nd_eff - 1) else 0
      let u0_co := if u0_in_Q6_ub == 1 && u0q == 0 then min s u0_nd_eff else 0
      let u0_mc := if u0q == 1 then s - u0_deg_eff else 0
      let c_r0_cov := if is_s1 then 2 else min 2 (ndv - 1)
      let c_r0_oth := if is_s1 then 3 else min 3 ndv
      u0q ≤ qcov6 ∧
      qcov6 ≤ r_unadj + u0q ∧
      u0_in_Q6_lb - u0q ≤ qoth6 ∧
      qr1c + u0q ≤ qcov6 ∧
      qr1o + (u0_in_Q6_lb - u0q) ≤ qoth6 ∧
      qr1c + qr1o ≤ r1_rem ∧
      q6 ≤ u0_in_Q6_ub + r0_rem + qr1c + qr1o ∧
      ebad + r0 * (qr1c + qr1o) ≤ ch2 r0 + r0 * (r1 - q_r1_extra) ∧
      smc + qr1c * c_r0_cov + u0q * c_r0_cov ≤ qcov6 * c_r0_cov + u0_cc ∧
      (if is_s1 then smo + qr1o * 2 ≤ qoth6 * 3
       else if W0 == 1 && u0c ≤ 1 then
         smo + qr1o * (c_r0_oth - 1) + (1 - u0q) * c_r0_oth ≤ qoth6 * c_r0_oth + u0_co
       else
         smo + qr1o * (c_r0_oth - 1) ≤ qoth6 * c_r0_oth + (u0_co - c_r0_oth)) ∧
      (r0 + r1 ≤ 4 → smc + smo + qcov6 + sum_deb_r0 ≤
        u0_cc + u0_co + u0q + 3 * r0_rem + debv_in_r0 + qr1c + qr1o) ∧
      (5 ≤ r0 + r1 → 1 ≤ r0 → q6 = 0) ∧
      min_cov = u0q * u0_mc + (qcov6 - qr1c - u0q) * (s - 1) + qr1c * (s - 2) ∧
      (2 < s → qr1c = 0) ∧
      (3 < s → qcov6 = u0q))
    (hs_gt2_all : 2 < s → qr1c = 0)
    (hmB4 : (W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1) = true → modeB = 4 →
      3 + debv ≤ q6 + ebad ∧ 3 ≤ q6 + ((if W0 == 1 then W1 else W1 - 1) - 1) / 2 ∧ 2 ≤ ebad)
    (hsc4_le : sc4 ≤ 6 - (if W0 == 1 && is_s1 then 0 else 1))
    (hsc3_le : sc3 + d3v ≤ n3)
    (hs_le_blk : s ≤ sc4 + sc3)
    (hrow50 : sc4 + sc3 + ((7 - (if W0 == 1 && is_s1 then 0 else 1) - d3v - debv) - s) +
      debv + (if W0 == 1 && is_s1 then 0 else 1) + d3v +
      (if (((if W0 == 1 && is_s1 then 0 else 1) == 0 && d3v == 1) && modeA == 0) ||
          ((W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1) && modeB == 3) then 1 else 0) ≤ 6 + n3)
    (hdpc_tot : sdpc_p + sdpc_b ≤ 6 - 3 * W0 - W1)
    (hsc4_sdpc : sc4 ≤ s + sdpc_p)
    (hmin_cov_le : min_cov ≤ smc + eb_qcov)
    (hebq_2seb : eb_qcov ≤ 2 * seb)
    (hebq_sdeb : eb_qcov + (if !is_s1 && d3v == 0 then debv else 0) ≤ sum_deb_r0)
    (hebq_sR0 : eb_qcov + s * (qr1c + u0q) ≤ s * qcov6)
    (hsmc_s : smc ≤ s * qcov6)
    (hsmo_s : smo ≤ s * qoth6)
    (hseb_eb : seb + debv ≤ ebad)
    (hseb_max : seb ≤ s * (if is_s1 then (if W0 == 1 then W1 else W1 - 1) / 2 else ((if W0 == 1 then W1 else W1 - 1) - 1) / 2))
    (hpack : 4 * sc4 + 3 * sc3 + 2 * seb + smc + smo ≤ 12 * s)
    (htwo_c4 : (W0 == 1 && (is_s1 || u0c == 0)) = true → 2 * sc4 + sc3 ≤ 4 * s)
    (hdrop_t : (W0 == 1 && !is_s1 && d3v == 0) = true →
      su0h ≤ s ∧
      su0h + (if (W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1) && modeB == 1 then 1 else 0) ≤ d3_u0 ∧
      su0h ≤ sc3 ∧
      sc3 + d3_u0 ≤ su0h + n3 ∧
      (((W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1) && u0q == 1) = true → s ≤ smc + su0h))
    (hdrop_f : (W0 == 1 && !is_s1 && d3v == 0) = false → su0h = 0)
    (hblk70 : s * remv ≤ sk4 + sk3 + su0h + smc + smo + 2 * seb)
    (hblk71 : s * remv + s * ((7 - (if W0 == 1 && is_s1 then 0 else 1) - d3v - debv) - s) ≤
      sk4 + sk3 + su0h + 2 * smc + smo + 2 * seb)
    (hblk72 : s * remv ≤ sk4 + sk3 + su0h + smc + smo +
      s * (if is_s1 then (if W0 == 1 then W1 else W1 - 1) else (if W0 == 1 then W1 else W1 - 1) - 1 - debv))
    (hblk73 : s * remv + s * ((7 - (if W0 == 1 && is_s1 then 0 else 1) - d3v - debv) - s) ≤
      sk4 + sk3 + su0h + 2 * smc + smo +
      s * (if is_s1 then (if W0 == 1 then W1 else W1 - 1) else (if W0 == 1 then W1 else W1 - 1) - 1 - debv))
    (hblkmB2 : (W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1) = true → modeB = 2 → u0q = 1 →
      s * remv + s ≤ sk4 + sk3 + smc + su0h + smo + 2 * seb)
    (h74 : sk4 ≤ 4 * sc4)
    (h75 : sk3 + su0h ≤ 3 * sc3)
    (h76 : sk4 + sk3 ≤ s * ((((if (if W0 == 1 && is_s1 then 0 else 1) == 0 then 12 else 9) - 2 * d3v) - debv) -
      (if (W0 == 1 && !is_s1 && d3v == 0) then 1 else 0)))
    (h77 : (4 - (if W0 == 1 && is_s1 then 0 else 1) - d3v) * sc4 ≤ sk4 + debv)
    (h78 : (3 - (if W0 == 1 && is_s1 then 0 else 1) - d3v) * sc3 ≤ sk3 + su0h + eb_d3_sum)
    (h79 : 4 * sc4 + 3 * sc3 ≤ sk4 + sk3 + su0h +
      s * (12 - (((if (if W0 == 1 && is_s1 then 0 else 1) == 0 then 12 else 9) - 2 * d3v) - debv)))
    (h80_83 : (if W0 == 1 && is_s1 then 0 else 1) = 1 →
      sk4 + sdpc_p ≤ 4 * sc4 ∧
      sk4 ≤ 3 * sc4 + sdpc_b ∧
      sk4 + sdpc_p + debv ≤ 15 + (6 - 3 * W0 - W1) ∧
      sk4 + (3 - d3v) * (5 - sc4) + sdpc_p ≤ 15 + (6 - 3 * W0 - W1))
    (h84_85 : ((if W0 == 1 && is_s1 then 0 else 1) == 0 && d3v == 1) = true → modeA = 1 →
      sk4 + sk3 ≤ 2 * sc4 + 2 * sc3 + 2 * s)
    (hconv : sk4 + sk3 ≤ spr + sc4 + sc3 ∧ 2 * sk4 + sk3 ≤ spr + 3 * sc4 + sc3 ∧
      2 * sk4 + 2 * sk3 ≤ spr + 3 * sc4 + 3 * sc3 ∧ 3 * sk4 + 2 * sk3 ≤ spr + 6 * sc4 + 3 * sc3 ∧
      sk4 ≤ spr + sc4 ∧ 2 * sk4 ≤ spr + 3 * sc4 ∧ 3 * sk4 ≤ spr + 6 * sc4 ∧
      sk3 ≤ spr + sc3 ∧ 2 * sk3 ≤ spr + 3 * sc3)
    (htight : (W0 == 1 && !is_s1 && d3v == 0 && debv == 0 && r0 == 1 && r1 == 0 && u0c == 0 && u0q == 1 && s == 4) = true →
      17 * s ≤ spr + 4 * sc4 + 4 * sc3)
    (h96_99 :
      let d4v := if W0 == 1 && is_s1 then 0 else 1
      let drop_u0 : Bool := W0 == 1 && !is_s1 && d3v == 0
      let d2v_eff := (((if d4v == 0 then 12 else 9) - 2 * d3v) - debv) - (if drop_u0 then 1 else 0)
      let mp := ch2 d2v_eff
      let r4p := ch2 (4 - d4v - d3v)
      let r3p := ch2 (3 - d4v - d3v)
      let l4 := 3 - d4v - d3v
      let l3 := 2 - d4v - d3v
      spr ≤ mp ∧
      spr + (6 - d4v - sc4) * r4p ≤ mp + l4 * debv ∧
      spr + (n3 - d3v - sc3) * r3p ≤ mp + l3 * (eb_d3_sum + if drop_u0 then d3_u0 - su0h else 0) ∧
      spr + (6 - d4v - sc4) * r4p + (n3 - d3v - sc3) * r3p ≤
        mp + l4 * debv + l3 * (eb_d3_sum + if drop_u0 then d3_u0 - su0h else 0)) :
    ∀ r ∈ rowsOf W0 is_s1 W1 d3v debv r0 r1 u0c u0q s modeA modeB,
      dotS r.1 (mkX n3 t0 t1 t2 t3 sum_d3_P d3_u0 ebad sum_deb_r0 eb_d3_sum
        remv q6 qcov6 qoth6 qr1c qr1o sc4 sc3 sk4 sk3 spr sdpc_p sdpc_b
        smc smo seb su0h min_cov eb_qcov) ≤ r.2 := by
  let x := mkX n3 t0 t1 t2 t3 sum_d3_P d3_u0 ebad sum_deb_r0 eb_d3_sum
    remv q6 qcov6 qoth6 qr1c qr1o sc4 sc3 sk4 sk3 spr sdpc_p sdpc_b smc smo seb su0h min_cov eb_qcov
  let p : ℕ := W0 + W1
  let r_len : ℕ := if W0 == 1 then W1 else W1 - 1
  let dp_budget : ℕ := 6 - 3 * W0 - W1
  let m_sh : ℕ := if dp_budget == 0 || r_len ≤ 1 then 0 else if r_len ≤ 3 then 1 else 2
  let d4v : ℕ := if W0 == 1 && is_s1 then 0 else 1
  let d2v : ℕ := (if d4v == 0 then 12 else 9) - 2 * d3v
  let d2v_rem : ℕ := d2v - debv
  let av : ℕ := 7 - d4v - d3v - debv
  let q : ℕ := av - s
  let r2 : ℕ := r_len - r0 - r1
  let sh_w1 : ℕ := if dp_budget == 0 then 0 else if dp_budget ≤ 2 then 1 else 3
  let d3_u0_is0 : Bool := W0 == 1 && ((is_s1 && d3v == 0) || (!is_s1 && u0c == 0))
  let w1_d3_0_lb : ℕ := r0 + (if W0 == 0 && is_s1 && d3v == 0 then 1 else 0)
  let cnt_out_r2 : ℕ := (if d3_u0_is0 then 1 else 0) + (w1_d3_0_lb - sh_w1)
  let max_d3_r2 : ℕ := (9 - cnt_out_r2) / 2
  let max_eb_per_col : ℕ := if is_s1 then r_len / 2 else (r_len - 1) / 2
  let r_unadj : ℕ := if is_s1 then r_len else r_len - 1 - debv
  let has_lemA : Bool := d4v == 0 && d3v == 1
  let has_lemB : Bool := W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1
  let extra_blk_c0 : ℕ := if (has_lemA && modeA == 0) || (has_lemB && modeB == 3) then 1 else 0
  let drop_u0 : Bool := W0 == 1 && !is_s1 && d3v == 0
  let d2v_eff : ℕ := d2v_rem - (if drop_u0 then 1 else 0)
  let max_eb : ℕ := ch2 r0 + r0 * r1
  let r0_rem : ℕ := r0 - (if !is_s1 && d3v == 0 then 1 else 0)
  let r1_rem : ℕ := r1 - (if !is_s1 && d3v == 1 then 1 else 0)
  let q_r1_extra : ℕ := if !is_s1 && d3v == 1 then 1 else 0
  let debv_in_r0 : ℕ := if !is_s1 && d3v == 0 then debv else 0
  let ndv : ℕ := d2v_rem - 6
  let u0q_eff : ℕ := if W0 == 1 && !is_s1 && u0c ≤ 2 then u0q else 0
  let r_8_13 : List (List (ℕ × ℤ) × ℤ) :=
    if W0 == 1 && !is_s1 then
      let p_pos := (if 1 ≤ u0c then 1 else 0) + r1 + r2
      [ ([(6, 1)], if u0c ≤ 2 then (u0c : ℤ) else 6),
        ([(6, -1)], -(if u0c ≤ 2 then (u0c : ℤ) else 3)),
        ([(5, -1), (6, 1)], -((r1 + 2 * r2 : ℕ) : ℤ)),
        ([(5, 1), (6, -1)], ((r1 + max_d3_r2 * r2 : ℕ) : ℤ)),
        ([(0, -1), (1, 1), (6, 1)], 0),
        ([(3, 1), (4, 3)], (ch2 p_pos : ℤ)) ]
    else if is_s1 then
      let p_pos := (if 1 ≤ d3v then 1 else 0) + r1 + r2
      [ ([(6, 1)], 0), ([(6, -1)], 0),
        ([(5, -1)], -((d3v + r1 + 2 * r2 : ℕ) : ℤ)),
        ([(5, 1)], ((d3v + r1 + max_d3_r2 * r2 : ℕ) : ℤ)),
        ([(0, -1), (1, 1)], -(d3v : ℤ)),
        ([(3, 1), (4, 3)], (ch2 p_pos : ℤ)) ]
    else
      let s1_d3_max := if 1 ≤ r0 then 0 else min d3v (if 1 ≤ r1 then 1 else 4)
      let p_pos := (if 1 ≤ s1_d3_max then 1 else 0) + r1 + r2
      [ ([(6, 1)], 0), ([(6, -1)], 0),
        ([(5, -1)], -((r1 + 2 * r2 : ℕ) : ℤ)),
        ([(5, 1)], ((s1_d3_max + r1 + max_d3_r2 * r2 : ℕ) : ℤ)),
        ([(0, -1), (1, 1)], 0),
        ([(3, 1), (4, 3)], (ch2 p_pos : ℤ)) ]
  let r_22_24 : List (List (ℕ × ℤ) × ℤ) :=
    if is_s1 || 1 ≤ d3v then [([(9, 1)], 0), ([(9, 1)], 0), ([(9, -1)], 0)]
    else [([(9, 1)], (debv : ℤ)), ([(9, 1)], (r1 : ℤ)), ([(9, -1)], -((debv : ℤ) - ((r0 : ℤ) - 1)))]
  let r_30_42 : List (List (ℕ × ℤ) × ℤ) :=
    if W0 == 1 && is_s1 then
      [([(11, 1)], 0), ([(14, 1)], 0), ([(15, 1)], 0), ([(27, 1)], 0), ([(28, 1)], 0), ([(29, 1)], 0),
       ([], 0), ([], 0), ([], 0), ([], 0), ([], 0), ([], 0), ([], 0)]
    else
      let u0_in_Q6_lb : ℕ := if W0 == 1 && !is_s1 && u0c ≤ 1 then 1 else u0q_eff
      let u0_in_Q6_ub : ℕ := if W0 == 1 && !is_s1 && u0c ≤ 2 then 1 else 0
      let base30_37 : List (List (ℕ × ℤ) × ℤ) :=
        [ ([(12, -1)], -(u0q_eff : ℤ)),
          ([(12, 1)], ((r_unadj + u0q_eff : ℕ) : ℤ)),
          ([(13, -1)], -((u0_in_Q6_lb - u0q_eff : ℕ) : ℤ)),
          ([(14, 1), (12, -1)], -(u0q_eff : ℤ)),
          ([(15, 1), (13, -1)], -((u0_in_Q6_lb - u0q_eff : ℕ) : ℤ)),
          ([(14, 1), (15, 1)], (r1_rem : ℤ)),
          ([(11, 1), (14, -1), (15, -1)], ((u0_in_Q6_ub + r0_rem : ℕ) : ℤ)),
          ([(7, 1), (14, (r0 : ℤ)), (15, (r0 : ℤ))], ((ch2 r0 + r0 * (r1 - q_r1_extra) : ℕ) : ℤ)) ]
      if is_s1 then
        base30_37 ++
        [ ([(27, 1), (12, -2), (14, 2)], 0),
          ([(29, 1), (13, -3), (15, 2)], 0),
          if r0 + r1 ≤ 4 then ([(27, 1), (29, 1), (12, 1), (8, 1), (14, -1), (15, -1)], ((3 * r0 : ℕ) : ℤ))
          else if 1 ≤ r0 then ([(11, 1)], 0) else ([], 0),
          ([(28, -1), (12, ((s - 1 : ℕ) : ℤ)), (14, -(((s - 1 : ℕ) : ℤ) - ((s - 2 : ℕ) : ℤ)))], 0),
          if 3 < s then ([(12, 1)], 0) else if 2 < s then ([(14, 1)], 0) else ([], 0) ]
      else
        let u0_nd_eff : ℕ := if u0_in_Q6_ub == 1 then (6 - 2 * u0c) - (if has_lemB && modeB == 0 then 1 else 0) else 0
        let u0_deg_eff : ℕ := if u0_in_Q6_ub == 1 then u0c - (if has_lemB && modeB == 1 then 1 else 0) else 0
        let u0_cc : ℕ := if u0q_eff == 1 then min s (u0_nd_eff - 1) else 0
        let u0_co : ℕ := if u0_in_Q6_ub == 1 && u0q_eff == 0 then min s u0_nd_eff else 0
        let u0_mc : ℕ := if u0q_eff == 1 then s - u0_deg_eff else 0
        let c_r0_cov : ℕ := min 2 (ndv - 1)
        let c_r0_oth : ℕ := min 3 ndv
        base30_37 ++
        [ ([(27, 1), (12, -(c_r0_cov : ℤ)), (14, (c_r0_cov : ℤ))], (u0_cc : ℤ) - (u0q_eff * c_r0_cov : ℤ)),
          if W0 == 1 && u0c ≤ 1 then
            ([(29, 1), (13, -(c_r0_oth : ℤ)), (15, ((c_r0_oth - 1 : ℕ) : ℤ))], (u0_co : ℤ) - (((1 - u0q_eff) * c_r0_oth : ℕ) : ℤ))
          else
            ([(29, 1), (13, -(c_r0_oth : ℤ)), (15, ((c_r0_oth - 1 : ℕ) : ℤ))], ((u0_co - c_r0_oth : ℕ) : ℤ)),
          if r0 + r1 ≤ 4 then
            ([(27, 1), (29, 1), (12, 1), (8, 1), (14, -1), (15, -1)], ((u0_cc + u0_co + u0q_eff + 3 * r0_rem + debv_in_r0 : ℕ) : ℤ))
          else if 1 ≤ r0 then ([(11, 1)], 0) else ([], 0),
          ([(28, -1), (12, ((s - 1 : ℕ) : ℤ)), (14, -(((s - 1 : ℕ) : ℤ) - ((s - 2 : ℕ) : ℤ)))],
           -((u0_mc : ℤ) - ((u0q_eff * (s - 1) : ℕ) : ℤ))),
          if 3 < s then ([(12, 1)], (u0q_eff : ℤ)) else if 2 < s then ([(14, 1)], 0) else ([], 0) ]
  let r_44_46 : List (List (ℕ × ℤ) × ℤ) :=
    if has_lemB && modeB == 4 then
      [([(11, -1), (7, -1)], -((3 + debv : ℕ) : ℤ)),
       ([(11, -1)], -((3 : ℤ) - (max_eb_per_col : ℤ))), ([(7, -1)], -2)]
    else [([], 0), ([], 0), ([], 0)]
  let r_65_69 : List (List (ℕ × ℤ) × ℤ) :=
    if drop_u0 then
      [([(26, 1)], (s : ℤ)),
       ([(26, 1), (6, -1)], -(if has_lemB && modeB == 1 then 1 else 0)),
       ([(26, 1), (17, -1)], 0), ([(17, 1), (26, -1), (0, -1), (6, 1)], 0),
       if has_lemB && u0q == 1 then ([(23, -1), (26, -1)], -(s : ℤ)) else ([], 0)]
    else [([(26, 1)], 0), ([], 0), ([], 0), ([], 0), ([], 0)]
  let r_70_73 : List (List (ℕ × ℤ) × ℤ) :=
    (if has_lemB && modeB == 2 && u0q == 1 then
      [([(18, -1), (19, -1), (23, -1), (26, -1), (24, -1), (25, -2), (10, (s : ℤ))], -(s : ℤ)),
       if q == 1 then ([(18, -1), (19, -1), (26, -1), (23, -1), (24, -1), (25, -2), (10, (s : ℤ))], -(s : ℤ))
       else ([(18, -1), (19, -1), (26, -1), (23, -2), (24, -1), (25, -2), (10, (s : ℤ))], -((s * q : ℕ) : ℤ))]
    else
      [([(18, -1), (19, -1), (26, -1), (23, -1), (24, -1), (25, -2), (10, (s : ℤ))], 0),
       ([(18, -1), (19, -1), (26, -1), (23, -2), (24, -1), (25, -2), (10, (s : ℤ))], -((s * q : ℕ) : ℤ))]) ++
    [([(18, -1), (19, -1), (26, -1), (23, -1), (24, -1), (10, (s : ℤ))], ((s * r_unadj : ℕ) : ℤ)),
     ([(18, -1), (19, -1), (26, -1), (23, -2), (24, -1), (10, (s : ℤ))], (s : ℤ) * ((r_unadj : ℤ) - (q : ℤ)))]
  let r_80_83 : List (List (ℕ × ℤ) × ℤ) :=
    if d4v == 1 then
      [([(18, 1), (16, -4), (21, 1)], 0), ([(18, 1), (16, -3), (22, -1)], 0),
       ([(18, 1), (21, 1)], ((15 + dp_budget : ℕ) : ℤ) - (debv : ℤ)),
       ([(18, 1), (16, -((3 - d3v : ℕ) : ℤ)), (21, 1)], ((15 + dp_budget : ℕ) : ℤ) - (((3 - d3v) * 5 : ℕ) : ℤ))]
    else [([], 0), ([], 0), ([], 0), ([], 0)]
  let r_84_85 : List (List (ℕ × ℤ) × ℤ) :=
    if has_lemA && modeA == 1 then
      [([(18, 1), (19, 1), (16, -2), (17, -2)], ((3 * s : ℕ) : ℤ)),
       ([(18, 1), (19, 1), (16, -3), (17, -2)], ((2 * s : ℕ) : ℤ))]
    else [([], 0), ([], 0)]
  let r4p : ℕ := ch2 (4 - d4v - d3v)
  let r3p : ℕ := ch2 (3 - d4v - d3v)
  let l4 : ℕ := 3 - d4v - d3v
  let l3 : ℕ := 2 - d4v - d3v
  let mp : ℕ := ch2 d2v_eff
  let r_98_99 : List (List (ℕ × ℤ) × ℤ) :=
    if drop_u0 then
      [([(20, 1), (17, -(r3p : ℤ)), (0, (r3p : ℤ)), (9, -(l3 : ℤ)), (26, (l3 : ℤ)), (6, -(l3 : ℤ))], ((mp + d3v * r3p : ℕ) : ℤ)),
       ([(20, 1), (16, -(r4p : ℤ)), (17, -(r3p : ℤ)), (0, (r3p : ℤ)), (9, -(l3 : ℤ)), (26, (l3 : ℤ)), (6, -(l3 : ℤ))],
        (mp : ℤ) - (((6 - d4v) * r4p : ℕ) : ℤ) + ((d3v * r3p + l4 * debv : ℕ) : ℤ))]
    else
      [([(20, 1), (17, -(r3p : ℤ)), (0, (r3p : ℤ)), (9, -(l3 : ℤ))], ((mp + d3v * r3p : ℕ) : ℤ)),
       ([(20, 1), (16, -(r4p : ℤ)), (17, -(r3p : ℤ)), (0, (r3p : ℤ)), (9, -(l3 : ℤ))],
        (mp : ℤ) - (((6 - d4v) * r4p : ℕ) : ℤ) + ((d3v * r3p + l4 * debv : ℕ) : ℤ))]
  change ∀ r ∈ (
    [ ([(0, -1)], -2), ([(0, 1)], 7),
      ([(1, 1), (2, 1), (3, 1), (4, 1), (0, -1)], 0),
      ([(1, -1), (2, -1), (3, -1), (4, -1), (0, 1)], 0),
      ([(2, 1), (3, 2), (4, 3), (5, -1)], 0),
      ([(2, -1), (3, -2), (4, -3), (5, 1)], 0),
      ([(1, 3), (2, 1)], (ch2 (13 - p) : ℤ) - 36 + ((3 * W1 : ℕ) : ℤ)),
      ([(0, 6), (5, -2)], (12 * (13 - p) : ℤ) - (3 * (24 - W1) : ℤ) - (if d3_u0_is0 then (13 - p : ℤ) else 0)) ] ++
    r_8_13 ++
    [ ([(7, -1)], -((max_eb : ℤ) - (m_sh : ℤ))), ([(7, -1)], -(debv : ℤ)), ([(7, 1)], (max_eb : ℤ)),
      ([(8, -1)], -(((2 * ch2 r0 + r0 * r1 : ℕ) : ℤ) - ((2 * m_sh : ℕ) : ℤ))),
      ([(8, -1), (7, 2)], ((r0 * r1 : ℕ) : ℤ)), ([(8, -1), (7, 1)], -((ch2 r0 : ℤ) - (m_sh : ℤ))),
      ([(8, -1), (7, 1)], 0), ([(8, 1), (7, -2)], 0) ] ++
    r_22_24 ++
    [ ([(10, -1)], -7), ([(10, 1)], (d2v_rem : ℤ) - (q : ℤ)),
      ([(11, 1), (12, -1), (13, -1)], 0), ([(11, -1), (12, 1), (13, 1)], 0), ([(12, 1)], (q : ℤ)) ] ++
    r_30_42 ++
    [ if 2 < s then ([(14, 1)], 0) else ([], 0) ] ++
    r_44_46 ++
    [ ([(16, 1)], ((6 - d4v : ℕ) : ℤ)), ([(17, 1), (0, -1)], -(d3v : ℤ)), ([(16, -1), (17, -1)], -(s : ℤ)),
      ([(16, 1), (17, 1), (0, -1)], (6 : ℤ) - (d4v : ℤ) - (d3v : ℤ) - (q : ℤ) - (debv : ℤ) - (extra_blk_c0 : ℤ)),
      ([(21, 1), (22, 1)], (dp_budget : ℤ)), ([(16, 1), (21, -1)], (s : ℤ)),
      ([(23, -1), (30, -1), (28, 1)], 0), ([(30, 1), (25, -2)], 0),
      ([(30, 1), (8, -1)], -(debv_in_r0 : ℤ)),
      ([(30, 1), (12, -(s : ℤ)), (14, (s : ℤ))], -((s * u0q_eff : ℕ) : ℤ)),
      ([(23, 1), (27, -1)], 0), ([(23, 1), (12, -(s : ℤ))], 0),
      ([(24, 1), (29, -1)], 0), ([(24, 1), (13, -(s : ℤ))], 0),
      ([(25, 1), (7, -1)], -(debv : ℤ)), ([(25, 1)], ((s * max_eb_per_col : ℕ) : ℤ)),
      ([(16, 4), (17, 3), (25, 2), (23, 1), (24, 1)], ((12 * s : ℕ) : ℤ)),
      if W0 == 1 && (is_s1 || u0c == 0) then ([(16, 2), (17, 1)], ((4 * s : ℕ) : ℤ)) else ([], 0) ] ++
    r_65_69 ++ r_70_73 ++
    [ ([(18, 1), (16, -4)], 0), ([(19, 1), (17, -3), (26, 1)], 0),
      ([(18, 1), (19, 1)], ((s * d2v_eff : ℕ) : ℤ)),
      ([(18, -1), (16, ((4 - d4v - d3v : ℕ) : ℤ))], (debv : ℤ)),
      ([(19, -1), (26, -1), (17, ((3 - d4v - d3v : ℕ) : ℤ)), (9, -1)], 0),
      ([(18, -1), (19, -1), (26, -1), (16, 4), (17, 3)], ((s * (12 - d2v_rem) : ℕ) : ℤ)) ] ++
    r_80_83 ++ r_84_85 ++
    [ ([(20, -1), (18, 1), (16, -1), (19, 1), (17, -1)], 0),
      ([(20, -1), (18, 2), (16, -3), (19, 1), (17, -1)], 0),
      ([(20, -1), (18, 2), (16, -3), (19, 2), (17, -3)], 0),
      ([(20, -1), (18, 3), (16, -6), (19, 2), (17, -3)], 0),
      ([(20, -1), (18, 1), (16, -1)], 0), ([(20, -1), (18, 2), (16, -3)], 0),
      ([(20, -1), (18, 3), (16, -6)], 0), ([(20, -1), (19, 1), (17, -1)], 0),
      ([(20, -1), (19, 2), (17, -3)], 0),
      if W0 == 1 && !is_s1 && d3v == 0 && debv == 0 && r0 == 1 && r1 == 0 && u0c == 0 && u0q == 1 && s == 4
      then ([(20, -1), (16, -4), (17, -4)], -((17 * s : ℕ) : ℤ)) else ([], 0),
      ([(20, 1)], (mp : ℤ)),
      ([(20, 1), (16, -(r4p : ℤ))], (mp : ℤ) - (((6 - d4v) * r4p : ℕ) : ℤ) + ((l4 * debv : ℕ) : ℤ)) ] ++
    r_98_99), dotS r.1 x ≤ r.2
  have h13 : ∀ (l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 : List (List (ℕ × ℤ) × ℤ)),
      (∀ r ∈ l1, dotS r.1 x ≤ r.2) → (∀ r ∈ l2, dotS r.1 x ≤ r.2) → (∀ r ∈ l3, dotS r.1 x ≤ r.2) →
      (∀ r ∈ l4, dotS r.1 x ≤ r.2) → (∀ r ∈ l5, dotS r.1 x ≤ r.2) → (∀ r ∈ l6, dotS r.1 x ≤ r.2) →
      (∀ r ∈ l7, dotS r.1 x ≤ r.2) → (∀ r ∈ l8, dotS r.1 x ≤ r.2) → (∀ r ∈ l9, dotS r.1 x ≤ r.2) →
      (∀ r ∈ l10, dotS r.1 x ≤ r.2) → (∀ r ∈ l11 ++ l12, dotS r.1 x ≤ r.2) →
      (∀ r ∈ l13, dotS r.1 x ≤ r.2) → (∀ r ∈ l14, dotS r.1 x ≤ r.2) → (∀ r ∈ l15 ++ l16, dotS r.1 x ≤ r.2) →
      ∀ r ∈ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8 ++ l9 ++ l10 ++ l11 ++ l12 ++ l13 ++ l14 ++ l15 ++ l16,
        dotS r.1 x ≤ r.2 := by
    intro l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11_12 h13_ h14_ h15_16
    have ha : ∀ r ∈ (l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8 ++ l9 ++ l10) ++ (l11 ++ l12), dotS r.1 x ≤ r.2 :=
      forall_mem_append_iff (forall_mem_append_iff (forall_mem_append_iff (forall_mem_append_iff
        (forall_mem_append_iff (forall_mem_append_iff (forall_mem_append_iff (forall_mem_append_iff
          (forall_mem_append_iff (forall_mem_append_iff h1 h2) h3) h4) h5) h6) h7) h8) h9) h10) h11_12
    rw [← List.append_assoc] at ha
    have hb : ∀ r ∈ (l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8 ++ l9 ++ l10 ++ l11 ++ l12 ++ l13 ++ l14) ++ (l15 ++ l16),
        dotS r.1 x ≤ r.2 :=
      forall_mem_append_iff (forall_mem_append_iff (forall_mem_append_iff ha h13_) h14_) h15_16
    rwa [← List.append_assoc] at hb
  apply h13
  -- 1. rows 0..7
  · exact rows_b1 x W1 p d3_u0_is0 (by omega) (by omega) hn3_lo hn3_hi ht_sum hd3_sum ht01 hS_bound
  -- 2. r_8_13
  · dsimp only [r_8_13]
    by_cases h1 : (W0 == 1 && !is_s1) = true
    · rw [if_pos h1]
      have h1' := h1; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1'
      obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6⟩ := h8_13_A h1'.1 h1'.2
      exact rows_b2_A x u0c r1 r2 max_d3_r2 _ hA1 hA2 hA3 hA4 hA5 hA6
    · rw [if_neg h1]
      by_cases h2 : is_s1 = true
      · rw [if_pos h2]
        obtain ⟨hB1, hB2, hB3, hB4, hB5⟩ := h8_13_B h2
        exact rows_b2_BC x d3v d3v d3v r1 r2 max_d3_r2 _ hB1 hB2 hB3 hB4 hB5
      · rw [if_neg h2]
        have hisf : is_s1 = false := Bool.eq_false_iff.mpr h2
        have hW00 : W0 = 0 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hW0_le1 with h | h; exact h
          simp [h, hisf] at h1
        obtain ⟨hC1, hC2, hC3, hC4⟩ := h8_13_C hW00 hisf
        simpa only [zero_add, Nat.cast_zero, neg_zero] using
          rows_b2_BC x 0 _ 0 r1 r2 max_d3_r2 _ hC1
            (by dsimp only [r2, r_len]; simp only [hW00, zero_add] at hC2 ⊢; exact hC2) hC3
            (by change t0 + 0 ≤ n3; omega) hC4
  -- 3. rows 14..21
  · exact rows_b3 x debv r0 r1 max_eb m_sh heb_lo hdeb_le_eb heb_hi hsdeb_lo hsdeb_eb1 hsdeb_eb2 heb_le_sdeb hsdeb_le_2eb
  -- 4. r_22_24
  · dsimp only [r_22_24]
    by_cases h : (is_s1 || 1 ≤ d3v) = true
    · rw [if_pos h]; have hz := hebd3_zero h
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      all_goals (simp only [dotS, List.foldl_cons, List.foldl_nil, x, mkX]; omega)
    · rw [if_neg h]; obtain ⟨h1, h2, h3⟩ := hebd3_pos (Bool.eq_false_iff.mpr h)
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      all_goals (simp only [dotS, List.foldl_cons, List.foldl_nil, x, mkX]; omega)
  -- 5. rows 25..29
  · exact rows_b5 x d2v_rem q hrem_ge7 hrem_le hq6_eq hqcov_le_q
  -- 6. r_30_42
  · dsimp only [r_30_42]
    by_cases h11 : (W0 == 1 && is_s1) = true
    · rw [if_pos h11]
      have h11' := h11; simp only [Bool.and_eq_true, beq_iff_eq] at h11'
      obtain ⟨hq60, hqr1c0, hqr1o0, hsmc0, hmc0, hsmo0⟩ := hcase11 h11'.1 h11'.2
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals (simp only [dotS, List.foldl_cons, List.foldl_nil, x, mkX]; omega)
    · rw [if_neg h11]
      have hnot : ¬ (W0 = 1 ∧ is_s1 = true) := fun ⟨hW, hs⟩ => by simp [hW, hs] at h11
      obtain ⟨h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40a, h40b, h41, h42a, h42b⟩ := hnot11 hnot
      have hu0q_e : u0q_eff = u0q := hu0q_eq
      let u0_in_Q6_lb : ℕ := if W0 == 1 && !is_s1 && u0c ≤ 1 then 1 else u0q_eff
      let u0_in_Q6_ub : ℕ := if W0 == 1 && !is_s1 && u0c ≤ 2 then 1 else 0
      have hbase := rows_base30_37 x r0 r1 r_unadj u0q_eff u0_in_Q6_lb u0_in_Q6_ub r0_rem r1_rem q_r1_extra
        (hu0q_e.symm ▸ h30) (hu0q_e.symm ▸ h31) (by dsimp only [u0_in_Q6_lb]; rw [hu0q_e]; exact h32)
        (hu0q_e.symm ▸ h33) (by dsimp only [u0_in_Q6_lb]; rw [hu0q_e]; exact h34) h35 h36 h37
      by_cases his : is_s1 = true
      · rw [if_pos his]
        have hu0q0 : u0q = 0 := by rw [← hu0q_e]; dsimp only [u0q_eff]; simp [his]
        apply forall_mem_append_iff hbase
        intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · simp [his, hu0q0] at h38
          simp only [dotS, List.foldl_cons, List.foldl_nil, x, mkX]; omega
        · simp [his] at h39
          simp only [dotS, List.foldl_cons, List.foldl_nil, x, mkX]; omega
        · by_cases hle4 : r0 + r1 ≤ 4
          · rw [if_pos hle4]; have h40 := h40a hle4
            simp [his, hu0q0] at h40
            simp only [dotS, List.foldl_cons, List.foldl_nil, x, mkX]; omega
          · rw [if_neg hle4]; by_cases hr0p : 1 ≤ r0
            · rw [if_pos hr0p]; have h0 := h40b (by omega) hr0p
              simp only [dotS, List.foldl_cons, List.foldl_nil, x, mkX]; omega
            · rw [if_neg hr0p]; rfl
        · simp only [hu0q0, zero_mul, zero_add, Nat.sub_zero] at h41 h33
          simp only [dotS, List.foldl_cons, List.foldl_nil, x, mkX]
          exact min_cov_row_zero s qcov6 qr1c min_cov hs_pos h33 h41
        · by_cases hs3 : 3 < s
          · rw [if_pos hs3]; have h0 := h42b hs3; simp only [dotS, List.foldl_cons, List.foldl_nil, x, mkX]; omega
          · rw [if_neg hs3]; by_cases hs2 : 2 < s
            · rw [if_pos hs2]; have h0 := h42a hs2; simp only [dotS, List.foldl_cons, List.foldl_nil, x, mkX]; omega
            · rw [if_neg hs2]; rfl
      · rw [if_neg his]
        have hisf : is_s1 = false := Bool.eq_false_iff.mpr his
        apply forall_mem_append_iff hbase
        refine rows_b6_false x W0 r0 r1 u0c s u0q_eff _ _ _ _ _ r0_rem debv_in_r0
          hs_pos (hu0q_e.symm ▸ hu0q_le1) (fun h => by simp [h]) (hu0q_e.symm ▸ h33) ?_ ?_ ?_ h40b ?_ h42a (hu0q_e.symm ▸ h42b)
        · rw [hu0q_e]; dsimp only [ndv, d2v_rem, d2v, d4v, has_lemB]; simp only [hisf, Bool.false_eq_true, ↓reduceIte] at h38 ⊢; exact h38
        · rw [hu0q_e]; dsimp only [ndv, d2v_rem, d2v, d4v, has_lemB]; simp only [hisf, Bool.false_eq_true, ↓reduceIte] at h39 ⊢; exact h39
        · intro hle4; rw [hu0q_e]; exact h40a hle4
        · rw [hu0q_e]; exact h41
  -- 7. row 43
  · refine forall_mem_cons_iff ?_ (fun _ h => absurd h (List.not_mem_nil))
    by_cases hs2 : 2 < s
    · rw [if_pos hs2]; have h0 := hs_gt2_all hs2; simp only [dotS, List.foldl_cons, List.foldl_nil, x, mkX]; omega
    · rw [if_neg hs2]; rfl
  -- 8. r_44_46
  · dsimp only [r_44_46]
    by_cases h : (has_lemB && modeB == 4) = true
    · rw [if_pos h]
      have h' := h; simp only [Bool.and_eq_true, beq_iff_eq] at h'
      obtain ⟨hb1, hb2, hb3⟩ := hmB4 h'.1 h'.2
      have hisf : is_s1 = false := by
        have hB := h'.1; simp only [has_lemB, Bool.and_eq_true, Bool.not_eq_true'] at hB; exact hB.1.1.2
      have hmax_eq : max_eb_per_col = (r_len - 1) / 2 := by dsimp only [max_eb_per_col]; simp [hisf]
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · simp only [dotS, List.foldl_cons, List.foldl_nil, x, mkX]; omega
      · simp only [dotS, List.foldl_cons, List.foldl_nil, x, mkX]; rw [hmax_eq]; exact by change 3 ≤ q6 + (r_len - 1) / 2 at hb2; omega
      · simp only [dotS, List.foldl_cons, List.foldl_nil, x, mkX]; omega
    · rw [if_neg h]
      exact forall_mem_cons_iff (by rfl) (forall_mem_cons_iff (by rfl) (forall_mem_cons_iff (by rfl) (fun _ h => absurd h (List.not_mem_nil))))
  -- 9. rows 47..64
  · exact rows_b9 x W0 is_s1 d4v d3v debv u0c s q extra_blk_c0 dp_budget debv_in_r0 u0q_eff max_eb_per_col
      rfl rfl hsc4_le hsc3_le hs_le_blk hrow50 hdpc_tot hsc4_sdpc hmin_cov_le hebq_2seb hebq_sdeb
      (by change eb_qcov + s * (qr1c + u0q_eff) ≤ s * qcov6; dsimp only [u0q_eff]; rw [hu0q_eq]; exact hebq_sR0)
      hsmc_s hsmo_s hseb_eb hseb_max hpack htwo_c4
  -- 10. r_65_69
  · dsimp only [r_65_69]
    by_cases hd : drop_u0 = true
    · rw [if_pos hd]; obtain ⟨hd1, hd2, hd3, hd4, hd5⟩ := hdrop_t hd
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · simp only [dotS, List.foldl_cons, List.foldl_nil, x, mkX]; omega
      · simp only [dotS, List.foldl_cons, List.foldl_nil, x, mkX]; change su0h + (if has_lemB && modeB == 1 then 1 else 0) ≤ d3_u0 at hd2; split_ifs at hd2 ⊢ <;> omega
      · simp only [dotS, List.foldl_cons, List.foldl_nil, x, mkX]; omega
      · simp only [dotS, List.foldl_cons, List.foldl_nil, x, mkX]; omega
      · by_cases hB : (has_lemB && u0q == 1) = true
        · rw [if_pos hB]; have h' := hd5 hB; simp only [dotS, List.foldl_cons, List.foldl_nil, x, mkX]; omega
        · rw [if_neg hB]; rfl
    · rw [if_neg hd]; have hz := hdrop_f (Bool.eq_false_iff.mpr hd)
      refine forall_mem_cons_iff ?_ (forall_mem_cons_iff (by rfl) (forall_mem_cons_iff (by rfl)
        (forall_mem_cons_iff (by rfl) (forall_mem_cons_iff (by rfl) (fun _ h => absurd h (List.not_mem_nil))))))
      simp only [dotS, List.foldl_cons, List.foldl_nil, x, mkX]; omega
  -- 11. r_70_79
  · exact rows_b11_12 x d4v d3v debv s q r_unadj d2v_eff d2v_rem has_lemB modeB u0q
      hblk70 hblk71 hblk72 hblk73 hblkmB2 h74 h75 h76 h77 h78 h79
  -- 12. r_80_83
  · dsimp only [r_80_83]
    by_cases hd4 : (d4v == 1) = true
    · rw [if_pos hd4]; have hd4' : d4v = 1 := beq_iff_eq.mp hd4
      obtain ⟨ha, hb, hc, hd⟩ := h80_83 hd4'
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · simp only [dotS, List.foldl_cons, List.foldl_nil, x, mkX]; omega
      · simp only [dotS, List.foldl_cons, List.foldl_nil, x, mkX]; omega
      · simp only [dotS, List.foldl_cons, List.foldl_nil, x, mkX]; omega
      · simp only [dotS, List.foldl_cons, List.foldl_nil, x, mkX, Int.neg_mul]
        have hsc5 : sc4 ≤ 5 := by change sc4 ≤ 6 - d4v at hsc4_le; omega
        have hm : (((3 - d3v) * (5 - sc4) : ℕ) : ℤ) + ((3 - d3v : ℕ) : ℤ) * (sc4 : ℤ) = (((3 - d3v) * 5 : ℕ) : ℤ) := by
          have : (3 - d3v) * (5 - sc4) + (3 - d3v) * sc4 = (3 - d3v) * 5 := by rw [← Nat.mul_add, Nat.sub_add_cancel hsc5]
          have hcast := congrArg (Nat.cast (R := ℤ)) this; push_cast at hcast; exact hcast
        omega
    · rw [if_neg hd4]
      exact forall_mem_cons_iff (by rfl) (forall_mem_cons_iff (by rfl) (forall_mem_cons_iff (by rfl) (forall_mem_cons_iff (by rfl) (fun _ h => absurd h (List.not_mem_nil)))))
  -- 13. r_84_85
  · dsimp only [r_84_85]
    by_cases hA : (has_lemA && modeA == 1) = true
    · rw [if_pos hA]; have hA' := hA; simp only [Bool.and_eq_true, beq_iff_eq] at hA'
      have hb := h84_85 hA'.1 hA'.2
      refine forall_mem_cons_iff ?_ (forall_mem_cons_iff ?_ (fun _ h => absurd h (List.not_mem_nil)))
      · simp only [dotS, List.foldl_cons, List.foldl_nil, x, mkX]; omega
      · simp only [dotS, List.foldl_cons, List.foldl_nil, x, mkX]; omega
    · rw [if_neg hA]
      exact forall_mem_cons_iff (by rfl) (forall_mem_cons_iff (by rfl) (fun _ h => absurd h (List.not_mem_nil)))
  -- 14. r_86_99
  · exact rows_b15_16 x W0 is_s1 drop_u0 d4v d3v debv r0 r1 u0c u0q s mp r4p r3p l4 l3
      hsc4_le hsc3_le (fun hd => by change su0h ≤ d3_u0; have := (hdrop_t hd).2.1; omega) hconv htight
      h96_99.1 h96_99.2.1 h96_99.2.2.1 h96_99.2.2.2
end

section
open Finset E19H43Core
open scoped Classical

private lemma ba {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by simp [ha, hb]
private lemma bd {p : Prop} [Decidable p] (h : p) : decide p = true := decide_eq_true h

/-
## Main step refutation `refute_at_vi` and top-level `close_n4_6_W0_le1_k7`
-/

set_option maxHeartbeats 1600000 in
/-- At any vertex `v_i ∈ insert s1 R`, if a score-minimizing valid matching `N` on `Q`
still has `7 ≤ remN L N v_i`, then the sparse Farkas certificates refute `(W0, is_s1, ...)`. -/
lemma refute_at_vi (L : Finset Block13)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (s1 : Fin 13) (R : Finset (Fin 13))
    (N_base : Fin 7 → Finset Block13)
    (Q : Finset (Fin 13)) (v_i : Fin 13)
    (N : Fin 7 → Finset Block13) :
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 4) →
    ((L.filter fun b => b.card = 4).card = 6) →
    (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
    (8 ≤ (L.filter fun b => 3 ≤ b.card).card) →
    ((L.filter fun b => 3 ≤ b.card).card ≤ 13) →
    ((Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card ≤ 1) →
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∀ c3' : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 7, (colorU c3 c).card ^ 2 ≤ ∑ c : Fin 7, (colorU c3' c).card ^ 2) →
    (s1 ∉ R) →
    (insert s1 R =
      (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0) ∪
      (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1)) →
    ((Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 1 →
      (L.filter fun b => b.card = 4 ∧ s1 ∈ b).card = 0 ∧
      R = Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1) →
    ((Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 0 →
      (L.filter fun b => b.card = 4 ∧ s1 ∈ b).card = 1 ∧
      ∀ v ∈ R, (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card ≤ (L.filter fun b => b.card = 3 ∧ v ∈ b).card) →
    (∀ c, N_base c ⊆ L.filter fun e => e.card = 2) →
    (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ → Disjoint e₁ e₂) →
    (∀ A, ∀ e ∈ N_base (c3 A), Disjoint A.1 e) →
    (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N_base c₁) (N_base c₂)) →
    (Finset.univ.biUnion N_base =
      (L.filter fun e => e.card = 2).filter fun e =>
        e ⊆ R ∧ (∀ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card ≤ 1) ∧
          (∃ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 0)) →
    (v_i ∈ insert s1 R) →
    (v_i ∉ Q) →
    (∀ x ∈ Q, 7 ≤ remN L N_base x) →
    (∀ x ∈ Q, ((Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 1 ∧ v_i ≠ s1 ∧ x = s1) ∨ x ∈ R) →
    ((Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 1 → v_i = s1 → Q = ∅) →
    ((Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 1 → v_i ≠ s1 → 7 ≤ remN L N_base s1 → s1 ∈ Q) →
    (v_i ≠ s1 → ∀ x ∈ Q ∩ R, remN L N_base x ≤ remN L N_base v_i) →
    (ValidOn L c3 N_base Q N) →
    (∀ N', ValidOn L c3 N_base Q N' → scoreN L v_i N ≤ scoreN L v_i N') →
    (7 ≤ remN L N v_i) → False := by
  intro hsize hlin hcov hb4 hn4 hno3 hL3_lo hL3_hi hW0_le1 hc3 hc3_min
    hs1_notR hP_eq hW0_1_spec hW0_0_spec hNb_sub hNb_match hNb_disjB hNb_pdisj hNb_eq
    hvi_mem hvi_notQ hQ_sub_Pact hQ_mem hQ_W1_is_s1 hQ_u0_in hQ_R_ord hV hmin hrem_ge7
  let W0_set := Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0
  let W1_set := Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1
  let W0 := W0_set.card
  let W1 := W1_set.card
  have hW0_le1' : W0 ≤ 1 := hW0_le1
  let is_s1 : Bool := decide (v_i = s1)
  let d4v := (L.filter fun b => b.card = 4 ∧ v_i ∈ b).card
  let d3v := (L.filter fun b => b.card = 3 ∧ v_i ∈ b).card
  let E_bad := Finset.univ.biUnion N_base
  let debv := (E_bad.filter fun e => v_i ∈ e).card
  let R0 := R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0
  let R1 := R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 1
  let r0 := R0.card
  let r1 := R1.card
  let u0c := if W0 = 1 ∧ !is_s1 then min 3 (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card else 0
  -- Basic W0, W1, R, d4v identities!
  have hdisj_W : Disjoint W0_set W1_set := Finset.disjoint_left.mpr fun v h0 h1 => by
    have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  have hP_card : 1 + R.card = W0 + W1 := by
    have h1 := congrArg Finset.card hP_eq
    rw [card_insert_of_notMem hs1_notR, card_union_of_disjoint hdisj_W] at h1; omega
  have hR_W1 : ∀ v ∈ R, (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1 := fun v hv => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hW0_le1' with hW0 | hW0
    · have hvP : v ∈ W0_set ∪ W1_set := hP_eq ▸ mem_insert_of_mem hv
      rcases mem_union.mp hvP with h0 | h1
      · exfalso; have : 0 < W0 := card_pos.mpr ⟨v, h0⟩; omega
      · exact (mem_filter.mp h1).2
    · have hR_eq := (hW0_1_spec hW0).2
      have hv1 : v ∈ W1_set := by dsimp only [W1_set]; rw [← hR_eq]; exact hv
      exact (mem_filter.mp hv1).2
  have hW1_pos_0 : W0 = 0 → 1 ≤ W1 := fun hW0 => by omega
  have hR_card_eq : R.card = if W0 == 1 then W1 else W1 - 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hW0_le1' with hW0 | hW0 <;> simp [hW0] <;> omega
  have hd4v_eq : d4v = if W0 == 1 && is_s1 then 0 else 1 := by
    rcases mem_insert.mp hvi_mem with rfl | hvR
    · have his : is_s1 = true := decide_eq_true rfl
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hW0_le1' with hW0 | hW0
      · simp [d4v, his, hW0, (hW0_0_spec hW0).1]
      · simp [d4v, his, hW0, (hW0_1_spec hW0).1]
    · have hne : v_i ≠ s1 := fun h => hs1_notR (h ▸ hvR)
      have his : is_s1 = false := decide_eq_false hne
      simp [d4v, his, hR_W1 v_i hvR]
  have hNb_subR : ∀ c, ∀ e ∈ N_base c, e ⊆ R := fun c e he =>
    (mem_filter.mp (hNb_eq ▸ mem_biUnion.mpr ⟨c, mem_univ c, he⟩)).2.1
  -- 1. Global bounds!
  obtain ⟨h3W0_W1_raw, hn3_lo, hn3_hi, ht_sum, hd3_sum, ht01, hS_glob, hr2_or, h0s1d1_r0, hp_pos_glob,
    hA_glob, hB_glob, hC_glob⟩ :=
    global_t0_and_d3_bounds L hsize hlin hcov hb4 hn4 hL3_lo hL3_hi hW0_le1 s1 R hs1_notR
      hP_eq hW0_1_spec hW0_0_spec v_i hvi_mem
  have h3W0_W1 : 3 * W0 + W1 ≤ 6 := h3W0_W1_raw
  have hR_le5 : R.card ≤ 5 := by omega
  have hR5_W0 : R.card = 5 → W0 = 0 := fun h5 => by omega
  have hR5_dp0 : R.card = 5 → 3 * W0 + W1 = 6 := fun h5 => by omega
  have hR_dp : 3 ≤ R.card → 4 ≤ 3 * W0 + W1 := fun h3 => by omega
  -- 2. Degree-12 and remN L N_base v_i = d2v - debv!
  have h12_vi : (L.filter fun e => e.card = 2 ∧ v_i ∈ e).card + 3 * d4v + 2 * d3v = 12 := by
    convert deg_eq_12_std L hsize hlin hcov hb4 v_i
  have hrem_base_vi : remN L N_base v_i + debv = (L.filter fun e => e.card = 2 ∧ v_i ∈ e).card := by
    have hcs := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v_i ∈ e) E_bad
    have hinter : (L.filter fun e => e.card = 2 ∧ v_i ∈ e) ∩ E_bad = E_bad.filter fun e => v_i ∈ e := by
      ext e; simp only [E_bad, mem_inter, mem_filter]
      exact ⟨fun ⟨⟨_, _, h⟩, hU⟩ => ⟨hU, h⟩, fun ⟨hU, h⟩ => by
        obtain ⟨c, _, hec⟩ := mem_biUnion.mp hU; have hL2 := hNb_sub c hec
        exact ⟨⟨(mem_filter.mp hL2).1, (mem_filter.mp hL2).2, h⟩, hU⟩⟩
    rw [hinter] at hcs; exact hcs
  have hremN_le_base : remN L N v_i ≤ remN L N_base v_i := by
    refine card_le_card (sdiff_subset_sdiff Subset.rfl ?_)
    exact biUnion_subset.mpr fun c _ e he => mem_biUnion.mpr ⟨c, mem_univ c, hV.2.2.2.2.1 c he⟩
  have hvi_Pact : 7 ≤ remN L N_base v_i := by omega
  have hd3v_hi : d3v ≤ if d4v = 0 then 2 else 1 := by
    have : d4v = 0 ∨ d4v = 1 := by rw [hd4v_eq]; split_ifs <;> omega
    rcases this with h0 | h1
    · simp [h0] at h12_vi ⊢; omega
    · simp [h1] at h12_vi ⊢; omega
  have hdebv_zero_if' : (is_s1 || 1 ≤ d3v) = true → debv = 0 := by
    intro h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with his | hd3p
    · have hveq : v_i = s1 := of_decide_eq_true his
      rw [card_eq_zero]; ext e; simp only [mem_filter, notMem_empty, iff_false]; rintro ⟨hE, hve⟩
      obtain ⟨c, _, hec⟩ := mem_biUnion.mp hE
      exact hs1_notR (hNb_subR c e hec (hveq ▸ hve))
    · by_cases his : is_s1 = true
      · have hveq : v_i = s1 := of_decide_eq_true his
        rw [card_eq_zero]; ext e; simp only [mem_filter, notMem_empty, iff_false]; rintro ⟨hE, hve⟩
        obtain ⟨c, _, hec⟩ := mem_biUnion.mp hE
        exact hs1_notR (hNb_subR c e hec (hveq ▸ hve))
      · have hd4_1 : d4v = 1 := by simp [hd4v_eq, his]
        omega
  -- 3. Reachability closure!
  have hreach := reach_closure_props L hsize hlin hcov hb4 c3 hc3 N_base hNb_sub hNb_match hNb_disjB hNb_pdisj
    Q v_i N hV hmin hrem_ge7
  let av := Finset.univ.filter fun c : Fin 7 => v_i ∉ colorU c3 c ∧ ∀ e ∈ N_base c, v_i ∉ e
  let C0 := av.filter fun c => ∀ e ∈ N c, v_i ∉ e
  let step : Finset (Fin 7) → Finset (Fin 7) := fun S =>
    S ∪ av.filter fun c' => ∃ z : Fin 13, ({v_i, z} : Block13) ∈ N c' ∧
      ∃ c ∈ S, z ∉ colorU c3 c ∧ ∀ f ∈ N c, z ∉ f
  let C_reach := (step^[7]) C0
  let A_uncov := Finset.univ.filter fun w : Fin 13 =>
    ({v_i, w} : Block13) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N
  let A_cov := Finset.univ.filter fun w : Fin 13 =>
    ∃ c' ∈ av \ C_reach, ({v_i, w} : Block13) ∈ N c'
  let Q_6 := Q.filter fun x => remN L N x = 6
  let Q_cov6 := Q_6 ∩ A_cov
  let Q_oth6 := Q_6 \ A_cov
  let s := C_reach.card
  let q := (av \ C_reach).card
  let u0q := if W0 = 1 ∧ !is_s1 ∧ u0c ≤ 2 ∧ s1 ∈ Q_cov6 then 1 else 0
  have hav_card : av.card + d4v + d3v + debv = 7 := hreach.1
  have hCr_sub : C_reach ⊆ av := hreach.2.2.1
  have hCr_pos : 1 ≤ s := hreach.2.2.2.1
  have hAu_card : A_uncov.card = remN L N v_i := hreach.2.2.2.2.1
  have hAc_card : A_cov.card = q := hreach.2.2.2.2.2.1
  have hdisj_AC : Disjoint A_uncov A_cov := hreach.2.2.2.2.2.2.1
  have hAC_sub_L2 := hreach.2.2.2.2.2.2.2.1
  have hreach_N := hreach.2.2.2.2.2.2.2.2.1
  have hblock_u := hreach.2.2.2.2.2.2.2.2.2.1
  have hblock_c := hreach.2.2.2.2.2.2.2.2.2.2.1
  have hswap := hreach.2.2.2.2.2.2.2.2.2.2.2
  have hav_spec : ∀ c ∈ av, v_i ∉ colorU c3 c ∧ ∀ e ∈ N_base c, v_i ∉ e := fun c hc => (mem_filter.mp hc).2
  have hq_add_s : q + s = av.card := card_sdiff_add_card_eq_card hCr_sub
  -- 4. N2v, N_eb, N2p, N2pp cardinalities!
  let N2v := Finset.univ.filter fun u : Fin 13 => ({v_i, u} : Block13) ∈ L.filter fun e => e.card = 2
  let N_eb := Finset.univ.filter fun u : Fin 13 => ({v_i, u} : Block13) ∈ E_bad
  let N2p := N2v \ N_eb
  let drop_u0 : Bool := W0 == 1 && !is_s1 && d3v == 0
  let N2pp := if drop_u0 then N2p.erase s1 else N2p
  have hN2v_card : N2v.card = (L.filter fun e => e.card = 2 ∧ v_i ∈ e).card := by
    refine Finset.card_bij (fun u _ => ({v_i, u} : Block13)) ?_ ?_ ?_
    · intro u hu; have hL2 := (mem_filter.mp hu).2
      exact mem_filter.mpr ⟨(mem_filter.mp hL2).1, (mem_filter.mp hL2).2, mem_insert_self _ _⟩
    · intro u1 hu1 u2 hu2 heq
      have h2 := (mem_filter.mp (mem_filter.mp hu1).2).2
      have hne1 : v_i ≠ u1 := fun h => by rw [h, pair_eq_singleton, card_singleton] at h2; omega
      have hm : u1 ∈ ({v_i, u2} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exact absurd h.symm hne1; exact h
    · intro e he; obtain ⟨heL, he2, hve⟩ := mem_filter.mp he
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he2
      simp only [mem_insert, mem_singleton] at hve
      rcases hve with rfl | rfl
      · exact ⟨b, mem_filter.mpr ⟨mem_univ b, mem_filter.mpr ⟨heL, card_pair hab⟩⟩, rfl⟩
      · exact ⟨a, mem_filter.mpr ⟨mem_univ a, mem_filter.mpr ⟨pair_comm v_i a ▸ heL, card_pair hab.symm⟩⟩, pair_comm _ _⟩
  have hNeb_sub_N2v : N_eb ⊆ N2v := fun u hu => by
    obtain ⟨c, _, hc⟩ := mem_biUnion.mp (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_univ u, hNb_sub c hc⟩
  have hNeb_card : N_eb.card = debv := by
    refine Finset.card_bij (fun u _ => ({v_i, u} : Block13)) ?_ ?_ ?_
    · intro u hu; exact mem_filter.mpr ⟨(mem_filter.mp hu).2, mem_insert_self _ _⟩
    · intro u1 hu1 u2 hu2 heq
      obtain ⟨c, _, hc⟩ := mem_biUnion.mp (mem_filter.mp hu1).2
      have h2 := (mem_filter.mp (hNb_sub c hc)).2
      have hne1 : v_i ≠ u1 := fun h => by rw [h, pair_eq_singleton, card_singleton] at h2; omega
      have hm : u1 ∈ ({v_i, u2} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exact absurd h.symm hne1; exact h
    · intro e he; obtain ⟨heE, hve⟩ := mem_filter.mp he
      obtain ⟨c, _, hc⟩ := mem_biUnion.mp heE
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp (hNb_sub c hc)).2
      simp only [mem_insert, mem_singleton] at hve
      rcases hve with rfl | rfl
      · exact ⟨b, mem_filter.mpr ⟨mem_univ b, heE⟩, rfl⟩
      · exact ⟨a, mem_filter.mpr ⟨mem_univ a, pair_comm v_i a ▸ heE⟩, pair_comm _ _⟩
  have hN2p_card : N2p.card = remN L N_base v_i := by
    rw [card_sdiff_of_subset hNeb_sub_N2v, hN2v_card, hNeb_card]; omega
  have hN2pp_card : N2pp.card = remN L N_base v_i - (if drop_u0 then 1 else 0) := by
    by_cases hd : drop_u0 = true
    · simp only [N2pp, hd, ↓reduceIte]
      simp only [drop_u0, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hd
      have hne : v_i ≠ s1 := fun h => by simp [is_s1, h] at hd
      have hd4s1 := (hW0_1_spec hd.1.1).1
      obtain ⟨b, hbL, hvib, hs1b⟩ := hcov v_i s1 hne
      have hb2 := hsize b hbL; have hb4' := hb4 b hbL
      have hne4 : b.card ≠ 4 := fun h4 => by
        have : 0 < (L.filter fun a => a.card = 4 ∧ s1 ∈ a).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, h4, hs1b⟩⟩; omega
      have hne3 : b.card ≠ 3 := fun h3 => by
        have : 0 < (L.filter fun a => a.card = 3 ∧ v_i ∈ a).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, h3, hvib⟩⟩; omega
      have hbeq : b = {v_i, s1} := by
        symm; refine eq_of_subset_of_card_le ?_ (by rw [card_pair hne]; omega)
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      have hs1_N2p : s1 ∈ N2p := mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_univ s1, mem_filter.mpr ⟨hbeq ▸ hbL, card_pair hne⟩⟩, fun hEb => by
          obtain ⟨c, _, hc⟩ := mem_biUnion.mp (mem_filter.mp hEb).2
          exact hs1_notR (hNb_subR c {v_i, s1} hc (by simp))⟩
      rw [card_erase_of_mem hs1_N2p, hN2p_card]
    · simp [N2pp, hd, hN2p_card]
  have hAC_sub_N2p : A_uncov ∪ A_cov ⊆ N2p := fun w hw => by
    obtain ⟨hL2, hnotEb⟩ := mem_sdiff.mp (hAC_sub_L2 w hw)
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ w, hL2⟩, fun h => hnotEb (mem_filter.mp h).2⟩
  have hrem_add_q : remN L N v_i + q ≤ remN L N_base v_i := by
    have hle := card_le_card hAC_sub_N2p
    rw [card_union_of_disjoint hdisj_AC, hAu_card, hAc_card, hN2p_card] at hle; exact hle
  -- 5. E_bad counting bounds!
  have heb_cnt := ebad_counting_bounds L hsize hlin hcov hb4 hn4 R hR_W1 hR_le5 hR5_dp0 hR_dp
  -- 6. Choose modeA ∈ {0, 1} and modeB ∈ {0, 1, 2, 3, 4}!
  have hu0_in_Q6_le1 : W0 = 1 → v_i ≠ s1 → u0c ≤ 1 → s1 ∈ Q ∧ remN L N s1 = 6 := by
    intro hW01 hne hu0c1
    have hd4s1 := (hW0_1_spec hW01).1
    have hd3s1 : (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card ≤ 1 := by
      have : u0c = min 3 (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card := if_pos ⟨hW01, by simp [is_s1, hne]⟩
      omega
    have h12s1 : (L.filter fun e => e.card = 2 ∧ s1 ∈ e).card +
        3 * (L.filter fun b => b.card = 4 ∧ s1 ∈ b).card +
        2 * (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card = 12 := by
      convert deg_eq_12_std L hsize hlin hcov hb4 s1
    have hdisj_s1 : Disjoint (L.filter fun e => e.card = 2 ∧ s1 ∈ e) E_bad :=
      Finset.disjoint_left.mpr fun e h1 h2 => by
        obtain ⟨c, _, hc⟩ := mem_biUnion.mp h2
        exact hs1_notR (hNb_subR c e hc (mem_filter.mp h1).2.2)
    have hrems1 : remN L N_base s1 ≥ 7 := by
      unfold remN; rw [sdiff_eq_left.mpr hdisj_s1]; omega
    have hs1Q : s1 ∈ Q := hQ_u0_in hW01 hne hrems1
    have hQ_le3 : Q.card ≤ 3 := by
      have hsub : Q ⊆ (insert s1 R).erase v_i := fun x hx =>
        mem_erase.mpr ⟨fun h => hvi_notQ (h ▸ hx),
          (hQ_mem x hx).elim (fun h => h.2.2 ▸ mem_insert_self s1 R) (fun h => mem_insert_of_mem h)⟩
      have hle := card_le_card hsub
      rw [card_erase_of_mem hvi_mem, card_insert_of_notMem hs1_notR] at hle; omega
    have hNbase_no_s1 : ∀ c, ∀ e ∈ N_base c, s1 ∉ e := fun c e he hs1e => hs1_notR (hNb_subR c e he hs1e)
    exact ⟨hs1Q, u0_in_Q6_of_d3_le1 L hsize hlin hcov hb4 c3 N_base Q v_i s1 hs1Q hQ_le3 hvi_notQ
      hd4s1 hd3s1 hNbase_no_s1 N hV hmin⟩
  -- Pick modeA!
  have hmodeA_ex : ∃ modeA : ℕ,
      modeA ≤ (if d4v == 0 && d3v == 1 then 1 else 0) ∧
      (d4v = 0 → d3v = 1 → modeA = 0 → ∃ c0 : Fin 7, c0 ∉ av ∧ v_i ∈ colorU c3 c0 ∧ 2 ≤ (colorBc c3 c0).card) ∧
      (d4v = 0 → d3v = 1 → modeA = 1 → ∃ c0 : Fin 7, ∃ t0,
        c3 t0 = c0 ∧ c0 ∉ av ∧ v_i ∈ t0.1 ∧ t0.1.card = 3 ∧ ∀ X, c3 X = c0 ↔ X = t0) := by
    by_cases hA : d4v = 0 ∧ d3v = 1
    · obtain ⟨t0b, ht0b⟩ := card_pos.mp (by omega : 0 < (L.filter fun b => b.card = 3 ∧ v_i ∈ b).card)
      obtain ⟨ht0L, ht03, hvit0⟩ := mem_filter.mp ht0b
      obtain ⟨t0, ht0_eq⟩ : ∃ t0, c3 t0 = c3 t0 ∧ t0.1 = t0b :=
        ⟨⟨t0b, mem_filter.mpr ⟨ht0L, by omega⟩⟩, rfl, rfl⟩
      have hvit0' : v_i ∈ t0.1 := ht0_eq.2 ▸ hvit0
      have ht03' : t0.1.card = 3 := ht0_eq.2 ▸ ht03
      let c0 := c3 t0
      have hc0_not : c0 ∉ av := fun h => (hav_spec c0 h).1 (mem_biUnion.mpr ⟨t0, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvit0'⟩)
      have hviUc0 : v_i ∈ colorU c3 c0 := mem_biUnion.mpr ⟨t0, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvit0'⟩
      by_cases hge2 : 2 ≤ (colorBc c3 c0).card
      · exact ⟨0, by simp [hA.1, hA.2], fun _ _ _ => ⟨c0, hc0_not, hviUc0, hge2⟩, fun _ _ h => by omega⟩
      · refine ⟨1, by simp [hA.1, hA.2], fun _ _ h => by omega, fun _ _ _ => ⟨c0, t0, rfl, hc0_not, hvit0', ht03', fun X => ?_⟩⟩
        constructor
        · intro hXc
          have h1 : (colorBc c3 c0).card ≤ 1 := by omega
          exact card_le_one.mp h1 X (mem_filter.mpr ⟨mem_attach _ _, hXc⟩) t0 (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
        · rintro rfl; rfl
    · refine ⟨0, by simp, fun h0 h1 _ => absurd ⟨h0, h1⟩ hA, fun h0 h1 _ => absurd ⟨h0, h1⟩ hA⟩
  obtain ⟨modeA, hmodeA_le, hlemA_0, hlemA_1⟩ := hmodeA_ex
  -- Pick modeB!
  have hmodeB_ex : ∃ modeB : ℕ,
      modeB ≤ (if W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1 then 4 else 0) ∧
      (W0 = 1 → v_i ≠ s1 → d3v = 0 → u0c ≤ 1 → modeB = 0 →
        ∃ c0 : Fin 7, c0 ∉ C_reach ∧ v_i ∈ colorU c3 c0 ∧ ∃ e ∈ N c0, s1 ∈ e) ∧
      (W0 = 1 → v_i ≠ s1 → d3v = 0 → u0c ≤ 1 → modeB = 1 →
        (∃ c0 : Fin 7, c0 ∉ C_reach ∧ s1 ∈ colorU c3 c0) ∧ u0c ≠ 0) ∧
      (W0 = 1 → v_i ≠ s1 → d3v = 0 → u0c ≤ 1 → modeB = 2 →
        ∀ c ∈ C_reach, ∀ e ∈ ((N c).filter fun f => v_i ∉ f) \ N_base c, s1 ∈ e → Disjoint (e.erase s1) A_uncov) ∧
      (W0 = 1 → v_i ≠ s1 → d3v = 0 → u0c ≤ 1 → modeB = 3 →
        ∃ c0 : Fin 7, c0 ∉ av ∧ v_i ∈ colorU c3 c0 ∧ 2 ≤ (colorBc c3 c0).card) ∧
      (W0 = 1 → v_i ≠ s1 → d3v = 0 → u0c ≤ 1 → modeB = 4 →
        3 + debv ≤ Q_6.card + E_bad.card ∧ 3 ≤ Q_6.card + (R.card - 1) / 2 ∧
        2 ≤ E_bad.card ∧ 2 ≤ debv + (R.card - 1) / 2) := by
    by_cases hB : W0 = 1 ∧ v_i ≠ s1 ∧ d3v = 0 ∧ u0c ≤ 1
    · obtain ⟨hW01, hne, hd3v0, hu0c1⟩ := hB
      have hisf : is_s1 = false := decide_eq_false hne
      have hvR : v_i ∈ R := (mem_insert.mp hvi_mem).elim (fun h => absurd h hne) id
      have hd4vi : d4v = 1 := hR_W1 v_i hvR
      obtain ⟨bv, hbv⟩ := card_pos.mp (by omega : 0 < (L.filter fun b => b.card = 4 ∧ v_i ∈ b).card)
      obtain ⟨hbvL, hbv4, hvbv⟩ := mem_filter.mp hbv
      obtain ⟨hs1Q, hs1rem6⟩ := hu0_in_Q6_le1 hW01 hne hu0c1
      have hd4s1 := (hW0_1_spec hW01).1
      have hd3s1_le1 : (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card ≤ 1 := by
        have : u0c = min 3 (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card := if_pos ⟨hW01, by simp [is_s1, hne]⟩; omega
      have hQ_sub : ∀ x ∈ Q, x = s1 ∨ (x ∈ R ∧ (L.filter fun b => b.card = 3 ∧ x ∈ b).card ≤ 1) := fun x hx => by
        rcases hQ_mem x hx with ⟨_, _, hxs1⟩ | hxR
        · exact Or.inl hxs1
        · right; refine ⟨hxR, ?_⟩
          have h7 := hQ_sub_Pact x hx
          have h12x : (L.filter fun e => e.card = 2 ∧ x ∈ e).card +
              3 * (L.filter fun b => b.card = 4 ∧ x ∈ b).card +
              2 * (L.filter fun b => b.card = 3 ∧ x ∈ b).card = 12 := by
            convert deg_eq_12_std L hsize hlin hcov hb4 x
          have hd4x := hR_W1 x hxR
          have hle : remN L N_base x ≤ (L.filter fun e => e.card = 2 ∧ x ∈ e).card := card_le_card sdiff_subset
          omega
      have hdisj5 := lemma_B_c0_swap_u0 L hsize hlin hcov hb4 c3 N_base R hNb_eq Q v_i s1 hvR hs1_notR
        hs1Q hQ_sub hd4s1 hd3s1_le1 bv hbvL hbv4 hvbv hd4vi hd3v0 N hV hmin hs1rem6
        C_reach (fun c hc => hav_spec c (hCr_sub hc)) hreach_N
      let c0 := c3 ⟨bv, mem_filter.mpr ⟨hbvL, by omega⟩⟩
      have hviUc0 : v_i ∈ colorU c3 c0 := mem_biUnion.mpr
        ⟨⟨bv, mem_filter.mpr ⟨hbvL, by omega⟩⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvbv⟩
      have hc0_not_av : c0 ∉ av := fun h => (hav_spec c0 h).1 hviUc0
      have hc0_not_Cr : c0 ∉ C_reach := fun h => hc0_not_av (hCr_sub h)
      rcases hdisj5 with h0 | h1 | h2 | h3 | h4
      · exact ⟨0, by simp [hW01, hisf, hd3v0, hu0c1], fun _ _ _ _ _ => ⟨c0, hc0_not_Cr, hviUc0, h0⟩,
          fun _ _ _ _ h => by omega, fun _ _ _ _ h => by omega, fun _ _ _ _ h => by omega, fun _ _ _ _ h => by omega⟩
      · have hu0c_ne0 : u0c ≠ 0 := by
          have hu0_eq : u0c = min 3 (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card := if_pos ⟨hW01, by simp [is_s1, hne]⟩
          have hd3_1 : (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card = 1 := h1.2
          rw [hd3_1] at hu0_eq; omega
        exact ⟨1, by simp [hW01, hisf, hd3v0, hu0c1], fun _ _ _ _ h => by omega,
          fun _ _ _ _ _ => ⟨⟨c0, hc0_not_Cr, h1.1⟩, hu0c_ne0⟩,
          fun _ _ _ _ h => by omega, fun _ _ _ _ h => by omega, fun _ _ _ _ h => by omega⟩
      · exact ⟨2, by simp [hW01, hisf, hd3v0, hu0c1], fun _ _ _ _ h => by omega, fun _ _ _ _ h => by omega,
          fun _ _ _ _ _ => h2, fun _ _ _ _ h => by omega, fun _ _ _ _ h => by omega⟩
      · exact ⟨3, by simp [hW01, hisf, hd3v0, hu0c1], fun _ _ _ _ h => by omega, fun _ _ _ _ h => by omega,
          fun _ _ _ _ h => by omega, fun _ _ _ _ _ => ⟨c0, hc0_not_av, hviUc0, h3⟩, fun _ _ _ _ h => by omega⟩
      · exact ⟨4, by simp [hW01, hisf, hd3v0, hu0c1], fun _ _ _ _ h => by omega, fun _ _ _ _ h => by omega,
          fun _ _ _ _ h => by omega, fun _ _ _ _ h => by omega, fun _ _ _ _ _ => h4⟩
    · have hBf : (W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1) = false := by
        cases h' : (W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1); rfl
        exfalso; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h'
        have hne : v_i ≠ s1 := fun heq => by simp [is_s1, heq] at h'
        exact hB ⟨h'.1.1.1, hne, h'.1.2, h'.2⟩
      exact ⟨0, by simp [hBf],
        fun h1 h2 h3 h4 _ => absurd ⟨h1, h2, h3, h4⟩ hB,
        fun h1 h2 h3 h4 _ => absurd ⟨h1, h2, h3, h4⟩ hB,
        fun h1 h2 h3 h4 _ => absurd ⟨h1, h2, h3, h4⟩ hB,
        fun h1 h2 h3 h4 _ => absurd ⟨h1, h2, h3, h4⟩ hB,
        fun h1 h2 h3 h4 _ => absurd ⟨h1, h2, h3, h4⟩ hB⟩
  obtain ⟨modeB, hmodeB_le, hlemB_0, hlemB_1_all, hlemB_2, hlemB_3, hlemB_4⟩ := hmodeB_ex
  -- 7. Q_6 / eb_qcov bounds!
  have hAc_no_eb : ∀ w ∈ A_cov, ({v_i, w} : Block13) ∉ E_bad := fun w hw =>
    (mem_sdiff.mp (hAC_sub_L2 w (mem_union_right _ hw))).2
  have hq6 := q6_and_ebqcov_bounds L hsize hlin hcov hb4 c3 hc3 N_base R hR_W1 hR_le5 hNb_eq
    s1 v_i hs1_notR (mem_insert.mp hvi_mem) hvi_Pact W0 hW0_le1 hR5_W0 (fun h => (hW0_1_spec h).1)
    Q hvi_notQ hQ_sub_Pact hQ_mem hQ_W1_is_s1 hQ_R_ord N hV C_reach av hCr_sub hCr_pos hav_spec
    A_cov rfl hAc_card hAc_no_eb hblock_c u0c modeB
    (by clear * -; dsimp only [u0c, is_s1]; split_ifs <;> simp_all) hu0_in_Q6_le1 hlemB_0
    (fun h1 h2 h3 h4 h5 => (hlemB_1_all h1 h2 h3 h4 h5).1)
    (fun hle4 x hx => by rw [hNb_eq]; exact heb_cnt.2.2.2.2.2.2.2.2.2.2.1 hle4 x hx)
    (fun h5 hp => by simp only [hNb_eq]; exact heb_cnt.2.2.2.2.2.2.2.2.2.2.2 h5 hp)
  -- 8. Pair count N2pp bounds + sdpc_p + sdpc_b!
  have hEb_spec : ∀ e ∈ E_bad, e ∈ L ∧ e.card = 2 ∧
      (∀ u ∈ e, (L.filter fun b => b.card = 4 ∧ u ∈ b).card = 1 ∧ (L.filter fun b => b.card = 3 ∧ u ∈ b).card ≤ 1) := by
    intro e he
    dsimp only [E_bad] at he; rw [hNb_eq] at he
    have hf := mem_filter.mp he
    exact ⟨(mem_filter.mp hf.1).1, (mem_filter.mp hf.1).2, fun u hu => ⟨hR_W1 u (hf.2.1 hu), hf.2.2.1 u hu⟩⟩
  have hdrop_spec : drop_u0 = true → s1 ≠ v_i ∧ (L.filter fun b => b.card = 4 ∧ s1 ∈ b).card = 0 ∧ d3v = 0 := by
    intro hd; simp only [drop_u0, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hd
    have hne : v_i ≠ s1 := fun h => by simp [is_s1, h] at hd
    exact ⟨hne.symm, (hW0_1_spec hd.1.1).1, hd.2⟩
  have hpair := pair_count_N2pp_bounds L hsize hlin hcov hb4 hn4 hno3 c3 hc3 E_bad hEb_spec v_i s1 drop_u0 hdrop_spec
    C_reach (fun c hc => (hav_spec c (hCr_sub hc)).1)
  -- 9. Summed color bounds!
  have hsum := summed_color_bounds L hsize hlin hcov hb4 hn4 hno3 hL3_lo c3 hc3 hc3_min N_base R hNb_subR
    Q s1 v_i hs1_notR (mem_insert.mp hvi_mem) W0 rfl (fun h => (hW0_1_spec h).1) N hV hmin av C_reach hCr_sub
    hav_card hav_spec A_uncov A_cov hAu_card hAc_card hdisj_AC hAC_sub_L2 hblock_u hblock_c hswap
    u0c modeA modeB (by clear * -; dsimp only [u0c, is_s1]; split_ifs <;> simp_all) hlemA_0 hlemA_1 (fun h1 h2 h3 h4 h5 => (hlemB_1_all h1 h2 h3 h4 h5).1) hlemB_2 hlemB_3
  -- 10. Pick sdpc_b (with bv if d4v = 1, else 0) and prove sdpc_p + sdpc_b ≤ 6 - 3*W0 - W1 and rows 80..83!
  let B4c := fun c => (colorBc c3 c).filter fun X => X.1.card = 4
  let B3c := fun c => (colorBc c3 c).filter fun X => X.1.card = 3
  let sc4 := ∑ c ∈ C_reach, (B4c c).card
  let sc3 := ∑ c ∈ C_reach, (B3c c).card
  let sk4 := ∑ c ∈ C_reach, ∑ X ∈ B4c c, (X.1 ∩ N2pp).card
  let sk3 := ∑ c ∈ C_reach, ∑ X ∈ B3c c, (X.1 ∩ N2pp).card
  let spr := ∑ c ∈ C_reach, ∑ X ∈ colorBc c3 c, (X.1 ∩ N2pp).card.choose 2
  let sdpc_p := ∑ c ∈ C_reach, if (B4c c).card = 2 then 1 else 0
  have hsdpc_b_ex : ∃ sdpc_b : ℕ,
      sdpc_p + sdpc_b ≤ 6 - 3 * W0 - W1 ∧
      (d4v = 1 → sk4 + sdpc_p ≤ 4 * sc4 ∧ sk4 ≤ 3 * sc4 + sdpc_b ∧
        sk4 + sdpc_p + debv ≤ 15 + (6 - 3 * W0 - W1) ∧
        sk4 + (3 - d3v) * (5 - sc4) + sdpc_p ≤ 15 + (6 - 3 * W0 - W1)) := by
    by_cases hd4_1 : d4v = 1
    · obtain ⟨bv, hbv⟩ := card_pos.mp (by omega : 0 < (L.filter fun b => b.card = 4 ∧ v_i ∈ b).card)
      obtain ⟨hbvL, hbv4, hvbv⟩ := mem_filter.mp hbv
      have hne_bv : ∀ c ∈ C_reach, ∀ A, c3 A = c → A.1 ≠ bv := by
        intro c hcC A hAc heq
        exact (hav_spec c (hCr_sub hcC)).1 (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hAc⟩, heq ▸ hvbv⟩)
      have hdpc := dpc_pair_add_bv_le_dp_budget L hsize hlin hcov hb4 hn4 c3 hc3 C_reach bv
        (mem_filter.mpr ⟨hbvL, hbv4⟩) hne_bv
      have hB4_eq : ∀ c, (L.filter fun b => 3 ≤ b.card).attach.filter (fun A => c3 A = c ∧ A.1.card = 4) = B4c c := by
        intro c; ext A; simp [B4c, colorBc]
      simp only [hB4_eq, sum_add_distrib] at hdpc
      have h80 := hpair.2.2.1 bv hbvL hbv4 hvbv hd4_1
      have hW0_c : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = W0 := rfl
      have hW1_c : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card = W1 := rfl
      rw [hW0_c, hW1_c] at hdpc
      let sdpc_b_v := ∑ c ∈ C_reach, if ∃ X ∈ B4c c, Disjoint X.1 bv then 1 else 0
      have hdpc_b : sdpc_p + sdpc_b_v + 3 * W0 + W1 ≤ 6 := by
        have heq1 : sdpc_p = ∑ c ∈ C_reach, if (B4c c).card = 2 then 1 else 0 := rfl
        have heq2 : sdpc_b_v = ∑ c ∈ C_reach, if ∃ A ∈ B4c c, Disjoint A.1 bv then 1 else 0 :=
          Finset.sum_congr rfl fun c _ => if_congr Iff.rfl rfl rfl
        rw [heq1, heq2]; exact hdpc
      refine ⟨sdpc_b_v, by clear * - hdpc_b; omega, fun _ => ⟨h80.1, ?_, ?_, ?_⟩⟩
      · exact h80.2.1.trans (Nat.add_le_add_left (le_of_eq (Finset.sum_congr rfl fun c _ => if_congr Iff.rfl rfl rfl)) (3 * sc4))
      · have h80a : sk4 + sdpc_p + debv + 3 * W0 + W1 ≤ 21 := by rw [← hW0_c, ← hW1_c]; exact h80.2.2.1
        clear * - h80a h3W0_W1; omega
      · have h80b : sk4 + (3 - d3v) * (5 - sc4) + sdpc_p + 3 * W0 + W1 ≤ 21 := by rw [← hW0_c, ← hW1_c]; exact h80.2.2.2
        clear * - h80b h3W0_W1; omega
    · have hdpc := dpc_pair_le_dp_budget L hsize hlin hcov hb4 hn4 c3 hc3 C_reach
      have hB4_eq : ∀ c, (L.filter fun b => 3 ≤ b.card).attach.filter (fun A => c3 A = c ∧ A.1.card = 4) = B4c c := by
        intro c; ext A; simp [B4c, colorBc]
      simp only [hB4_eq] at hdpc
      have hW0_c : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = W0 := rfl
      have hW1_c : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card = W1 := rfl
      rw [hW0_c, hW1_c] at hdpc
      exact ⟨0, by clear * - hdpc; omega, fun h => absurd h hd4_1⟩
  obtain ⟨sdpc_b, hdpc_tot, h80_83⟩ := hsdpc_b_ex
  -- 11. Prove validKey W0 is_s1 W1 d3v debv r0 r1 u0c u0q s modeA modeB = true!
  have hvalid : validKey W0 is_s1 W1 d3v debv r0 r1 u0c u0q s modeA modeB = true := by
    unfold validKey
    dsimp only
    -- Check all 17 conjuncts in validKey!
    have hc1 : (if W0 == 0 then (if is_s1 then 1 else 2) else (if is_s1 then 0 else 1)) ≤ W1 ∧
        W1 ≤ (if W0 == 0 then 6 else 3) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hW0_le1' with hW0 | hW0
      · simp only [hW0, beq_self_eq_true, ↓reduceIte]
        by_cases his : is_s1 = true
        · simp only [his, ↓reduceIte]; clear * - hW0 hW1_pos_0 h3W0_W1; omega
        · simp only [his, Bool.false_eq_true, ↓reduceIte]
          have hne : v_i ≠ s1 := fun h => by simp [is_s1, h] at his
          have hvR : v_i ∈ R := (mem_insert.mp hvi_mem).elim (fun h => absurd h hne) id
          have hRpos : 1 ≤ R.card := card_pos.mpr ⟨v_i, hvR⟩
          clear * - hW0 hRpos hP_card h3W0_W1; omega
      · simp only [hW0, beq_iff_eq, one_ne_zero, ↓reduceIte]
        by_cases his : is_s1 = true
        · simp only [his, ↓reduceIte]; clear * - hW0 h3W0_W1; omega
        · simp only [his, Bool.false_eq_true, ↓reduceIte]
          have hne : v_i ≠ s1 := fun h => by simp [is_s1, h] at his
          have hvR : v_i ∈ R := (mem_insert.mp hvi_mem).elim (fun h => absurd h hne) id
          have hRpos : 1 ≤ R.card := card_pos.mpr ⟨v_i, hvR⟩
          clear * - hW0 hRpos hP_card h3W0_W1; omega
    have hc2 : d3v ≤ if (if W0 == 1 && is_s1 then 0 else 1) == 0 then 2 else 1 := by
      clear * - hd4v_eq hd3v_hi; rw [← hd4v_eq]; split_ifs at hd3v_hi ⊢ <;> simp_all
    have hd2v_eq : (L.filter fun e => e.card = 2 ∧ v_i ∈ e).card =
        (if (if W0 == 1 && is_s1 then 0 else 1) == 0 then 12 else 9) - 2 * d3v := by
      clear * - hd4v_eq h12_vi
      have h01 : d4v = 0 ∨ d4v = 1 := by rw [hd4v_eq]; split_ifs <;> omega
      rw [← hd4v_eq]
      rcases h01 with h0 | h1
      · simp [h0] at h12_vi ⊢; omega
      · simp [h1] at h12_vi ⊢; omega
    have hc3 : debv ≤ if is_s1 || 1 ≤ d3v then 0
        else min (((if (if W0 == 1 && is_s1 then 0 else 1) == 0 then 12 else 9) - 2 * d3v) - 7)
          ((if W0 == 1 then W1 else W1 - 1) - 1) := by
      by_cases h : (is_s1 || 1 ≤ d3v) = true
      · rw [if_pos h]; exact le_of_eq (hdebv_zero_if' h)
      · rw [if_neg h]
        have hisf : is_s1 = false := by
          have hf := Bool.eq_false_iff.mpr h; exact (Bool.or_eq_false_iff.mp hf).1
        have hne : v_i ≠ s1 := fun heq => by simp [is_s1, heq] at hisf
        have hvR : v_i ∈ R := (mem_insert.mp hvi_mem).elim (fun heq => absurd heq hne) id
        have hdeb_le_R : debv ≤ R.card - 1 := by
          have hsub : N_eb ⊆ R.erase v_i := fun u hu => by
            obtain ⟨c, _, hc⟩ := mem_biUnion.mp (mem_filter.mp hu).2
            have h2 := (mem_filter.mp (hNb_sub c hc)).2
            have hne' : u ≠ v_i := fun heq => by rw [heq, pair_eq_singleton, card_singleton] at h2; omega
            exact mem_erase.mpr ⟨hne', hNb_subR c {v_i, u} hc (by simp)⟩
          have hle := card_le_card hsub; rw [hNeb_card, card_erase_of_mem hvR] at hle; exact hle
        rw [hR_card_eq] at hdeb_le_R
        clear * - hdeb_le_R hd2v_eq hrem_base_vi hvi_Pact; omega
    have hc4 : 7 ≤ ((if (if W0 == 1 && is_s1 then 0 else 1) == 0 then 12 else 9) - 2 * d3v) - debv := by
      clear * - hd2v_eq hrem_base_vi hvi_Pact; omega
    have hdisj_R01 : Disjoint R0 R1 := Finset.disjoint_left.mpr fun v h0 h1 => by
      have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
    have hr01_le_R : r0 + r1 ≤ R.card := by
      rw [← card_union_of_disjoint hdisj_R01]; exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have hc5 : r0 ≤ (if W0 == 1 then W1 else W1 - 1) ∧ r1 ≤ (if W0 == 1 then W1 else W1 - 1) - r0 := by
      rw [hR_card_eq] at hr01_le_R; clear * - hr01_le_R; omega
    have hc6 : (if !is_s1 then
        if d3v == 0 then decide (1 ≤ r0) && decide (debv + 1 ≤ r0 + r1) &&
          decide (r0 + r1 ≤ debv + 1 + (if (6 - 3 * W0 - W1) == 0 || (if W0 == 1 then W1 else W1 - 1) ≤ 1 then 0 else 1))
        else decide (1 ≤ r1) && decide (r0 ≤ (if (6 - 3 * W0 - W1) == 0 || (if W0 == 1 then W1 else W1 - 1) ≤ 1 then 0 else 1))
      else if W0 == 0 && d3v == 1 then r0 == 0 else true) = true := by
      have hsh_eq : (if 3 * W0 + W1 = 6 ∨ R.card ≤ 1 then 0 else 1) =
          (if (6 - 3 * W0 - W1) == 0 || (if W0 == 1 then W1 else W1 - 1) ≤ 1 then 0 else 1) := by
        clear * - hR_card_eq h3W0_W1; rw [hR_card_eq]; split_ifs <;> simp_all <;> omega
      by_cases his : is_s1 = true
      · rw [if_neg (by simp [his])]
        by_cases h01 : (W0 == 0 && d3v == 1) = true
        · rw [if_pos h01]; simp only [Bool.and_eq_true, beq_iff_eq] at h01 ⊢
          exact h0s1d1_r0 h01.1 his h01.2
        · rw [if_neg h01]
      · have hisf : is_s1 = false := Bool.eq_false_iff.mpr his
        have hne : v_i ≠ s1 := fun heq => by simp [is_s1, heq] at hisf
        have hvR : v_i ∈ R := (mem_insert.mp hvi_mem).elim (fun heq => absurd heq hne) id
        simp only [hisf, Bool.not_false, ↓reduceIte]
        by_cases hd0 : d3v = 0
        · rw [if_pos (by simp [hd0])]; simp only [Bool.and_eq_true, decide_eq_true_eq]
          have hvR0 : v_i ∈ R0 := mem_filter.mpr ⟨hvR, hd0⟩
          have hr0p : 1 ≤ r0 := card_pos.mpr ⟨v_i, hvR0⟩
          have h9 := heb_cnt.2.2.2.2.2.2.2.2.1 v_i hvR0
          have h9a : debv + 1 ≤ r0 + r1 := by dsimp only [debv, E_bad]; rw [hNb_eq]; exact h9.1
          have h9b : r0 + r1 ≤ debv + 1 + (if 3 * W0 + W1 = 6 ∨ R.card ≤ 1 then 0 else 1) := by
            dsimp only [debv, E_bad]; rw [hNb_eq]; exact h9.2.1
          rw [hsh_eq] at h9b; exact ⟨⟨hr0p, h9a⟩, h9b⟩
        · have hd1 : d3v = 1 := by simp [hd4v_eq, hisf] at hd3v_hi; omega
          rw [if_neg (by simp [hd1])]; simp only [Bool.and_eq_true, decide_eq_true_eq]
          have hvR1 : v_i ∈ R1 := mem_filter.mpr ⟨hvR, hd1⟩
          have hr1p : 1 ≤ r1 := card_pos.mpr ⟨v_i, hvR1⟩
          have hdeb0 : debv = 0 := hdebv_zero_if' (by simp [hd1])
          have h10 : r0 ≤ if 3 * W0 + W1 = 6 ∨ R.card ≤ 1 then 0 else 1 :=
            heb_cnt.2.2.2.2.2.2.2.2.2.1 v_i hvR1 (by dsimp only [debv, E_bad] at hdeb0; rwa [hNb_eq] at hdeb0)
          rw [hsh_eq] at h10; exact ⟨hr1p, h10⟩
    have hc7 : u0c ≤ if W0 == 0 || is_s1 then 0 else 3 := by
      clear * - hW0_le1'; dsimp only [u0c, is_s1]; split_ifs <;> simp_all <;> omega
    have hc8 : ((if W0 == 1 then W1 else W1 - 1) - r0 - r1 == 0 ||
        decide ((if (W0 == 1 && ((is_s1 && d3v == 0) || (!is_s1 && u0c == 0))) then 1 else 0) +
          ((r0 + (if W0 == 0 && is_s1 && d3v == 0 then 1 else 0)) -
            (if (6 - 3 * W0 - W1) == 0 then 0 else if (6 - 3 * W0 - W1) ≤ 2 then 1 else 3)) ≤ 5)) = true := by
      have hr2_eq : (R.filter fun v => 2 ≤ (L.filter fun b => b.card = 3 ∧ v ∈ b).card).card =
          (if W0 == 1 then W1 else W1 - 1) - r0 - r1 := by
        have hd02 : Disjoint R0 (R.filter fun v => 2 ≤ (L.filter fun b => b.card = 3 ∧ v ∈ b).card) :=
          Finset.disjoint_left.mpr fun v h0 h2 => by have := (mem_filter.mp h0).2; have := (mem_filter.mp h2).2; omega
        have hd12 : Disjoint R1 (R.filter fun v => 2 ≤ (L.filter fun b => b.card = 3 ∧ v ∈ b).card) :=
          Finset.disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        have hun : R0 ∪ R1 ∪ (R.filter fun v => 2 ≤ (L.filter fun b => b.card = 3 ∧ v ∈ b).card) = R := by
          ext v; simp only [R0, R1, mem_union, mem_filter]
          constructor
          · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
          · intro h; by_cases h0 : (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0
            · exact Or.inl (Or.inl ⟨h, h0⟩)
            · by_cases h1 : (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 1
              · exact Or.inl (Or.inr ⟨h, h1⟩)
              · exact Or.inr ⟨h, by omega⟩
        have hc := congrArg Finset.card hun
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd02, hd12⟩), card_union_of_disjoint hdisj_R01, hR_card_eq] at hc
        clear * - hc; omega
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      rcases hr2_or with h0 | hle5
      · left
        have hW_if : (if W0 == 1 then W1 else W1 - 1) = (if W0 = 1 then W1 else W1 - 1) := by
          clear * -; split_ifs <;> simp_all
        rw [← hW_if, ← hr2_eq]; exact h0
      · right
        have h2 : (if W0 == 0 && is_s1 && d3v == 0 then 1 else 0) =
            (if W0 = 0 ∧ is_s1 = true ∧ d3v = 0 then 1 else 0) := by
          clear * -; split_ifs with a b <;> simp_all
        rw [h2]; exact hle5
    have hc9 : max 1 ((7 - (if W0 == 1 && is_s1 then 0 else 1) - d3v - debv) -
        ((((if (if W0 == 1 && is_s1 then 0 else 1) == 0 then 12 else 9) - 2 * d3v) - debv) - 7)) ≤ s ∧
        s ≤ 7 - (if W0 == 1 && is_s1 then 0 else 1) - d3v - debv := by
      have hav_eq : av.card = 7 - (if W0 == 1 && is_s1 then 0 else 1) - d3v - debv := by
        clear * - hav_card hd4v_eq; omega
      clear * - hav_eq hCr_pos hq_add_s hrem_add_q hrem_ge7 hrem_base_vi hd2v_eq; omega
    have hc10 : u0q ≤ (if W0 == 1 && !is_s1 && u0c ≤ 2 then 1 else 0) ∧
        (u0q = 0 ∨ 1 ≤ (7 - (if W0 == 1 && is_s1 then 0 else 1) - d3v - debv) - s) := by
      refine ⟨by clear * - ; dsimp only [u0q]; split_ifs <;> simp_all, ?_⟩
      have hq6_1 : u0q = 0 ∨ 1 ≤ q := hq6.2.2.1
      have hav_eq : av.card = 7 - (if W0 == 1 && is_s1 then 0 else 1) - d3v - debv := by
        clear * - hav_card hd4v_eq; omega
      clear * - hq6_1 hav_eq hq_add_s; omega
    have hc11 : modeA ≤ (if (if W0 == 1 && is_s1 then 0 else 1) == 0 && d3v == 1 then 1 else 0) := by
      rw [← hd4v_eq]; exact hmodeA_le
    have hc12 : (!(W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1) || u0c != 0 || modeB != 1) = true := by
      by_cases h : (W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1) = true
      · by_cases hm : modeB = 1
        · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h
          have hne : v_i ≠ s1 := fun heq => by simp [is_s1, heq] at h
          have hne0 := (hlemB_1_all h.1.1.1 hne h.1.2 h.2 hm).2
          simp [hne0]
        · simp [hm]
      · simp [h]
    have hc13 : (!(W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1) || modeB != 4 ||
        decide (2 ≤ debv + (if is_s1 then (if W0 == 1 then W1 else W1 - 1) / 2 else ((if W0 == 1 then W1 else W1 - 1) - 1) / 2))) = true := by
      by_cases h : (W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1) = true
      · by_cases hm : modeB = 4
        · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h
          have hne : v_i ≠ s1 := fun heq => by simp [is_s1, heq] at h
          have h4 := (hlemB_4 h.1.1.1 hne h.1.2 h.2 hm).2.2.2
          rw [hR_card_eq] at h4
          have hisf : is_s1 = false := h.1.1.2
          simp only [hisf, Bool.false_eq_true, ↓reduceIte, h4, decide_true, Bool.or_true]
        · simp [hm]
      · simp [h]
    have hc14 : (if W0 == 1 && !is_s1 && u0c ≤ 2 && u0q == 1 then
        decide (s ≤ (u0c - (if (W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1) && modeB == 1 then 1 else 0)) +
          (((6 - 2 * u0c) - (if (W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1) && modeB == 0 then 1 else 0)) - 1))
        else true) = true := by
      by_cases h : (W0 == 1 && !is_s1 && u0c ≤ 2 && u0q == 1) = true
      · rw [if_pos h]; simp only [decide_eq_true_eq]
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h
        have hisf : decide (v_i = s1) = false := h.1.1.2
        have hf := hq6.2.2.2.1 ⟨h.1.1.1, by simp [hisf], h.1.2, h.2⟩
        simp only [h.1.1.1, hisf, h.1.2, Bool.not_false, and_self, ↓reduceIte] at hf
        dsimp only [s, d3v, is_s1]
        simpa only [h.1.1.1, hisf, h.1.2, Bool.not_false] using hf
      · rw [if_neg h]
    have hc10b : (u0q == 0 || decide (1 ≤ (7 - (if W0 == 1 && is_s1 then 0 else 1) - d3v - debv) - s)) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; exact hc10.2
    exact ba (ba (ba (ba (ba (ba (ba (ba (ba (ba (ba (ba (ba (ba (ba (ba
      (ba (bd hc1.1) (bd hc1.2)) (bd hc2)) (bd hc3)) (bd hc4)) (bd hc5.1)) (bd hc5.2)) hc6) (bd hc7)) hc8)
      (ba (bd hc9.1) (bd hc9.2))) (bd hc10.1)) hc10b) (bd hc11)) (bd hmodeB_le)) hc12) hc13) hc14
  -- 12. Verify all 100 rows of rowsOf via rowsOf_all_hold!
  let T := L.filter fun b => b.card = 3
  let P_all := insert s1 R
  let t0 := (T.filter fun b => (b ∩ P_all).card = 0).card
  let t1 := (T.filter fun b => (b ∩ P_all).card = 1).card
  let t2 := (T.filter fun b => (b ∩ P_all).card = 2).card
  let t3 := (T.filter fun b => (b ∩ P_all).card = 3).card
  let sum_d3_P := ∑ v ∈ P_all, (L.filter fun b => b.card = 3 ∧ v ∈ b).card
  let d3_u0 := if W0 = 1 ∧ !is_s1 then (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card else 0
  let sum_deb_r0 := ∑ v ∈ R0, (E_bad.filter fun e => v ∈ e).card
  let eb_d3_sum := ((E_bad.filter fun e => v_i ∈ e).filter fun e => ∃ y ∈ e, (L.filter fun b => b.card = 3 ∧ y ∈ b).card = 1).card
  let q_r1_cov := (Q_cov6 ∩ R1).card
  let q_r1_oth := (Q_oth6 ∩ R1).card
  let N_nonBase := fun c => ((N c).filter fun f => v_i ∉ f) \ N_base c
  let smc := ∑ c ∈ C_reach, (Q_cov6.filter fun x => ∃ e ∈ N_nonBase c, x ∈ e).card
  let smo := ∑ c ∈ C_reach, (Q_oth6.filter fun x => ∃ e ∈ N_nonBase c, x ∈ e).card
  let seb := ∑ c ∈ C_reach, (N c ∩ N_base c).card
  let su0h := ∑ c ∈ C_reach, if drop_u0 = true ∧ s1 ∈ colorU c3 c then 1 else 0
  let eb_qcov := ∑ c ∈ C_reach, ((Q_cov6 ∩ R0).filter fun x => ∃ e ∈ N_base c, x ∈ e).card
  let min_cov := if W0 = 1 ∧ is_s1 then 0
    else u0q * (if u0q = 1 then s - (if (if W0 = 1 ∧ !is_s1 ∧ u0c ≤ 2 then 1 else 0) = 1
      then u0c - (if (W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1) && modeB == 1 then 1 else 0) else 0) else 0) +
      (Q_cov6.card - q_r1_cov - u0q) * (s - 1) + q_r1_cov * (s - 2)
  have hd2v_eq' : (L.filter fun e => e.card = 2 ∧ v_i ∈ e).card =
      (if (if W0 == 1 && is_s1 then 0 else 1) == 0 then 12 else 9) - 2 * d3v := by
    clear * - hd4v_eq h12_vi
    have h01 : d4v = 0 ∨ d4v = 1 := by rw [hd4v_eq]; split_ifs <;> omega
    rw [← hd4v_eq]
    rcases h01 with h0 | h1
    · simp [h0] at h12_vi ⊢; omega
    · simp [h1] at h12_vi ⊢; omega
  have hr0_ch2 : r0.choose 2 = ch2 r0 := choose_two_eq_ch2 r0 (by have : r0 ≤ R.card := card_le_card (filter_subset _ _); clear * - this hR_le5; omega)
  have hmsh_eq : (if 3 * W0 + W1 = 6 ∨ R.card ≤ 1 then 0 else if R.card ≤ 3 then 1 else 2) =
      (if (6 - 3 * W0 - W1) == 0 || (if W0 == 1 then W1 else W1 - 1) ≤ 1 then 0
       else if (if W0 == 1 then W1 else W1 - 1) ≤ 3 then 1 else 2) := by
    clear * - hR_card_eq h3W0_W1; rw [hR_card_eq]; split_ifs <;> simp_all <;> omega
  have hr2_eq' : (R.filter fun v => 2 ≤ (L.filter fun b => b.card = 3 ∧ v ∈ b).card).card =
      (if W0 == 1 then W1 else W1 - 1) - r0 - r1 := by
    have hd01 : Disjoint R0 R1 := Finset.disjoint_left.mpr fun v h0 h1 => by have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
    have hd02 : Disjoint R0 (R.filter fun v => 2 ≤ (L.filter fun b => b.card = 3 ∧ v ∈ b).card) :=
      Finset.disjoint_left.mpr fun v h0 h2 => by have := (mem_filter.mp h0).2; have := (mem_filter.mp h2).2; omega
    have hd12 : Disjoint R1 (R.filter fun v => 2 ≤ (L.filter fun b => b.card = 3 ∧ v ∈ b).card) :=
      Finset.disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hun : R0 ∪ R1 ∪ (R.filter fun v => 2 ≤ (L.filter fun b => b.card = 3 ∧ v ∈ b).card) = R := by
      ext v; simp only [R0, R1, mem_union, mem_filter]
      exact ⟨fun h => by rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h,
        fun h => by by_cases h0 : (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0; exact Or.inl (Or.inl ⟨h, h0⟩)
                    by_cases h1 : (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 1; exact Or.inl (Or.inr ⟨h, h1⟩)
                    exact Or.inr ⟨h, by omega⟩⟩
    have hc := congrArg Finset.card hun
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd02, hd12⟩), card_union_of_disjoint hd01, hR_card_eq] at hc
    clear * - hc; omega
  have hav_eq' : av.card = 7 - (if W0 == 1 && is_s1 then 0 else 1) - d3v - debv := by
    clear * - hav_card hd4v_eq; omega
  have hrem_b_eq' : remN L N_base v_i = ((if (if W0 == 1 && is_s1 then 0 else 1) == 0 then 12 else 9) - 2 * d3v) - debv := by
    clear * - hrem_base_vi hd2v_eq'; omega
  have hq_e' : q = (7 - (if W0 == 1 && is_s1 then 0 else 1) - d3v - debv) - s := by
    clear * - hav_eq' hq_add_s; omega
  have hrows := rowsOf_all_hold W0 is_s1 W1 d3v debv r0 r1 u0c u0q s modeA modeB
    T.card t0 t1 t2 t3 sum_d3_P d3_u0 E_bad.card sum_deb_r0 eb_d3_sum
    (remN L N v_i) Q_6.card Q_cov6.card Q_oth6.card q_r1_cov q_r1_oth
    sc4 sc3 sk4 sk3 spr sdpc_p sdpc_b smc smo seb su0h min_cov eb_qcov
    hW0_le1' h3W0_W1 hW1_pos_0
    (by clear * - hd2v_eq' hrem_base_vi; omega)
    (by clear * - hd4v_eq h12_vi
        have h01 : d4v = 0 ∨ d4v = 1 := by rw [hd4v_eq]; split_ifs <;> omega
        rw [← hd4v_eq]
        rcases h01 with h0 | h1
        · simp [h0] at h12_vi ⊢; omega
        · simp [h1] at h12_vi ⊢; omega)
    (by have hd01 : Disjoint R0 R1 := Finset.disjoint_left.mpr fun v h0 h1 => by have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
        have hle : r0 + r1 ≤ R.card := by rw [← card_union_of_disjoint hd01]; exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
        rw [hR_card_eq] at hle; exact hle)
    hCr_pos (by clear * - hav_card hd4v_eq hq_add_s; omega) (by clear * - ; dsimp only [u0q]; split_ifs <;> omega)
    (by clear * - ; dsimp only [u0q]; split_ifs <;> simp_all)
    -- Block 1
    hn3_lo hn3_hi ht_sum hd3_sum ht01 hS_glob
    -- Block 2: r_8_13
    (fun hW01 hisf => by
      have hisf' : (!decide (v_i = s1)) = true := by dsimp only [is_s1] at hisf; simp [hisf]
      have hA := hA_glob ⟨hW01, hisf'⟩
      have hcnt_eq : ((if W0 == 1 && ((is_s1 && d3v == 0) || (!is_s1 && u0c == 0)) then 1 else 0) +
          ((r0 + (if W0 == 0 && is_s1 && d3v == 0 then 1 else 0)) -
            (if (6 - 3 * W0 - W1) == 0 then 0 else if (6 - 3 * W0 - W1) ≤ 2 then 1 else 3))) =
          ((if W0 == 1 && ((is_s1 && d3v == 0) || (!is_s1 && u0c == 0)) then 1 else 0) +
          ((r0 + (if W0 = 0 ∧ is_s1 = true ∧ d3v = 0 then 1 else 0)) -
            (if 6 - 3 * W0 - W1 = 0 then 0 else if 6 - 3 * W0 - W1 ≤ 2 then 1 else 3))) := by
        clear * -; congr 1; congr 1; · congr 1; split_ifs <;> simp_all
        · split_ifs <;> simp_all
      refine ⟨hA.1, hA.2.1, ?_, ?_, hA.2.2.2.2, ?_⟩
      · rw [← hr2_eq']; exact hA.2.2.1
      · rw [← hr2_eq', hcnt_eq]; exact hA.2.2.2.1
      · rw [← hr2_eq']
        have hp := hp_pos_glob
        rw [if_pos ⟨hW01, hisf'⟩] at hp; exact hp)
    (fun hist => by
      have hB := hB_glob hist
      have hcnt_eq : ((if W0 == 1 && ((is_s1 && d3v == 0) || (!is_s1 && u0c == 0)) then 1 else 0) +
          ((r0 + (if W0 == 0 && is_s1 && d3v == 0 then 1 else 0)) -
            (if (6 - 3 * W0 - W1) == 0 then 0 else if (6 - 3 * W0 - W1) ≤ 2 then 1 else 3))) =
          ((if W0 == 1 && ((is_s1 && d3v == 0) || (!is_s1 && u0c == 0)) then 1 else 0) +
          ((r0 + (if W0 = 0 ∧ is_s1 = true ∧ d3v = 0 then 1 else 0)) -
            (if 6 - 3 * W0 - W1 = 0 then 0 else if 6 - 3 * W0 - W1 ≤ 2 then 1 else 3))) := by
        clear * -; congr 1; congr 1; · congr 1; split_ifs <;> simp_all
        · split_ifs <;> simp_all
      refine ⟨hB.1, ?_, ?_, hB.2.2.2, ?_⟩
      · rw [← hr2_eq']; exact hB.2.1
      · rw [← hr2_eq', hcnt_eq]; exact hB.2.2.1
      · rw [← hr2_eq']
        have hp := hp_pos_glob
        have hist' : decide (v_i = s1) = true := hist
        rw [if_neg (by simp [hist']), if_pos hist'] at hp; exact hp)
    (fun hW00 hisf => by
      have hisf' : (!decide (v_i = s1)) = true := by dsimp only [is_s1] at hisf; simp [hisf]
      have hC := hC_glob ⟨hW00, hisf'⟩
      have hcnt_eq : ((if W0 == 1 && ((is_s1 && d3v == 0) || (!is_s1 && u0c == 0)) then 1 else 0) +
          ((r0 + (if W0 == 0 && is_s1 && d3v == 0 then 1 else 0)) -
            (if (6 - 3 * W0 - W1) == 0 then 0 else if (6 - 3 * W0 - W1) ≤ 2 then 1 else 3))) =
          ((if W0 == 1 && ((is_s1 && d3v == 0) || (!is_s1 && u0c == 0)) then 1 else 0) +
          ((r0 + (if W0 = 0 ∧ is_s1 = true ∧ d3v = 0 then 1 else 0)) -
            (if 6 - 3 * W0 - W1 = 0 then 0 else if 6 - 3 * W0 - W1 ≤ 2 then 1 else 3))) := by
        clear * -; congr 1; congr 1; · congr 1; split_ifs <;> simp_all
        · split_ifs <;> simp_all
      refine ⟨hC.1, ?_, ?_, ?_⟩
      · rw [← hr2_eq']; exact hC.2.1
      · rw [← hr2_eq', hcnt_eq]; exact hC.2.2
      · rw [← hr2_eq']
        have hp := hp_pos_glob
        have hisf0 : decide (v_i = s1) = false := hisf
        rw [if_neg (fun h => by have : W0 = 1 := h.1; omega), if_neg (by simp [hisf0])] at hp; exact hp)
    -- Block 3: E_bad
    (by dsimp only [E_bad]; rw [hNb_eq, ← hr0_ch2, ← hmsh_eq]; exact heb_cnt.1)
    (card_le_card (filter_subset _ _))
    (by dsimp only [E_bad]; rw [hNb_eq, ← hr0_ch2]; exact heb_cnt.2.1)
    (by dsimp only [E_bad, sum_deb_r0]; simp only [hNb_eq]; rw [← hr0_ch2, ← hmsh_eq]; exact heb_cnt.2.2.1)
    (by dsimp only [E_bad, sum_deb_r0]; simp only [hNb_eq]; exact heb_cnt.2.2.2.1)
    (by dsimp only [E_bad, sum_deb_r0]; simp only [hNb_eq]; rw [← hr0_ch2, ← hmsh_eq]; exact heb_cnt.2.2.2.2.1)
    (by dsimp only [E_bad, sum_deb_r0]; simp only [hNb_eq]; exact heb_cnt.2.2.2.2.2.1)
    (by dsimp only [E_bad, sum_deb_r0]; simp only [hNb_eq]; exact heb_cnt.2.2.2.2.2.2.1)
    (fun h => by
      have hz := hdebv_zero_if' h
      have hle : eb_d3_sum ≤ debv := card_le_card (filter_subset _ _); clear * - hz hle; omega)
    (fun hf => by
      have hisf : is_s1 = false := (Bool.or_eq_false_iff.mp hf).1
      have hd0 : d3v = 0 := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at hf; clear * - hf; omega
      have hne : v_i ≠ s1 := fun heq => by simp [is_s1, heq] at hisf
      have hvR0 : v_i ∈ R0 := mem_filter.mpr ⟨(mem_insert.mp hvi_mem).elim (fun h => absurd h hne) id, hd0⟩
      have h9 := heb_cnt.2.2.2.2.2.2.2.2.1 v_i hvR0
      dsimp only [eb_d3_sum, debv, E_bad]; simp only [hNb_eq]
      exact ⟨h9.2.2.1, h9.2.2.2.1, h9.2.2.2.2⟩)
    -- Block 4: remv, Q_6
    hrem_ge7
    (by clear * - hrem_add_q hrem_b_eq' hq_e'; omega)
    hq6.1
    (by have hq : Q_cov6.card ≤ q := hq6.2.1; clear * - hq hq_e'; omega)
    (fun hW01 hist => hq6.2.2.2.2.2.2.2.2.2.2.2.1 ⟨hW01, hist⟩)
    (fun hnot11 => by
      have hq := hq6.2.2.2.2.2.2.2.2.2.2.2.2 hnot11
      have hqr1_eb : E_bad.card + r0 * (q_r1_cov + q_r1_oth) ≤ ch2 r0 + r0 * (r1 - (if !is_s1 && d3v == 1 then 1 else 0)) := by
        let S1 : Finset (Fin 13) := (Q_6 ∩ R1) ∪ (if !is_s1 && d3v == 1 then {v_i} else ∅)
        have hS1_sub : S1 ⊆ R1 := union_subset inter_subset_right (by
          split_ifs with h
          · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
            have hne : v_i ≠ s1 := fun heq => by simp [is_s1, heq] at h
            exact singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_insert.mp hvi_mem).elim (fun heq => absurd heq hne) id, h.2⟩)
          · exact empty_subset _)
        have hS1_deg0 : ∀ y ∈ S1, ((Finset.univ.biUnion N_base).filter fun e => y ∈ e).card = 0 := fun y hy => by
          rcases mem_union.mp hy with h | h
          · exact hq6.2.2.2.2.2.2.2.2.2.2.1 y h
          · split_ifs at h with hv1
            · rw [mem_singleton.mp h]
              simp only [Bool.and_eq_true, beq_iff_eq] at hv1
              exact hdebv_zero_if' (by simp [hv1.2])
            · exact absurd h (notMem_empty _)
        have h8 := heb_cnt.2.2.2.2.2.2.2.1 S1 hS1_sub (fun y hy => by rw [← hNb_eq]; exact hS1_deg0 y hy)
        have hS1_card : S1.card = q_r1_cov + q_r1_oth + (if !is_s1 && d3v == 1 then 1 else 0) := by
          have hd_vi : Disjoint (Q_6 ∩ R1) (if !is_s1 && d3v == 1 then {v_i} else ∅) := by
            split_ifs
            · exact Finset.disjoint_singleton_right.mpr fun h => hvi_notQ (mem_filter.mp (mem_inter.mp h).1).1
            · exact disjoint_empty_right _
          rw [card_union_of_disjoint hd_vi]
          have hd_co : Disjoint (Q_cov6 ∩ R1) (Q_oth6 ∩ R1) := Finset.disjoint_left.mpr fun x h1 h2 =>
            (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_inter.mp (mem_inter.mp h1).1).2
          have hu_co : (Q_cov6 ∩ R1) ∪ (Q_oth6 ∩ R1) = Q_6 ∩ R1 := by
            ext x; simp only [Q_cov6, Q_oth6, mem_union, mem_inter, mem_sdiff]
            exact ⟨fun h => h.elim (fun a => ⟨a.1.1, a.2⟩) (fun a => ⟨a.1.1, a.2⟩),
              fun ⟨h1, h2⟩ => by by_cases hA : x ∈ A_cov; exact Or.inl ⟨⟨h1, hA⟩, h2⟩; exact Or.inr ⟨⟨h1, hA⟩, h2⟩⟩
          rw [← hu_co, card_union_of_disjoint hd_co]
          dsimp only [q_r1_cov, q_r1_oth]; split_ifs <;> simp
        have hle_r1 : (if !is_s1 && d3v == 1 then 1 else 0) ≤ r1 := by
          split_ifs with h
          · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
            have hne : v_i ≠ s1 := fun heq => by simp [is_s1, heq] at h
            exact card_pos.mpr ⟨v_i, mem_filter.mpr ⟨(mem_insert.mp hvi_mem).elim (fun heq => absurd heq hne) id, h.2⟩⟩
          · exact Nat.zero_le _
        have hmul_sub : r0 * (r1 - (if !is_s1 && d3v == 1 then 1 else 0)) + r0 * (if !is_s1 && d3v == 1 then 1 else 0) = r0 * r1 := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hle_r1]
        rw [hS1_card, hr0_ch2] at h8
        have h8' : E_bad.card + r0 * (q_r1_cov + q_r1_oth) + r0 * (if !is_s1 && d3v == 1 then 1 else 0) ≤ ch2 r0 + r0 * r1 := by
          dsimp only [E_bad]; rw [hNb_eq]; convert h8 using 1; ring
        clear * - h8' hmul_sub; omega
      have h_lb : (if W0 == 1 && !is_s1 && u0c ≤ 1 then 1 else u0q) = (if W0 = 1 ∧ !is_s1 ∧ u0c ≤ 1 then 1 else u0q) :=
        if_congr (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]) rfl rfl
      have h_ub : (if W0 == 1 && !is_s1 && u0c ≤ 2 then 1 else 0) = (if W0 = 1 ∧ !is_s1 ∧ u0c ≤ 2 then 1 else 0) :=
        if_congr (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]) rfl rfl
      have h_nd : (if ((if W0 == 1 && !is_s1 && u0c ≤ 2 then 1 else 0) == 1) then
            6 - 2 * u0c - (if (W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1) && modeB == 0 then 1 else 0) else 0) =
          (if (if W0 = 1 ∧ !is_s1 ∧ u0c ≤ 2 then 1 else 0) = 1 then
            6 - 2 * u0c - (if (W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1) && modeB == 0 then 1 else 0) else 0) := by
        rw [h_ub]; exact if_congr (by simp only [beq_iff_eq]) rfl rfl
      have h_deg : (if ((if W0 == 1 && !is_s1 && u0c ≤ 2 then 1 else 0) == 1) then
            u0c - (if (W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1) && modeB == 1 then 1 else 0) else 0) =
          (if (if W0 = 1 ∧ !is_s1 ∧ u0c ≤ 2 then 1 else 0) = 1 then
            u0c - (if (W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1) && modeB == 1 then 1 else 0) else 0) := by
        rw [h_ub]; exact if_congr (by simp only [beq_iff_eq]) rfl rfl
      have h_cc : (if u0q == 1 then min s ((if ((if W0 == 1 && !is_s1 && u0c ≤ 2 then 1 else 0) == 1) then
            6 - 2 * u0c - (if (W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1) && modeB == 0 then 1 else 0) else 0) - 1) else 0) =
          (if u0q = 1 then min s ((if (if W0 = 1 ∧ !is_s1 ∧ u0c ≤ 2 then 1 else 0) = 1 then
            6 - 2 * u0c - (if (W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1) && modeB == 0 then 1 else 0) else 0) - 1) else 0) := by
        rw [h_nd]; exact if_congr (by simp only [beq_iff_eq]) rfl rfl
      have h_co : (if ((if W0 == 1 && !is_s1 && u0c ≤ 2 then 1 else 0) == 1 && u0q == 0) then min s
            (if ((if W0 == 1 && !is_s1 && u0c ≤ 2 then 1 else 0) == 1) then
              6 - 2 * u0c - (if (W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1) && modeB == 0 then 1 else 0) else 0) else 0) =
          (if (if W0 = 1 ∧ !is_s1 ∧ u0c ≤ 2 then 1 else 0) = 1 ∧ u0q = 0 then min s
            (if (if W0 = 1 ∧ !is_s1 ∧ u0c ≤ 2 then 1 else 0) = 1 then
              6 - 2 * u0c - (if (W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1) && modeB == 0 then 1 else 0) else 0) else 0) := by
        rw [h_nd, h_ub]; exact if_congr (by simp only [Bool.and_eq_true, beq_iff_eq]) rfl rfl
      have h_mc : (if u0q == 1 then s - (if ((if W0 == 1 && !is_s1 && u0c ≤ 2 then 1 else 0) == 1) then
            u0c - (if (W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1) && modeB == 1 then 1 else 0) else 0) else 0) =
          (if u0q = 1 then s - (if (if W0 = 1 ∧ !is_s1 ∧ u0c ≤ 2 then 1 else 0) = 1 then
            u0c - (if (W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1) && modeB == 1 then 1 else 0) else 0) else 0) := by
        rw [h_deg]; exact if_congr (by simp only [beq_iff_eq]) rfl rfl
      refine ⟨hq.1, ?_, ?_, hq.2.2.2.1, ?_, hq.2.2.2.2.2.1, ?_, hqr1_eb, ?_, ?_, ?_, hq.2.2.2.2.2.2.2.2.2.2.1, ?_,
        hq.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2⟩
      · have := hq.2.1; rw [hR_card_eq] at this; exact this
      · rw [h_lb]; exact hq.2.2.1
      · rw [h_lb]; exact hq.2.2.2.2.1
      · rw [h_ub]; exact hq.2.2.2.2.2.2.1
      · rw [← hrem_b_eq', h_cc]; exact hq.2.2.2.2.2.2.2.1
      · rw [← hrem_b_eq', h_co]
        have hq39 := hq.2.2.2.2.2.2.2.2.1
        by_cases his : is_s1 = true
        · rw [if_pos his] at hq39 ⊢; exact hq39
        · rw [if_neg his] at hq39 ⊢
          by_cases h11' : (W0 == 1 && u0c ≤ 1) = true
          · rw [if_pos h11']; rw [if_pos (by clear * - h11'; simp_all)] at hq39; exact hq39
          · rw [if_neg h11']; rw [if_neg (by clear * - h11'; simp_all)] at hq39; exact hq39
      · intro hle4; rw [h_cc, h_co]; exact hq.2.2.2.2.2.2.2.2.2.1 hle4
      · dsimp only [min_cov]; rw [if_neg hnot11, h_mc])
    (fun hs2 => by
      by_cases h11 : W0 = 1 ∧ is_s1 = true
      · exact (hq6.2.2.2.2.2.2.2.2.2.2.2.1 h11).2.1
      · exact (hq6.2.2.2.2.2.2.2.2.2.2.2.2 h11).2.2.2.2.2.2.2.2.2.2.2.1 hs2)
    -- Block 5: modeB = 4
    (fun hB hm4 => by
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hB
      have hne : v_i ≠ s1 := fun heq => by simp [is_s1, heq] at hB
      have h4 := hlemB_4 hB.1.1.1 hne hB.1.2 hB.2 hm4
      rw [hR_card_eq] at h4; exact ⟨h4.1, h4.2.1, h4.2.2.1⟩)
    -- Block 6: rows 47..69
    (by rw [← hd4v_eq]; exact hsum.1)
    hsum.2.1 hsum.2.2.1
    (by have h50 : sc4 + sc3 + q + debv + d4v + d3v +
          (if (d4v == 0 && d3v == 1 && modeA == 0) ||
              (W0 == 1 && !is_s1 && d3v == 0 && u0c ≤ 1 && modeB == 3) then 1 else 0) ≤ 6 + T.card := hsum.2.2.2.1
        rw [hd4v_eq] at h50; clear * - h50 hq_e'; omega)
    hdpc_tot hsum.2.2.2.2.1
    hq6.2.2.2.2.1 hq6.2.2.2.2.2.1 hq6.2.2.2.2.2.2.1 hq6.2.2.2.2.2.2.2.1
    hq6.2.2.2.2.2.2.2.2.1 hq6.2.2.2.2.2.2.2.2.2.1
    hsum.2.2.2.2.2.1
    (by have := hsum.2.2.2.2.2.2.1; rw [hR_card_eq] at this; exact this)
    hsum.2.2.2.2.2.2.2.1
    (fun h => by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      exact hsum.2.2.2.2.2.2.2.2.1 h)
    (fun hd => by
      have hdb := hsum.2.2.2.2.2.2.2.2.2.1 hd
      refine ⟨hdb.1, hdb.2.1, hdb.2.2.1, hdb.2.2.2.1, fun hB => ?_⟩
      obtain ⟨hB1, hB2⟩ := (Bool.and_eq_true _ _).mp hB
      exact hdb.2.2.2.2 hB1 (beq_iff_eq.mp hB2))
    hsum.2.2.2.2.2.2.2.2.2.2.1
    -- Block 7: rows 70..73
    hsum.2.2.2.2.2.2.2.2.2.2.2.1
    (by have h71 := hsum.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [← hq_e']; exact h71)
    (by have h72 := hsum.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [hR_card_eq] at h72; exact h72)
    (by have h73 := hsum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [← hq_e', ← hR_card_eq]; exact h73)
    (fun hB hm2 hu1 => (hsum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hB hm2 hu1).1)
    -- Block 8: rows 74..85
    hsum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hsum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by have h76 : sk4 + sk3 ≤ s * N2pp.card := hsum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [hN2pp_card, hrem_b_eq'] at h76; exact h76)
    (by rw [← hd4v_eq]; exact hpair.1)
    (by rw [← hd4v_eq]; exact hpair.2.1)
    (by have h79 : 4 * sc4 + 3 * sc3 ≤ sk4 + sk3 + su0h + s * (12 - N2p.card) :=
          hsum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [hN2p_card, hrem_b_eq'] at h79; exact h79)
    (fun hd4_1 => h80_83 (hd4v_eq.trans hd4_1))
    (fun hA hmA1 => hsum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by change (d4v == 0 && d3v == 1) = true; rw [hd4v_eq]; exact hA) hmA1)
    -- Block 9: rows 86..99
    hsum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (fun ht => by
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ht
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hW01, hisf⟩, hd30⟩, hdeb0⟩, hr01⟩, hr10⟩, hu0c0⟩, hu0q1⟩, hs4⟩ := ht
      have hne : v_i ≠ s1 := fun heq => by simp [is_s1, heq] at hisf
      have hEb0 : E_bad.card = 0 := by
        have hle : E_bad.card ≤ r0.choose 2 + r0 * r1 := by dsimp only [E_bad]; rw [hNb_eq]; exact heb_cnt.2.1
        rw [hr01, hr10] at hle; exact Nat.eq_zero_of_le_zero hle
      have hQ61 : Q_6.card = 1 := by
        have hnot11 : ¬ (W0 = 1 ∧ is_s1 = true) := fun ⟨_, h⟩ => by simp [hisf] at h
        have hq := hq6.2.2.2.2.2.2.2.2.2.2.2.2 hnot11
        have hqr0 : q_r1_cov + q_r1_oth = 0 := by
          have h : q_r1_cov + q_r1_oth ≤ r1 - (if !is_s1 && d3v == 1 then 1 else 0) := hq.2.2.2.2.2.1
          rw [hr10] at h; clear * - h; omega
        have hle1 : Q_6.card ≤ 1 := by
          have h : Q_6.card ≤ (if W0 = 1 ∧ !is_s1 ∧ u0c ≤ 2 then 1 else 0) +
              (r0 - (if !is_s1 && d3v == 0 then 1 else 0)) + q_r1_cov + q_r1_oth := hq.2.2.2.2.2.2.1
          rw [hW01, hisf, hu0c0, hr01, hd30] at h; clear * - h hqr0; simp at h; omega
        have hge1 : 1 ≤ Q_6.card := by
          have h1 : u0q ≤ Q_cov6.card := hq.1
          have h2 : Q_6.card = Q_cov6.card + Q_oth6.card := hq6.1
          clear * - h1 h2 hu0q1; omega
        clear * - hle1 hge1; omega
      have hq2 : q = 2 := by
        have hd4_1 : d4v = 1 := by simp [hd4v_eq, hisf]
        clear * - hav_card hq_add_s hd4_1 hd30 hdeb0 hs4; omega
      have hrem7 : remN L N v_i = 7 := by
        have hd4_1 : d4v = 1 := by simp [hd4v_eq, hisf]
        clear * - hrem_ge7 hrem_add_q hrem_base_vi h12_vi hd4_1 hd30 hdeb0 hq2; omega
      have hisf' : (!decide (v_i = s1)) = true := by dsimp only [is_s1] at hisf; simp [hisf]
      exact hsum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hW01 hisf' hd30 hdeb0 hu0c0 hu0q1 hs4 hEb0 hQ61 hrem7 hq2)
    (by
      have hNpp_eq : N2pp.card = (((if (if W0 == 1 && is_s1 then 0 else 1) == 0 then 12 else 9) - 2 * d3v) - debv) - (if drop_u0 then 1 else 0) := by
        rw [hN2pp_card, hrem_b_eq']
      have hd3u0_eq : drop_u0 = true → (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card = d3_u0 := fun hd => by
        simp only [drop_u0, Bool.and_eq_true, beq_iff_eq] at hd
        dsimp only [d3_u0]; rw [if_pos ⟨hd.1.1, hd.1.2⟩]
      have hdu0 : (if drop_u0 then d3_u0 - su0h else 0) =
          (if drop_u0 then (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card - su0h else 0) := by
        by_cases hd : drop_u0 = true
        · rw [if_pos hd, if_pos hd, hd3u0_eq hd]
        · rw [if_neg hd, if_neg hd]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← hNpp_eq]; exact hpair.2.2.2.1
      · rw [← hNpp_eq, ← hd4v_eq]; exact hpair.2.2.2.2.1
      · rw [← hNpp_eq, ← hd4v_eq, hdu0]; exact hpair.2.2.2.2.2.1
      · rw [← hNpp_eq, ← hd4v_eq, hdu0]; exact hpair.2.2.2.2.2.2)
  -- 13. Dispatch on (W0, is_s1) to refute_group_{0T,0F,1T,1F}!
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hW0_le1' with hW0 | hW0
  · cases his : is_s1
    · rw [hW0, his] at hvalid hrows; exact refute_group_0F W1 d3v debv r0 r1 u0c u0q s modeA modeB hvalid _ hrows
    · rw [hW0, his] at hvalid hrows; exact refute_group_0T W1 d3v debv r0 r1 u0c u0q s modeA modeB hvalid _ hrows
  · cases his : is_s1
    · rw [hW0, his] at hvalid hrows; exact refute_group_1F W1 d3v debv r0 r1 u0c u0q s modeA modeB hvalid _ hrows
    · rw [hW0, his] at hvalid hrows; exact refute_group_1T W1 d3v debv r0 r1 u0c u0q s modeA modeB hvalid _ hrows

set_option maxHeartbeats 800000 in
/-- Top-level closure for `n = 13, n_4 = 6, no 3×4 disj, |W_0| ≠ 2, ∃ proper 7-coloring of L_3`. -/
lemma close_n4_6_W0_le1_k7 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hL3_lo : 8 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hL3_hi : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (hW0_ne2 : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card ≠ 2)
    (hc7 : ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    False := by
  let W0_set := Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0
  let W1_set := Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1
  -- 1. Magic bound gives 3 * W0 + W1 ≤ 6, hence W0 ≤ 1 (since W0 ≠ 2)!
  have h3W0_W1 : 3 * W0_set.card + W1_set.card ≤ 6 := by
    have hm := magic_w0_w1_bound L hsize hlin hcov hb4
    rw [hn4] at hm
    have hW0_eq : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = W0_set.card := rfl
    have hW1_eq : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card = W1_set.card := rfl
    rw [hW0_eq, hW1_eq] at hm
    omega
  have hW0_ne2' : W0_set.card ≠ 2 := hW0_ne2
  have hW0_le1 : W0_set.card ≤ 1 := by omega
  -- 2. Pick min sum-of-squares 7-coloring c3!
  obtain ⟨c3, hc3, hc3_min⟩ := exists_min_sum_sq_col7 L hc7
  -- 3. Case W0 = 0 ∧ W1 = 0: every vertex has d4 ≥ 2, hence d2 ≤ 6 -> extremal_close_k7_ebad with N0 = ∅!
  by_cases hP_empty : W0_set.card = 0 ∧ W1_set.card = 0
  · refine extremal_close_k7_ebad L hsize hlin hcov hb4 hMcore c3 hc3 (0 : Fin 13) ?_ (fun _ => ∅)
      (fun _ => empty_subset _) (fun _ _ h => absurd h (notMem_empty _))
      (fun _ _ h => absurd h (notMem_empty _)) (fun _ _ _ => disjoint_empty_left _) ?_ ?_
    · intro v _; by_contra hlt
      have hd0 : (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0 := by
        by_contra hne0; exact hlt (by rw [Finset.filter_congr_decidable _ _ _]; exact Nat.pos_of_ne_zero hne0)
      have : 0 < W0_set.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hd0⟩⟩; omega
    · intro v
      have h12 : (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
          3 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card +
          2 * (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 12 := by
        convert deg_eq_12_std L hsize hlin hcov hb4 v
      have hd2 : 2 ≤ (L.filter fun b => b.card = 4 ∧ v ∈ b).card := by
        by_contra hlt
        rcases (by omega : (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0 ∨ (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1) with h0 | h1
        · have : 0 < W0_set.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h0⟩⟩; omega
        · have : 0 < W1_set.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h1⟩⟩; omega
      refine (card_le_card sdiff_subset).trans ?_
      have h2 : (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 6 := by omega
      convert h2
    · intro e he _ hall1 _ _
      obtain ⟨u, hu⟩ := card_pos.mp (by have := (mem_filter.mp he).2; omega : 0 < e.card)
      have : 0 < W1_set.card := card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ u, hall1 u hu⟩⟩; omega
  -- 4. Otherwise W0 + W1 ≥ 1: pick s1 and R so insert s1 R = W0_set ∪ W1_set!
  have hs1R_ex : ∃ (s1 : Fin 13) (R : Finset (Fin 13)),
      s1 ∉ R ∧
      insert s1 R = W0_set ∪ W1_set ∧
      (W0_set.card = 1 → (L.filter fun b => b.card = 4 ∧ s1 ∈ b).card = 0 ∧ R = W1_set) ∧
      (W0_set.card = 0 → (L.filter fun b => b.card = 4 ∧ s1 ∈ b).card = 1 ∧
        ∀ v ∈ R, (L.filter fun b => b.card = 3 ∧ s1 ∈ b).card ≤ (L.filter fun b => b.card = 3 ∧ v ∈ b).card) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hW0_le1 with hW0 | hW0
    · have hW1_pos : W1_set.Nonempty := card_pos.mp (by omega)
      have hex := Finset.exists_min_image W1_set (fun v : Fin 13 => (L.filter fun b => b.card = 3 ∧ v ∈ b).card) hW1_pos
      rcases hex with ⟨s1, hs1_in, hs1_min⟩
      refine ⟨s1, W1_set.erase s1, notMem_erase s1 W1_set, ?_, fun h => by omega,
        fun _ => ⟨(mem_filter.mp hs1_in).2, fun v hv => hs1_min v (mem_erase.mp hv).2⟩⟩
      rw [insert_erase hs1_in, card_eq_zero.mp hW0, empty_union]
    · obtain ⟨s1, hs1_eq⟩ := card_eq_one.mp hW0
      have hs1_in : s1 ∈ W0_set := hs1_eq ▸ mem_singleton_self s1
      have hs1_d4 : (L.filter fun b => b.card = 4 ∧ s1 ∈ b).card = 0 := (mem_filter.mp hs1_in).2
      have hs1_notW1 : s1 ∉ W1_set := fun h => by have := (mem_filter.mp h).2; omega
      refine ⟨s1, W1_set, hs1_notW1, by rw [hs1_eq, singleton_union], fun _ => ⟨hs1_d4, rfl⟩, fun h => by omega⟩
  obtain ⟨s1, R, hs1_notR, hP_eq, hW0_1_spec, hW0_0_spec⟩ := hs1R_ex
  have hdisj_W : Disjoint W0_set W1_set := Finset.disjoint_left.mpr fun v h0 h1 => by
    have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  have hP_card : 1 + R.card = W0_set.card + W1_set.card := by
    have h1 := congrArg Finset.card hP_eq
    rw [card_insert_of_notMem hs1_notR, card_union_of_disjoint hdisj_W] at h1; omega
  have hR_W1 : ∀ v ∈ R, (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1 := fun v hv => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hW0_le1 with hW0 | hW0
    · rcases mem_union.mp (hP_eq ▸ mem_insert_of_mem hv) with h0 | h1
      · exfalso; have : 0 < W0_set.card := card_pos.mpr ⟨v, h0⟩; omega
      · exact (mem_filter.mp h1).2
    · have hv1 : v ∈ W1_set := by rw [← (hW0_1_spec hW0).2]; exact hv
      exact (mem_filter.mp hv1).2
  have hR_le5 : R.card ≤ 5 := by omega
  have hR5_W1 : R.card = 5 → 6 ≤ W1_set.card := fun h5 => by omega
  -- 5. Build N_base coloring E_bad!
  obtain ⟨N_base, hNb_sub, hNb_match, hNb_disjB, hNb_pdisj, hNb_eq⟩ :=
    exists_ebad_coloring L hsize hlin hcov hb4 hn4 c3 hc3 R hR_W1 hR_le5 hR5_W1
  -- 6. Define P_act and prove ∃ N, ValidOn L c3 N_base P_act N!
  let P_act := Finset.univ.filter fun v : Fin 13 => 7 ≤ remN L N_base v
  have hPact_sub : P_act ⊆ insert s1 R := fun v hv => by
    rw [hP_eq]; by_contra hnot
    have h12 : (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
        3 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card +
        2 * (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 12 := by
      convert deg_eq_12_std L hsize hlin hcov hb4 v
    have hd4_ge2 : 2 ≤ (L.filter fun b => b.card = 4 ∧ v ∈ b).card := by
      by_contra hlt
      rcases (by omega : (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0 ∨ (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1) with h0 | h1
      · exact hnot (mem_union_left _ (mem_filter.mpr ⟨mem_univ v, h0⟩))
      · exact hnot (mem_union_right _ (mem_filter.mpr ⟨mem_univ v, h1⟩))
    have hle : remN L N_base v ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card := card_le_card sdiff_subset
    have h7 := (mem_filter.mp hv).2; omega
  have hV_empty : ValidOn L c3 N_base ∅ N_base :=
    ⟨hNb_sub, hNb_match, hNb_disjB, hNb_pdisj, fun _ => Subset.rfl, fun _ h => absurd h (notMem_empty _)⟩
  -- Helper: single-step extension of ValidOn from Q to insert v_i Q!
  have hstep_valid : ∀ (Q : Finset (Fin 13)) (v_i : Fin 13),
      v_i ∈ insert s1 R → v_i ∉ Q →
      (∀ x ∈ Q, 7 ≤ remN L N_base x) →
      (∀ x ∈ Q, (W0_set.card = 1 ∧ v_i ≠ s1 ∧ x = s1) ∨ x ∈ R) →
      (W0_set.card = 1 → v_i = s1 → Q = ∅) →
      (W0_set.card = 1 → v_i ≠ s1 → 7 ≤ remN L N_base s1 → s1 ∈ Q) →
      (v_i ≠ s1 → ∀ x ∈ Q ∩ R, remN L N_base x ≤ remN L N_base v_i) →
      (∃ N, ValidOn L c3 N_base Q N) →
      ∃ N, ValidOn L c3 N_base (insert v_i Q) N := by
    intro Q v_i hvi_mem hvi_notQ hQ_Pact hQ_mem hQ_W1 hQ_u0 hQ_ord hex
    obtain ⟨N, hV, hmin⟩ := exists_min_score_valid L c3 N_base Q v_i hex
    by_cases hrem7 : 7 ≤ remN L N v_i
    · exact False.elim (refute_at_vi L c3 s1 R N_base Q v_i N
        hsize hlin hcov hb4 hn4 hno3 hL3_lo hL3_hi hW0_le1 hc3 hc3_min
        hs1_notR hP_eq hW0_1_spec hW0_0_spec hNb_sub hNb_match hNb_disjB hNb_pdisj hNb_eq
        hvi_mem hvi_notQ hQ_Pact hQ_mem hQ_W1 hQ_u0 hQ_ord hV hmin hrem7)
    · refine ⟨N, hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, fun x hx => ?_⟩
      rcases mem_insert.mp hx with rfl | hxQ
      · change remN L N x ≤ 6; omega
      · exact hV.2.2.2.2.2 x hxQ
  -- Helper: Finset induction through R ∩ P_act in nondecreasing order of remN L N_base!
  have hind_R : ∀ (Q0 : Finset (Fin 13)),
      (∀ x ∈ Q0, x = s1 ∧ W0_set.card = 1 ∧ 7 ≤ remN L N_base s1) →
      (W0_set.card = 1 → 7 ≤ remN L N_base s1 → s1 ∈ Q0) →
      (∃ N, ValidOn L c3 N_base Q0 N) →
      ∀ k ≤ (R ∩ P_act).card,
        ∃ S ⊆ R ∩ P_act, S.card = k ∧
          (∀ x ∈ S, ∀ y ∈ (R ∩ P_act) \ S, remN L N_base x ≤ remN L N_base y) ∧
          ∃ N, ValidOn L c3 N_base (Q0 ∪ S) N := by
    intro Q0 hQ0_sub hQ0_u0 hQ0_ex k
    induction k with
    | zero =>
      intro _
      exact ⟨∅, empty_subset _, card_empty, fun _ h => absurd h (notMem_empty _), by simpa using hQ0_ex⟩
    | succ k ih =>
      intro hk
      obtain ⟨S, hS_sub, hS_card, hS_ord, hS_ex⟩ := ih (by omega)
      have hdiff_ne : ((R ∩ P_act) \ S).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset hS_sub]; omega
      obtain ⟨v_i, hvi_diff, hvi_min⟩ := Finset.exists_min_image ((R ∩ P_act) \ S) (remN L N_base) hdiff_ne
      obtain ⟨hvi_RP, hvi_notS⟩ := mem_sdiff.mp hvi_diff
      obtain ⟨hvi_R, _⟩ := mem_inter.mp hvi_RP
      have hvi_ne_s1 : v_i ≠ s1 := fun h => hs1_notR (h ▸ hvi_R)
      have hvi_notQ : v_i ∉ Q0 ∪ S := fun h => by
        rcases mem_union.mp h with h0 | hS
        · exact hvi_ne_s1 (hQ0_sub v_i h0).1
        · exact hvi_notS hS
      have hnext := hstep_valid (Q0 ∪ S) v_i (mem_insert_of_mem hvi_R) hvi_notQ
        (fun x hx => by
          rcases mem_union.mp hx with h0 | hS
          · exact (hQ0_sub x h0).1 ▸ (hQ0_sub x h0).2.2
          · exact (mem_filter.mp (mem_inter.mp (hS_sub hS)).2).2)
        (fun x hx => by
          rcases mem_union.mp hx with h0 | hS
          · exact Or.inl ⟨(hQ0_sub x h0).2.1, hvi_ne_s1, (hQ0_sub x h0).1⟩
          · exact Or.inr (mem_inter.mp (hS_sub hS)).1)
        (fun _ heq => absurd heq hvi_ne_s1)
        (fun hW01 _ h7 => mem_union_left S (hQ0_u0 hW01 h7))
        (fun _ x hx => by
          obtain ⟨hxQS, hxR⟩ := mem_inter.mp hx
          rcases mem_union.mp hxQS with h0 | hS
          · exact absurd ((hQ0_sub x h0).1 ▸ hxR) hs1_notR
          · exact hS_ord x hS v_i hvi_diff)
        hS_ex
      refine ⟨insert v_i S, insert_subset hvi_RP hS_sub, by rw [card_insert_of_notMem hvi_notS, hS_card], ?_, ?_⟩
      · intro x hx y hy
        obtain ⟨hy_RP, hy_not⟩ := mem_sdiff.mp hy
        have hy_diff : y ∈ (R ∩ P_act) \ S := mem_sdiff.mpr ⟨hy_RP, fun h => hy_not (mem_insert_of_mem h)⟩
        rcases mem_insert.mp hx with rfl | hxS
        · exact hvi_min y hy_diff
        · exact hS_ord x hxS y hy_diff
      · simpa only [union_insert] using hnext
  -- 7. Obtain N_fin valid on all of P_act!
  have hN_Pact : ∃ N, ValidOn L c3 N_base P_act N := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hW0_le1 with hW0 | hW0
    · -- W0 = 0: first R ∩ P_act, then s1 (if s1 ∈ P_act)!
      obtain ⟨S, hS_sub, hS_card, _, hS_ex⟩ := hind_R ∅ (fun _ h => absurd h (notMem_empty _))
        (fun h => by omega) ⟨N_base, hV_empty⟩ (R ∩ P_act).card le_rfl
      have hS_eq : S = R ∩ P_act := eq_of_subset_of_card_le hS_sub (by omega)
      rw [empty_union, hS_eq] at hS_ex
      by_cases hs1P : s1 ∈ P_act
      · have hs1_notRP : s1 ∉ R ∩ P_act := fun h => hs1_notR (mem_inter.mp h).1
        have hfin := hstep_valid (R ∩ P_act) s1 (mem_insert_self s1 R) hs1_notRP
          (fun x hx => (mem_filter.mp (mem_inter.mp hx).2).2)
          (fun x hx => Or.inr (mem_inter.mp hx).1)
          (fun h => by omega) (fun h => by omega) (fun h => absurd rfl h) hS_ex
        have hEq : insert s1 (R ∩ P_act) = P_act := by
          ext x; simp only [mem_insert, mem_inter]
          exact ⟨fun h => h.elim (fun heq => heq ▸ hs1P) (fun a => a.2),
            fun hx => (mem_insert.mp (hPact_sub hx)).elim Or.inl (fun hxR => Or.inr ⟨hxR, hx⟩)⟩
        rw [hEq] at hfin; exact hfin
      · have hEq : R ∩ P_act = P_act := by
          ext x; simp only [mem_inter]
          exact ⟨fun h => h.2, fun hx => ⟨(mem_insert.mp (hPact_sub hx)).elim (fun heq => absurd (heq ▸ hx) hs1P) id, hx⟩⟩
        rw [hEq] at hS_ex; exact hS_ex
    · -- W0 = 1: first s1 (if s1 ∈ P_act), then R ∩ P_act!
      let Q0 := if s1 ∈ P_act then ({s1} : Finset (Fin 13)) else ∅
      have hQ0_ex : ∃ N, ValidOn L c3 N_base Q0 N := by
        by_cases hs1P : s1 ∈ P_act
        · simp only [Q0, hs1P, ↓reduceIte]
          simpa using hstep_valid ∅ s1 (mem_insert_self s1 R) (notMem_empty s1)
            (fun _ h => absurd h (notMem_empty _)) (fun _ h => absurd h (notMem_empty _))
            (fun _ _ => rfl) (fun _ h => absurd rfl h) (fun h => absurd rfl h) ⟨N_base, hV_empty⟩
        · simp only [Q0, hs1P, ↓reduceIte]; exact ⟨N_base, hV_empty⟩
      obtain ⟨S, hS_sub, hS_card, _, hS_ex⟩ := hind_R Q0
        (fun x hx => by
          dsimp only [Q0] at hx; split_ifs at hx with hs1P
          · exact ⟨mem_singleton.mp hx, hW0, (mem_filter.mp hs1P).2⟩
          · exact absurd hx (notMem_empty _))
        (fun _ h7 => by
          have hs1P : s1 ∈ P_act := mem_filter.mpr ⟨mem_univ s1, h7⟩
          simp [Q0, hs1P])
        hQ0_ex (R ∩ P_act).card le_rfl
      have hS_eq : S = R ∩ P_act := eq_of_subset_of_card_le hS_sub (by omega)
      have hEq : Q0 ∪ S = P_act := by
        rw [hS_eq]; ext x; simp only [Q0, mem_union, mem_inter]
        by_cases hs1P : s1 ∈ P_act
        · simp only [hs1P, ↓reduceIte, mem_singleton]
          exact ⟨fun h => h.elim (fun heq => heq ▸ hs1P) (fun a => a.2),
            fun hx => (mem_insert.mp (hPact_sub hx)).elim Or.inl (fun hxR => Or.inr ⟨hxR, hx⟩)⟩
        · simp only [hs1P, ↓reduceIte, notMem_empty, false_or]
          exact ⟨fun h => h.2, fun hx => ⟨(mem_insert.mp (hPact_sub hx)).elim (fun heq => absurd (heq ▸ hx) hs1P) id, hx⟩⟩
      rw [hEq] at hS_ex; exact hS_ex
  -- 8. Close via extremal_close_k7_ebad!
  obtain ⟨N, hV⟩ := hN_Pact
  refine extremal_close_k7_ebad L hsize hlin hcov hb4 hMcore c3 hc3 s1 ?_ N hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 ?_ ?_
  · intro v hne; by_contra hlt
    have hd0 : (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0 := by
      by_contra hne0; exact hlt (by rw [Finset.filter_congr_decidable _ _ _]; exact Nat.pos_of_ne_zero hne0)
    have hv0 : v ∈ W0_set := mem_filter.mpr ⟨mem_univ v, hd0⟩
    have hW01 : W0_set.card = 1 := by have : 0 < W0_set.card := card_pos.mpr ⟨v, hv0⟩; omega
    have hs10 : s1 ∈ W0_set := mem_filter.mpr ⟨mem_univ s1, (hW0_1_spec hW01).1⟩
    exact hne (card_le_one.mp (le_of_eq hW01) v hv0 s1 hs10)
  · intro v
    by_cases hvP : v ∈ P_act
    · exact hV.2.2.2.2.2 v hvP
    · have hle6 : remN L N_base v ≤ 6 := by
        have : ¬ (7 ≤ remN L N_base v) := fun h => hvP (mem_filter.mpr ⟨mem_univ v, h⟩); omega
      have hsub : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N) ⊆
          ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N_base) :=
        sdiff_subset_sdiff Subset.rfl (biUnion_subset.mpr fun c _ e he => mem_biUnion.mpr ⟨c, mem_univ c, hV.2.2.2.2.1 c he⟩)
      exact (card_le_card hsub).trans hle6
  · intro e he hs1_not hall1 hall3 hex0
    have heR : e ⊆ R := fun u hu => by
      have huP : u ∈ insert s1 R := by
        rw [hP_eq]; exact mem_union_right _ (mem_filter.mpr ⟨mem_univ u, hall1 u hu⟩)
      exact (mem_insert.mp huP).elim (fun h => absurd (h ▸ hu) hs1_not) id
    have heNb : e ∈ Finset.univ.biUnion N_base := hNb_eq.symm ▸ mem_filter.mpr ⟨he, heR, hall3, hex0⟩
    obtain ⟨c, _, hc⟩ := mem_biUnion.mp heNb
    exact mem_biUnion.mpr ⟨c, mem_univ c, hV.2.2.2.2.1 c hc⟩
end

end E19W01K7

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro L L3 hsize hlin hcov hMcore hlo hhi hLlo hLhi hW12 hb4 hn4 hno3 hW hc7
  have hW_ne2 : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card ≠ 2 := by
    have hW' : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 0 := by
      convert hW
    omega
  exact (E19W01K7.close_n4_6_W0_le1_k7 L hsize hlin hcov hMcore hlo hhi hb4 hn4 hno3 hW_ne2 hc7).elim
