import OMAReductions.R_mo_389752_R1

-- Reduction mo-389752.R1.H2.R1 of step mo-389752.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_389752_R1_H2_R1

open OMA.S_mo_389752 Filter
open scoped Classical

/-- For each fixed scale m, test only cells above both diagonals at
distance at least n/m from the edge. Compare each with its transpose. -/
def H1 : Prop :=
  let w : ∀ n : ℕ, Fin n → Fin n → ℝ := fun _ i j =>
      if winsOpening (i,j) then 1 else 0
  ∀ m : ℕ, 0 < m → ∃ N : ℕ, ∀ n ≥ N,
    let b := n/m
    (m:ℝ) * (∑ i : Fin n, ∑ j : Fin n,
      if b ≤ i.val ∧ i.val < j.val ∧ i.val+j.val+1 < n then
        |w n i j - w n j i| else 0) ≤ (n:ℝ)^2

/-- In the upper half of the inset square, change only the column. -/
def H2 : Prop :=
  let w : ∀ n : ℕ, Fin n → Fin n → ℝ := fun _ i j =>
      if winsOpening (i,j) then 1 else 0
  ∀ m : ℕ, 0 < m → ∃ N : ℕ, ∀ n ≥ N,
    let b := n/m
    (m:ℝ) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if 2*i.val < n ∧ b ≤ i.val ∧ b ≤ j.val ∧ b ≤ j.rev.val ∧ b ≤ k.val ∧ b ≤ k.rev.val
      then |w n i j - w n i k| else 0) ≤ (n:ℝ)^3

/-- A quarter of the common coordinates suffice for overlap across sizes. -/
def H3 : Prop :=
  let w : ∀ n : ℕ, Fin n → Fin n → ℝ := fun _ i j =>
      if winsOpening (i,j) then 1 else 0
  ∃ N : ℕ, ∀ n ≥ N,
    (∑ i : Fin n, ∑ j : Fin n, |w n i j - w (n+1) i.castSucc j.castSucc|) ≤
      (3/4) * (n:ℝ)^2

theorem rotated_adj {n : ℕ} {x y : Cell n} (a : adjacent x y) :
    adjacent (y.1.rev,y.2.rev) (x.1.rev,x.2.rev) := by
  simp only [adjacent,Fin.val_rev] at a ⊢
  have e (i j : Fin n) : (↑(n-(i.val+1) : ℕ) : ℤ) - ↑(n-(j.val+1) : ℕ) =
      (j.val : ℤ) - i.val := by omega
  rw [e x.1 y.1,e x.2 y.2]
  exact a

/-- The half-turn reverses the order of the two target sides. Reverse the path as well. -/
theorem rotated_path {n : ℕ} {s : Finset (Cell n)} {x y : Cell n}
    (p : Relation.ReflTransGen (fun a b => a ∈ s ∧ b ∈ s ∧ adjacent a b) x y) :
    let r := fun u : Cell n => (u.1.rev,u.2.rev)
    Relation.ReflTransGen (fun a b => a ∈ s.image r ∧ b ∈ s.image r ∧ adjacent a b)
      (r y) (r x) := by
  intro r
  induction p with
  | refl => exact .refl
  | tail _ e ih =>
    exact .head ⟨Finset.mem_image_of_mem r e.2.1, Finset.mem_image_of_mem r e.1,
      rotated_adj e.2.2⟩ ih

theorem rotated_connection {n : ℕ} {s : Finset (Cell n)} (p : connected s) :
    connected (s.image fun u => (u.1.rev,u.2.rev)) := by
  let r := fun u : Cell n => (u.1.rev,u.2.rev)
  obtain ⟨x,hx,y,hy,top,bot,path⟩ := p
  refine ⟨r y,Finset.mem_image_of_mem r hy,r x,Finset.mem_image_of_mem r hx,?_,?_,
    rotated_path path⟩ <;> simp only [r,Fin.val_rev] <;> omega

/-- Transport the game through a half-turn, including the universal reply branch. -/
theorem rotated_game {n : ℕ} (k : ℕ) (turn : Bool) (s f : Finset (Cell n))
    (win : redWins k turn s f) :
    let r := fun u : Cell n => (u.1.rev,u.2.rev)
    redWins k turn (s.image r) (f.image r) := by
  intro r
  have inv : Function.Involutive r := by intro u; simp [r]
  induction k generalizing turn s f with
  | zero => exact rotated_connection win
  | succ k ih =>
    cases turn
    · rw [redWins] at win ⊢
      intro z hz
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
      rw [← Finset.image_erase inv.injective]
      exact ih true _ _ (win u hu)
    · rw [redWins] at win ⊢
      obtain ⟨u,hu,w⟩ := win
      refine ⟨r u, Finset.mem_image_of_mem r hu, ?_⟩
      rw [← Finset.image_insert,← Finset.image_erase inv.injective]
      exact ih false _ _ w

theorem rot_one {n : ℕ} (x : Cell n) (w : winsOpening x) :
    winsOpening (x.1.rev,x.2.rev) := by
  let r := fun u : Cell n => (u.1.rev,u.2.rev)
  have inv : Function.Involutive r := by intro u; simp [r]
  unfold winsOpening at w
  have z : redWins (n*n-1) false (({x} : Finset (Cell n)).image r)
      ((Finset.univ.erase x).image r) := rotated_game _ _ _ _ w
  rw [Finset.image_singleton, Finset.image_erase inv.injective,
    Finset.image_univ_of_surjective inv.surjective] at z
  exact z

theorem half_turn {n : ℕ} (i j : Fin n) :
    winsOpening (i.rev,j.rev) ↔ winsOpening (i,j) :=
  ⟨fun h => by simpa using rot_one (i.rev,j.rev) h, rot_one (i,j)⟩

theorem reverseSum {n : ℕ} (f : Fin n → ℝ) :
    (∑ i : Fin n, f i.rev) = ∑ i, f i :=
  Fintype.sum_equiv ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ _ _ (fun _ => rfl)

theorem flipSum {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, f i.rev j.rev) = ∑ i, ∑ j, f i j := by
  simp_rw [reverseSum]
  exact reverseSum (fun i => ∑ j, f i j)

theorem rowHalf {n : ℕ} (w : Fin n → Fin n → ℝ)
    (rot : ∀ i j, w i.rev j.rev = w i j) :
    (∑ i, ∑ j, ∑ k, |w i j - w i k|) ≤
      2 * ∑ i, if 2*i.val < n then (∑ j, ∑ k, |w i j - w i k|) else 0 := by
  let f (i : Fin n) := ∑ j, ∑ k, |w i j - w i k|
  let g (i : Fin n) := if 2*i.val < n then f i else 0
  have frev (i : Fin n) : f i.rev = f i := by
    unfold f
    rw [← flipSum (fun j k => |w i.rev j - w i.rev k|)]
    simp only [rot]
  have each (i : Fin n) : f i ≤ g i + g i.rev := by
    have p : 0 ≤ f i := by unfold f; positivity
    unfold g
    rw [frev,Fin.val_rev]
    split_ifs <;> first | linarith | omega
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  rw [Finset.sum_add_distrib,reverseSum,← two_mul] at h
  exact h

/-- The two diagonals have zero transpose discrepancy. Elsewhere transpose and
half-turn generate four equal contributions for each representative. -/
theorem wedge {n : ℕ} (w : Fin n → Fin n → ℝ)
    (rot : ∀ i j, w i.rev j.rev = w i j) :
    (∑ i, ∑ j, |w i j - w j i|) =
      4 * ∑ i, ∑ j, if i.val < j.val ∧ i.val+j.val+1 < n then |w i j - w j i| else 0 := by
  let g (i j : Fin n) := if i.val < j.val ∧ i.val+j.val+1 < n then |w i j - w j i| else 0
  have one (i j : Fin n) : |w i j - w j i| =
      g i j + g j i + g i.rev j.rev + g j.rev i.rev := by
    have diag : i.val=j.val → w i j = w j i := by
      intro e
      rw [Fin.ext e]
    have anti : i.val+j.val+1=n → w i j = w j i := by
      intro e
      have a : i.rev = j := Fin.ext (by rw [Fin.val_rev];omega)
      have b : j.rev = i := Fin.ext (by rw [Fin.val_rev];omega)
      rw [← rot i j,a,b]
    unfold g
    simp only [Fin.val_rev,rot,abs_sub_comm (w j i) (w i j)]
    by_cases p : i.val=j.val
    · simp [diag p]
    by_cases q : i.val+j.val+1=n
    · simp [anti q]
    split_ifs <;> first | omega | ring
  have all := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => one i j))
  simp only [Finset.sum_add_distrib] at all
  rw [flipSum g, flipSum (fun i j => g j i), Finset.sum_comm (f := fun i j => g j i)] at all
  change _ = 4 * ∑ i, ∑ j, g i j
  linarith only [all]

theorem bridge {a b c d : ℝ} (ha : a = 0 ∨ a = 1) (hd : d = 0 ∨ d = 1) :
    a*(1-d) ≤ |a-b| + |b-c| + |d-c| := by
  have h : a*(1-d) ≤ |a-d| := by
    rcases ha with rfl|rfl <;> rcases hd with rfl|rfl <;> norm_num
  rw [abs_sub_comm d c]
  exact h.trans ((abs_sub_le a c d).trans (add_le_add_left (abs_sub_le a b c) _))

/-- From (i,j) to (k,l), change the column, transpose, then change the column again. -/
theorem rowComparison {n : ℕ} (w : Fin n → Fin n → ℝ)
    (bits : ∀ i j, w i j = 0 ∨ w i j = 1) (i k : Fin n) :
    (∑ j, w i j) * ((n:ℝ) - ∑ l, w k l) ≤
      n * (∑ j, |w i j - w i k|) + (n:ℝ)^2 * |w i k - w k i| +
      n * (∑ l, |w k l - w k i|) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun l _ =>
      bridge (b := w i k) (c := w k i) (bits i j) (bits k l)))
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  rw [← Finset.sum_mul] at h
  linarith only [h]

/-- Count ordered pairs consisting of a win followed by a loss. -/
theorem boardComparison {n : ℕ} (w : Fin n → Fin n → ℝ)
    (bits : ∀ i j, w i j = 0 ∨ w i j = 1) :
    let S := ∑ i, ∑ j, w i j
    S * ((n:ℝ)^2-S) ≤
      2*n * (∑ i, ∑ k, ∑ j, |w i j - w i k|) +
      (n:ℝ)^2 * ∑ i, ∑ k, |w i k - w k i| := by
  intro S
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun k _ => rowComparison w bits i k))
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [← Finset.sum_mul,Finset.sum_comm (f := fun i k => ∑ j, |w k j - w k i|)] at h
  unfold S
  linarith only [h]

theorem winsCount (n : ℕ) (hn : 0 < n) :
    let w : ∀ n : ℕ, Fin n → Fin n → ℝ := fun _ i j =>
      if winsOpening (i,j) then 1 else 0
    (∑ i, ∑ j, w n i j) = (n:ℝ)^2 * fraction n := by
  intro w
  have h := Finset.sum_boole (R := ℝ) (fun x : Cell n => winsOpening x) Finset.univ
  rw [Fintype.sum_prod_type] at h
  unfold fraction
  simp only [Nat.cast_mul]
  rw [← h, sq, mul_div_cancel₀ _ (by positivity : (n:ℝ)*n ≠ 0)]

theorem unitFraction (n : ℕ) : 0 ≤ fraction n ∧ fraction n ≤ 1 := by
  by_cases e : n = 0
  · simp [e,fraction]
  unfold fraction
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast (show (Finset.univ.filter fun x : Cell n => winsOpening x).card ≤ n*n from
    (Finset.card_filter_le _ _).trans (by simp [Cell]))

/-- The two local counts control the product of winning and losing proportions. -/
theorem boardBound (n : ℕ) (hn : 0 < n) :
    let w : ∀ n : ℕ, Fin n → Fin n → ℝ := fun _ i j =>
      if winsOpening (i,j) then 1 else 0
    ∀ δ : ℝ,
      (∑ i : Fin n, ∑ j : Fin n, if i.val < j.val ∧ i.val+j.val+1 < n then
        |w n i j - w n j i| else 0) ≤ δ * (n:ℝ)^2 →
      (∑ i : Fin n, if 2*i.val < n then (∑ j, ∑ k, |w n i j - w n i k|) else 0) ≤
        δ * (n:ℝ)^3 →
      fraction n * (1 - fraction n) ≤ 8*δ := by
  intro w δ h₁ h₂
  have rot (i j : Fin n) : w n i.rev j.rev = w n i j := by
    simp only [w, half_turn]
  have bits (i j : Fin n) : w n i j = 0 ∨ w n i j = 1 := by
    simp only [w]; split <;> simp
  have count : (∑ i, ∑ j, w n i j) = (n:ℝ)^2 * fraction n := winsCount n hn
  have pair := boardComparison (w n) bits
  dsimp only at pair
  rw [count,wedge _ rot] at pair
  have row := rowHalf (w n) rot
  have h := row.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))
  have hr : (∑ i, ∑ k, ∑ j, |w n i j - w n i k|) ≤ 2 * (δ * (n:ℝ)^3) := by
    refine le_trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ =>
      Finset.sum_le_sum (fun j _ => le_of_eq (abs_sub_comm (w n i j) (w n i k)))))) h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (n:ℝ)^4)
  linarith only [pair, mul_le_mul_of_nonneg_left hr (by positivity : (0:ℝ) ≤ 2*n),
    mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ (n:ℝ)^2)]

theorem borderSum (n b : ℕ) :
    (∑ i : Fin n, if i.val < b then (1:ℝ) else 0) ≤ b := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter (fun i : Fin n => i.val < b)).card ≤
      (Finset.range b).card := by
    apply Finset.card_le_card_of_injOn Fin.val
    · exact fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · exact fun _ _ _ _ e => Fin.ext e
  rw [Finset.card_range] at h
  exact_mod_cast h

/-- Removing b rows costs at most b times n pairs. -/
theorem trimTranspose {n : ℕ} (b : ℕ) (w : Fin n → Fin n → ℝ)
    (bound : ∀ i j k l, |w i j - w k l| ≤ 1) :
    (∑ i : Fin n, ∑ j : Fin n, if i.val < j.val ∧ i.val+j.val+1 < n then
      |w i j - w j i| else 0) ≤
    (∑ i : Fin n, ∑ j : Fin n, if b ≤ i.val ∧ i.val < j.val ∧ i.val+j.val+1 < n then
      |w i j - w j i| else 0) + n*(b:ℝ) := by
  have loss (i j : Fin n) :
      (if i.val < j.val ∧ i.val+j.val+1 < n then |w i j - w j i| else 0) ≤
      (if b ≤ i.val ∧ i.val < j.val ∧ i.val+j.val+1 < n then |w i j - w j i| else 0)
        + (if i.val < b then 1 else 0) := by
    by_cases h : i.val < b
    · simp only [h,not_le.mpr h,false_and,if_false,if_true,zero_add]
      split
      · exact bound _ _ _ _
      · norm_num
    · simp [h,le_of_not_gt h]
  have q := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => loss i j))
  simp only [Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum] at q
  exact q.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (borderSum n b) (by positivity)))

/-- The five possible border events are the top row band and either end
of either column coordinate. Bound their union by the sum of their sizes. -/
theorem trimRows {n : ℕ} (b : ℕ) (w : Fin n → Fin n → ℝ)
    (bound : ∀ i j k l, |w i j - w k l| ≤ 1) :
    (∑ i : Fin n, if 2*i.val < n then (∑ j, ∑ k, |w i j - w i k|) else 0) ≤
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if 2*i.val < n ∧ b ≤ i.val ∧ b ≤ j.val ∧ b ≤ j.rev.val ∧ b ≤ k.val ∧ b ≤ k.rev.val
      then |w i j - w i k| else 0) + 5*(n:ℝ)^2*b := by
  let e (i : Fin n) : ℝ := if i.val < b then 1 else 0
  have pos (i : Fin n) : 0 ≤ e i := by unfold e; split <;> norm_num
  have low (i : Fin n) (h : ¬ b ≤ i.val) : e i = 1 := if_pos (lt_of_not_ge h)
  have loss (i j k : Fin n) :
      (if 2*i.val < n then |w i j - w i k| else 0) ≤
      (if 2*i.val < n ∧ b ≤ i.val ∧ b ≤ j.val ∧ b ≤ j.rev.val ∧ b ≤ k.val ∧ b ≤ k.rev.val
        then |w i j - w i k| else 0) + e i + e j + e j.rev + e k + e k.rev := by
    have p := pos i
    have q := pos j
    have r := pos j.rev
    have s := pos k
    have t := pos k.rev
    split_ifs with a h h
    · linarith
    · have z := bound i j i k
      by_cases x : b ≤ i.val
      · by_cases y : b ≤ j.val
        · by_cases v : b ≤ j.rev.val
          · by_cases u : b ≤ k.val
            · have m : ¬ b ≤ k.rev.val := fun hh => h ⟨a,x,y,v,u,hh⟩
              linarith [low _ m]
            · linarith [low _ u]
          · linarith [low _ v]
        · linarith [low _ y]
      · linarith [low _ x]
    · exact (a h.1).elim
    · linarith
  have up := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun k _ => loss i j k)))
  simp only [Finset.sum_ite_irrel,mul_zero,Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,reverseSum] at up
  have eSum : (∑ i, e i) ≤ b := borderSum n b
  linarith only [up,mul_le_mul_of_nonneg_left eSum (sq_nonneg (n:ℝ))]

/-- With inset floor(n/m), the two full tests cost at most 2/m and 6/m
after normalization. This gives a bound of 48/m on the product. -/
theorem smallProduct (ht : H1) (hr : H2) (ε : ℝ) (p : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, fraction n * (1 - fraction n) ≤ ε := by
  let w : ∀ n : ℕ, Fin n → Fin n → ℝ := fun _ i j =>
      if winsOpening (i,j) then 1 else 0
  obtain ⟨m,hm⟩ := exists_nat_gt (48/ε)
  have pm : (0:ℝ) < m := (show (0:ℝ) < 48/ε by positivity).trans hm
  have hm' : 0 < m := by exact_mod_cast pm
  obtain ⟨A,a⟩ := ht m hm'
  obtain ⟨B,b⟩ := hr m hm'
  refine ⟨A+B+1,fun n hn => ?_⟩
  have pos : (0:ℝ) ≤ n := by positivity
  have sz : (m:ℝ) * ↑(n/m : ℕ) ≤ n := by exact_mod_cast Nat.mul_div_le n m
  have bits (i j k l : Fin n) : |w n i j - w n k l| ≤ 1 := by
    unfold w
    split_ifs <;> norm_num
  have t := a n (by omega)
  have r := b n (by omega)
  dsimp only at t r
  have bound := boardBound n (by omega) (6/m)
  have out : fraction n * (1 - fraction n) ≤ 8*(6/m) := by
    apply bound
    · refine (trimTranspose (n/m) (w n) bits).trans ?_
      rw [div_mul_eq_mul_div,le_div_iff₀ pm]
      linarith only [t,mul_le_mul_of_nonneg_left sz pos, sq_nonneg (n:ℝ)]
    · refine (trimRows (n/m) (w n) bits).trans ?_
      rw [div_mul_eq_mul_div,le_div_iff₀ pm]
      linarith only [r,mul_le_mul_of_nonneg_left sz (sq_nonneg (n:ℝ))]
  refine out.trans ?_
  rw [← mul_div_assoc,div_le_iff₀ pm]
  linarith [(div_lt_iff₀ p).mp hm]

/-- Growing the board adds a column of n cells and a row of n+1 cells. -/
theorem insertBorder {n : ℕ} (w : Fin (n+1) → Fin (n+1) → ℝ)
    (b : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 1) :
    let old := ∑ i : Fin n, ∑ j : Fin n, w i.castSucc j.castSucc
    let all := ∑ i, ∑ j, w i j
    old ≤ all ∧ all ≤ old + (2*n+1) := by
  intro old all
  have form : all = old + (∑ i : Fin n, w i.castSucc (Fin.last n)) +
      ∑ j, w (Fin.last n) j := by
    unfold all
    rw [Fin.sum_univ_castSucc]
    congr 1
    simp_rw [Fin.sum_univ_castSucc (n := n)]
    rw [Finset.sum_add_distrib]
  have mass {m : ℕ} (f : Fin m → ℝ) (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
      0 ≤ ∑ i, f i ∧ (∑ i, f i) ≤ m := by
    refine ⟨Finset.sum_nonneg (fun i _ => (h i).1),?_⟩
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2))
  obtain ⟨a,c⟩ := mass (fun i : Fin n => w i.castSucc (Fin.last n)) (fun i => b _ _)
  obtain ⟨d,e⟩ := mass (fun j => w (Fin.last n) j) (fun j => b _ _)
  push_cast at e
  constructor <;> linarith

theorem commonSquare {n : ℕ} (f g : Fin n → Fin n → ℝ) :
    |(∑ i, ∑ j, f i j) - (∑ i, ∑ j, g i j)| ≤ ∑ i, ∑ j, |f i j-g i j| := by
  simp only [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)

/-- Agreement on a fixed fraction of common cells prevents a jump across
nearly the whole unit interval. -/
theorem controlJump (n : ℕ) (hn : 16 ≤ n) :
    let w : ∀ n : ℕ, Fin n → Fin n → ℝ := fun _ i j =>
      if winsOpening (i,j) then 1 else 0
    (∑ i : Fin n, ∑ j : Fin n, |w n i j - w (n+1) i.castSucc j.castSucc|) ≤
      (3/4) * (n:ℝ)^2 → |fraction n - fraction (n+1)| ≤ 7/8 := by
  intro w h
  have bits (i j : Fin (n+1)) : 0 ≤ w (n+1) i j ∧ w (n+1) i j ≤ 1 := by
    simp only [w]; split <;> norm_num
  have d := (commonSquare (w n) (fun i j => w (n+1) i.castSucc j.castSucc)).trans h
  have s : (∑ i, ∑ j, w n i j) = (n:ℝ)^2 * fraction n := winsCount n (by omega)
  have u : (∑ i, ∑ j, w (n+1) i j) = (↑(n+1 : ℕ) : ℝ)^2 * fraction (n+1) :=
    winsCount (n+1) (by omega)
  rw [s,abs_sub_le_iff] at d
  obtain ⟨lo,hi⟩ := insertBorder (w (n+1)) bits
  rw [u] at lo hi
  push_cast at lo hi
  have rn : (16:ℝ) ≤ n := by exact_mod_cast hn
  have cap : (3/4)*(n:ℝ)^2+(2*n+1) ≤ (7/8)*((n:ℝ)+1)^2 := by nlinarith
  have low := mul_le_mul_of_nonneg_left (unitFraction n).1
    (show (0:ℝ) ≤ 2*(n:ℝ)+1 by positivity)
  have up := mul_le_mul_of_nonneg_left (unitFraction n).2
    (show (0:ℝ) ≤ 2*(n:ℝ)+1 by positivity)
  rw [abs_sub_le_iff]
  constructor <;>
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < ((n:ℝ)+1)^2) <;>
    linarith only [d.1,d.2,lo,hi,cap,low,up]

theorem distanceMass (n : ℕ) (p : 0 < n) (a : ℝ) (endpt : a = 0 ∨ a = 1) :
    let w : ∀ n : ℕ, Fin n → Fin n → ℝ := fun _ i j =>
      if winsOpening (i,j) then 1 else 0
    (∑ i, ∑ j, |w n i j - a|) = (n:ℝ)^2 * |fraction n - a| := by
  intro w
  have c : (∑ i, ∑ j, w n i j) = (n:ℝ)^2 * fraction n := winsCount n p
  rcases endpt with rfl|rfl
  · have h (i j : Fin n) : |w n i j| = w n i j := by
      unfold w
      split <;> norm_num
    simp only [h, sub_zero,abs_of_nonneg (unitFraction n).1]
    exact c
  · have h (i j : Fin n) : |w n i j - 1| = 1 - w n i j := by
      unfold w
      split <;> norm_num
    simp only [h,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one,c,abs_of_nonpos (sub_nonpos.mpr (unitFraction n).2)]
    ring

theorem inverseTests {n : ℕ} (w : Fin n → Fin n → ℝ) (a : ℝ) (b : ℕ) :
    let M := ∑ i, ∑ j, |w i j - a|
    (∑ i : Fin n, ∑ j : Fin n, if b ≤ i.val ∧ i.val < j.val ∧ i.val+j.val+1 < n then
      |w i j - w j i| else 0) ≤ 2*M ∧
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if 2*i.val < n ∧ b ≤ i.val ∧ b ≤ j.val ∧ b ≤ j.rev.val ∧ b ≤ k.val ∧ b ≤ k.rev.val
      then |w i j - w i k| else 0) ≤
      2*n*M := by
  intro M
  constructor
  · have one (i j : Fin n) : (if b ≤ i.val ∧ i.val < j.val ∧ i.val+j.val+1 < n then
        |w i j - w j i| else 0) ≤ |w i j - a| + |w j i - a| := by
      split
      · rw [abs_sub_comm (w j i) a]
        exact abs_sub_le _ _ _
      · positivity
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => one i j))
    simp only [Finset.sum_add_distrib] at h
    rw [Finset.sum_comm (f := fun i j => |w j i - a|), ← two_mul] at h
    exact h
  · have one (i j k : Fin n) :
        (if 2*i.val < n ∧ b ≤ i.val ∧ b ≤ j.val ∧ b ≤ j.rev.val ∧ b ≤ k.val ∧ b ≤ k.rev.val
          then |w i j - w i k| else 0) ≤ |w i j - a| + |w i k - a| := by
      split
      · rw [abs_sub_comm (w i k) a]
        exact abs_sub_le _ _ _
      · positivity
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
        Finset.sum_le_sum (s := Finset.univ) (fun k _ => one i j k)))
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at h
    unfold M
    linarith only [h]

theorem inverseOverlap {n : ℕ} (f : Fin n → Fin n → ℝ)
    (g : Fin (n+1) → Fin (n+1) → ℝ) (a : ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, |f i j - g i.castSucc j.castSucc|) ≤
      (∑ i, ∑ j, |f i j-a|) + (∑ i, ∑ j, |g i j-a|) := by
  have sub (h : Fin (n+1) → ℝ) (q : ∀ j, 0 ≤ h j) :
      (∑ j : Fin n, h j.castSucc) ≤ ∑ j, h j := by
    rw [Fin.sum_univ_castSucc h]
    exact le_add_of_nonneg_right (q _)
  have each (i j : Fin n) : |f i j - g i.castSucc j.castSucc| ≤
      |f i j - a| + |g i.castSucc j.castSucc - a| := by
    rw [abs_sub_comm (g _ _) a]
    exact abs_sub_le _ _ _
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => each i j))
  simp only [Finset.sum_add_distrib] at h
  refine h.trans (add_le_add le_rfl ?_)
  refine le_trans ?_ (sub (fun i => ∑ j, |g i j - a|) (fun i => by positivity))
  exact Finset.sum_le_sum fun i _ => sub (fun j => |g i.castSucc j - a|) (fun j => abs_nonneg _)

/-- Conversely, convergence to either endpoint implies all three tests. -/
theorem necessary (p : OMA.R_mo_389752_R1.H2) : H1 ∧ H2 ∧ H3 := by
  obtain ⟨a,extreme,lim⟩ : ∃ a : ℝ, (a=0 ∨ a=1) ∧ Tendsto fraction atTop (nhds a) := by
    rcases p with h|h
    · exact ⟨0,Or.inl rfl,h⟩
    · exact ⟨1,Or.inr rfl,h⟩
  let w : ∀ n : ℕ, Fin n → Fin n → ℝ := fun _ i j =>
      if winsOpening (i,j) then 1 else 0
  have small (ε : ℝ) (h : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N,
      (∑ i, ∑ j, |w n i j - a|) ≤ (n:ℝ)^2 * ε := by
    obtain ⟨N,s⟩ := Metric.tendsto_atTop.mp lim ε h
    refine ⟨N+1,fun n hn => ?_⟩
    have b := s n (by omega)
    rw [Real.dist_eq] at b
    have eq : (∑ i, ∑ j, |w n i j - a|) = (n:ℝ)^2 * |fraction n - a| :=
      distanceMass n (by omega) a extreme
    rw [eq]
    exact mul_le_mul_of_nonneg_left b.le (sq_nonneg _)
  refine ⟨?_,?_,?_⟩
  · intro m pm
    have mpos : (0:ℝ) < m := by positivity
    obtain ⟨N,h⟩ := small (1/(2*m)) (by positivity)
    refine ⟨N,fun n hn => ?_⟩
    refine (mul_le_mul_of_nonneg_left (inverseTests (w n) a (n/m)).1 mpos.le).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h n hn) (by norm_num : (0:ℝ) ≤ 2)) mpos.le).trans ?_
    field_simp
    exact le_rfl
  · intro m pm
    have mpos : (0:ℝ) < m := by positivity
    obtain ⟨N,h⟩ := small (1/(2*m)) (by positivity)
    refine ⟨N,fun n hn => ?_⟩
    refine (mul_le_mul_of_nonneg_left (inverseTests (w n) a (n/m)).2 mpos.le).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h n hn) (by positivity : (0:ℝ) ≤ 2*n)) mpos.le).trans ?_
    field_simp
    exact le_rfl
  · obtain ⟨N,h⟩ := small (1/8) (by norm_num)
    refine ⟨N+1,fun n hn => ?_⟩
    refine (inverseOverlap (w n) (w (n+1)) a).trans ?_
    have h₁ := h n (by omega)
    have h₂ := h (n+1) (by omega)
    push_cast at h₂
    have big : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith

/-- Once the product is small, the sequence stays near an endpoint. The jump
bound prevents switching to the other endpoint, even along a subsequence. -/
theorem selectEnd (f : ℕ → ℝ) (unit : ∀ n, 0 ≤ f n ∧ f n ≤ 1)
    (small : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, f n * (1 - f n) ≤ ε)
    (jumps : ∃ N : ℕ, ∀ n ≥ N, |f n - f (n+1)| ≤ 7/8) :
    Tendsto f atTop (nhds 0) ∨ Tendsto f atTop (nhds 1) := by
  obtain ⟨A,hA⟩ := small (1/64) (by norm_num)
  obtain ⟨B,hB⟩ := jumps
  have gap (n : ℕ) (hn : A+B ≤ n) : f n ≤ 1/32 ∨ 31/32 ≤ f n := by
    by_contra! h
    nlinarith [hA n (by omega),mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)]
  have fixed (n : ℕ) (hn : A+B ≤ n) : f n ≤ 1/2 ↔ f (A+B) ≤ 1/2 := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [← ih]
      obtain ⟨u,v⟩ := abs_sub_le_iff.mp (hB n (by omega))
      rcases gap n hn with a|a <;> rcases gap (n+1) (by omega) with b|b <;>
        constructor <;> intro e <;> linarith
  by_cases low : f (A+B) ≤ 1/2
  · left
    apply Metric.tendsto_atTop.mpr
    intro ε pos
    obtain ⟨C,hC⟩ := small (ε/4) (by positivity)
    refine ⟨A+B+C,fun n hn => ?_⟩
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (unit n).1]
    have side := (fixed n (by omega)).mpr low
    nlinarith [hC n (by omega), mul_nonneg (unit n).1 (sub_nonneg.mpr side)]
  · right
    apply Metric.tendsto_atTop.mpr
    intro ε pos
    obtain ⟨C,hC⟩ := small (ε/4) (by positivity)
    refine ⟨A+B+C,fun n hn => ?_⟩
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (unit n).2)]
    have side : 1/2 < f n := lt_of_not_ge (fun p => low ((fixed n (by omega)).mp p))
    nlinarith [hC n (by omega),
      mul_nonneg (sub_nonneg.mpr (unit n).2) (sub_nonneg.mpr side.le)]

/-- Apply the endpoint criterion to the opening fractions. -/
theorem main : H1 → H2 → H3 → OMA.R_mo_389752_R1.H2 := by
  intro ht hr hc
  apply selectEnd fraction unitFraction (smallProduct ht hr)
  obtain ⟨N,h⟩ := hc
  exact ⟨N+16,fun n hn => controlJump n (by omega) (h n (by omega))⟩

end OMA.R_mo_389752_R1_H2_R1
