import OMAReductions.R_oeis_a261725_R2_H2_R2

/-!
# A261725. A three-digit contraction for finite scans

Credit: @mjkang-estrella

Eric Angelini's question, https://oeis.org/A261725 .
Statement by Sudharsan Rajendiran,
https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a261725.lean .
Finite boxes by @a458312, https://github.com/lefttosolve2/open-math-agents/pull/351932 .
Uses the digit lemmas in @Valdemar1703's reduction,
https://github.com/lefttosolve2/open-math-agents/pull/373603 .

The weighted descent argument, three cheaper moves and cut bound are due to
@Valdemar1703. See the note and standalone Mathlib proof of exponent 10395:
https://github.com/Valdemar1703/open-math-agents/tree/039a5b74848b5c8f646663af8caa562693ef1d69/research/oeis-a261725/ScanGrowth/

Here we obtain exponent 600. For each digit cutoff b, sum two to the
power of the high digit sum over the sources of rises at or above b,
including the terminal vertex. This quantity R contracts by a factor
of at least 4/3 every three digits. Nonzero blocks pay directly by
doubling the weight. Zero blocks require two disjoint earlier falls,
whose weight is controlled by telescoping at that single cutoff.
At cutoff zero a tangent inequality converts the weighted mean estimate
to a bound on R, and the terminal degree covers small boxes.
-/

namespace DecimalScan

open OMA.S_oeis_a261725 OMA.R_oeis_a261725_R2_H2_R2 Finset
open scoped Classical

variable {x y i j d b L a : ℕ} {u : ℕ → ℕ}

def dig (x i : ℕ) := x / 10^i % 10
def mass (d b x : ℕ) := ∑ j ∈ Ico b d, dig x j
def wt (d b x : ℕ) := 2 ^ mass d b x

lemma step_digit (hx : dig x i ≠ 9) (j : ℕ) :
    dig (x + 10^i) j = dig x j + if j = i then 1 else 0 := by
  unfold dig at *
  rcases lt_trichotomy j i with h|rfl|h
  · rw [if_neg h.ne, add_zero, add_comm x, same_digit h]
  · rw [if_pos rfl, Nat.add_div_right _ (by positivity)]
    omega
  · rw [if_neg h.ne',add_zero,higher_same hx h]

lemma lower (h : 0 < dig x i) : x = (x-10^i) + 10^i ∧ dig (x-10^i) i ≠ 9 := by
  unfold dig at *
  have hh : 10^i ≤ x := by
    by_contra! g
    rw [Nat.div_eq_of_lt g] at h
    simp at h
  have eq := Nat.add_div_right (x-10^i) (by positivity : 0 < 10^i)
  rw [Nat.sub_add_cancel hh] at eq
  omega

lemma lower_exists (h : 0 < x) : ∃ i, 0 < dig x i := by
  refine ⟨Nat.log 10 x, ?_⟩
  unfold dig
  have g := Nat.pow_log_le_self 10 h.ne'
  have e := Nat.lt_pow_succ_log_self (by decide : 1 < 10) x
  rw [pow_succ] at e
  have z : 1 ≤ x / 10 ^ Nat.log 10 x := (Nat.le_div_iff_mul_le (by positivity)).2 (by simpa)
  have w : x / 10 ^ Nat.log 10 x < 10 := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by rwa [mul_comm])
  omega

lemma room (h : x < 10^d) (hi : i < d) (hx : dig x i ≠ 9) :
    x+10^i < 10^d := by
  have e := higher_same (x:=x) hx hi
  rw [Nat.div_eq_of_lt h] at e
  exact (Nat.div_eq_zero_iff.mp e).resolve_left (by positivity)

lemma inc (h : dig x i ≠ 9) (hy : x+10^i < 10^d) (hi : b ≤ i) :
    wt d b (x+10^i) = 2*wt d b x := by
  unfold wt mass dig
  rw [rise_mass (i:=i) (x:=x) rfl h hy, if_pos hi, pow_succ, mul_comm]

def Edge (x y : ℕ) := ∃ i : ℕ, x = y+10^i ∧ dig y i ≠ 9

lemma edge_weight (h : Edge x y) (hx : x < 10^d) : wt d 0 x = 2*wt d 0 y := by
  obtain ⟨i,rfl,h⟩ := h
  exact inc h hx (Nat.zero_le _)

lemma cross (h : Edge x y) (g : dig x i ≠ dig y i) :
    x = y+10^i ∧ dig x i = dig y i+1 := by
  obtain ⟨j,rfl,h⟩ := h
  rw [step_digit h] at g ⊢
  split_ifs at g ⊢ <;> simp_all

noncomputable def cost (d : ℕ) (S T : Finset ℕ) :=
  ∑ x ∈ S, ∑ y ∈ T, if Edge x y then wt d 0 x else 0

lemma cut (S T : Finset ℕ) (h : ∀ x ∈ S, x < 10^d)
    (hc : ∀ x ∈ S, ∀ y ∈ T, dig y i < dig x i) :
    cost d T S = 0 ∧ cost d S T ≤ 2 * ∑ x ∈ S, wt d 0 x ∧
      cost d S T ≤ 2 * ∑ y ∈ T, wt d 0 y := by
  unfold cost
  refine ⟨sum_eq_zero fun y hy => sum_eq_zero fun x hx => if_neg fun e => ?_, ?_, ?_⟩
  · have g := hc x hx y hy
    have := (cross e g.ne).2
    omega
  · rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    by_cases g : ∃ y ∈ T, Edge x y
    · obtain ⟨y,hy,e⟩ := g
      rw [sum_eq_single_of_mem y hy, if_pos e]
      · omega
      · intro z hz hne
        apply if_neg
        intro ez
        have := (cross e (hc x hx y hy).ne').1
        have := (cross ez (hc x hx z hz).ne').1
        omega
    · rw [sum_eq_zero fun y hy => if_neg fun e => g ⟨y,hy,e⟩]
      exact Nat.zero_le _
  · rw [sum_comm, mul_sum]
    refine sum_le_sum fun y hy => ?_
    by_cases g : ∃ x ∈ S, Edge x y
    · obtain ⟨x,hx,e⟩ := g
      rw [sum_eq_single_of_mem x hx, if_pos e, edge_weight e (h x hx)]
      · intro z hz hne
        apply if_neg
        intro ez
        have := (cross e (hc x hx y hy).ne').1
        have := (cross ez (hc z hz y hy).ne').1
        omega
    · rw [sum_eq_zero fun x hx => if_neg fun e => g ⟨x,hx,e⟩]
      exact Nat.zero_le _

lemma split_cost (S T : Finset ℕ) (h : ∀ x ∈ S, x < 10^d)
    (hc : ∀ x ∈ S, ∀ y ∈ T, dig y i < dig x i)
    (hs : Disjoint S T) {k : ℕ}
    (e : cost d S S ≤ 2*k * ∑ x ∈ S, wt d 0 x)
    (g : cost d T T ≤ 2*k * ∑ y ∈ T, wt d 0 y)
    (bnd : cost d S S + cost d S T ≤ 2*k*(∑ x ∈ S, wt d 0 x) ∨
      cost d T T + cost d S T ≤ 2*k*(∑ y ∈ T, wt d 0 y)) :
    cost d (S ∪ T) (S ∪ T) ≤ 2*k * ∑ x ∈ S ∪ T, wt d 0 x := by
  have hh := (cut S T h hc).1
  unfold cost at *
  simp only [sum_union hs, sum_add_distrib, mul_add]
  omega

-- Cut on a digit of any internal edge. Crossing edges are a matching.
lemma edge_budget (S : Finset ℕ) (h : ∀ x ∈ S, x < 10^d) (k : ℕ)
    (hk : S.card ≤ 2^k) : cost d S S ≤ 2*k * ∑ x ∈ S, wt d 0 x := by
  induction S using Finset.strongInductionOn generalizing k with
  | _ S ih =>
    by_cases e : ∃ x ∈ S, ∃ y ∈ S, Edge x y
    · obtain ⟨x,hx,y,hy,i,ex,ey⟩ := e
      have eq : dig x i = dig y i + 1 := by rw [ex, step_digit ey]; simp
      let A := S.filter (fun z => dig y i < dig z i)
      let B := S.filter (fun z => ¬ dig y i < dig z i)
      have hU : A ∪ B = S := filter_union_filter_not_eq _ _
      have hD : Disjoint A B := disjoint_left.mpr fun z h₁ h₂ =>
        (mem_filter.mp h₂).2 (mem_filter.mp h₁).2
      have sa : A ⊂ S := by
        refine ⟨filter_subset _ _,fun bad => ?_⟩
        exact lt_irrefl _ (mem_filter.mp (bad hy)).2
      have sb : B ⊂ S := by
        refine ⟨filter_subset _ _,fun bad => ?_⟩
        exact (mem_filter.mp (bad hx)).2 (by omega)
      have ca : A.card < S.card := card_lt_card sa
      have cb : B.card < S.card := card_lt_card sb
      have cc : A.card+B.card = S.card := by rw [← card_union_of_disjoint hD,hU]
      have ha : ∀ z ∈ A, z < 10^d := fun z hz => h z (sa.1 hz)
      have hb : ∀ z ∈ B, z < 10^d := fun z hz => h z (sb.1 hz)
      have hc : ∀ a ∈ A, ∀ b ∈ B, dig b i < dig a i := by
        intro a h₁ b h₂
        exact lt_of_le_of_lt (not_lt.mp (mem_filter.mp h₂).2) (mem_filter.mp h₁).2
      obtain ⟨_,h₁,h₂⟩ := cut A B ha hc
      rw [← hU]
      apply split_cost A B ha hc hD (ih A sa ha k (by omega)) (ih B sb hb k (by omega))
      cases k with
      | zero => simp at hk; omega
      | succ k =>
        rw [pow_succ] at hk
        by_cases c : A.card ≤ 2^k
        · left
          have := ih A sa ha k c
          rw [Nat.mul_succ,add_mul]
          omega
        · right
          have := ih B sb hb k (by omega)
          rw [Nat.mul_succ,add_mul]
          omega
    · unfold cost
      rw [sum_eq_zero fun x hx => sum_eq_zero fun y hy => if_neg fun g => e ⟨x,hx,y,hy,g⟩]
      exact Nat.zero_le _

structure Path (d L : ℕ) (u : ℕ → ℕ) : Prop where
  box : ∀ i ≤ L, u i < 10^d
  inj : ∀ i ≤ L, ∀ j ≤ L, u i = u j → i = j
  step : ∀ i < L, Adj (u i) (u (i+1))
  greedy : ∀ i ≤ L, ∀ y < 10^d, Adj (u i) y → (∀ j ≤ i, u j ≠ y) →
    i < L ∧ u (i+1) ≤ y

structure Base (d L a : ℕ) (u : ℕ → ℕ) : Prop extends Path d L u where
  start : a ≤ L
  zero : u a = 0
  descent : ∀ i < a, ∀ j < a, mass d 0 (u i) = mass d 0 (u j) → i = j

lemma Path.origin (h : Path d L u) : ∃ a, Base d L a u := by
  let T := (range (L+1)).filter (fun i => i = L ∨ u i ≤ u (i+1))
  have hT : T.Nonempty := ⟨L,mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl rfl⟩⟩
  let a := T.min' hT
  have ha : a ≤ L := by have := mem_range.mp (mem_filter.mp (min'_mem T hT)).1; unfold a; omega
  have hf (i : ℕ) (hi : i < a) : u (i+1) < u i := by
    by_contra! he
    exact hi.not_ge (min'_le T i (mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inr he⟩))
  have hfall (i : ℕ) (hi : i < a) :
      mass d 0 (u i) = mass d 0 (u (i+1)) + 1 := by
    have e := hf i hi
    obtain ⟨k,⟨he,hk⟩|⟨he,hk⟩⟩ := h.step i (by omega)
    · exact (e.not_ge (by rw [he]; exact Nat.le_add_right _ _)).elim
    exact rise_mass he hk (h.box _ (by omega)) 0
  have hm (i : ℕ) (hi : i ≤ a) : mass d 0 (u i)+i = mass d 0 (u 0) := by
    induction i with
    | zero => simp
    | succ i ih => have := hfall i hi; specialize ih (by omega); omega
  refine ⟨a,h,ha,?_,fun i hi j hj he => ?_⟩
  · by_contra! hu
    obtain ⟨k,hk⟩ := lower_exists (Nat.pos_of_ne_zero hu)
    obtain ⟨e,ne⟩ := lower hk
    have hlt : u a-10^k < u a := Nat.sub_lt (by omega) (by positivity)
    have ge (i : ℕ) (hi : i ≤ a) : u a ≤ u i := by
      induction hi using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ j hj ih => exact ih.trans (hf j hj).le
    have g := h.greedy a ha (u a-10^k) (hlt.trans (h.box _ ha))
      ⟨k,Or.inr ⟨e,ne⟩⟩ (fun i hi => ne_of_gt (hlt.trans_le (ge i hi)))
    have hh : a = L ∨ u a ≤ u (a+1) := (mem_filter.mp (min'_mem T hT)).2
    omega
  · have := hm i hi.le
    have := hm j hj.le
    omega

def up (a L : ℕ) (u : ℕ → ℕ) (b : ℕ) :=
  (Icc a L).filter fun i => i = L ∨ u i + 10^b ≤ u (i+1)

def down (a L : ℕ) (u : ℕ → ℕ) (b : ℕ) :=
  (Ico a L).filter fun i => u (i+1)+10^b ≤ u i

def R (d a L : ℕ) (u : ℕ → ℕ) (b : ℕ) :=
  ∑ i ∈ up a L u b, wt d b (u i)

lemma Base.budget (h : Base d L a u) (b : ℕ) :
    (∑ i ∈ down a L u b, wt d b (u i)) ≤ 2* R d a L u b := by
  let w := fun i => wt d b (u i)
  have local_step (i : ℕ) (hi : i ∈ Ico a L) :
      2*w (i+1) + (if u (i+1)+10^b ≤ u i then w i else 0) =
      2*w i + (if u i+10^b ≤ u (i+1) then 2*w i else 0) := by
    have hil := (mem_Ico.mp hi).2
    obtain ⟨k,⟨he,hk⟩|⟨he,hk⟩⟩ := h.step i hil
    · have e : mass d b (u (i+1)) = mass d b (u i) + if b ≤ k then 1 else 0 :=
        rise_mass he hk (h.box _ hil) b
      have hp : 0 < (10:ℕ)^k := by positivity
      have hb0 : 0 < (10:ℕ)^b := by positivity
      unfold w wt
      rw [e]
      by_cases hb : b ≤ k
      · have g := Nat.pow_le_pow_right (by decide : 0 < 10) hb
        rw [if_pos hb,pow_succ,if_pos (by omega : u i+10^b ≤ u (i+1)),
          if_neg (by omega : ¬u (i+1)+10^b ≤ u i)]
        omega
      · have g := Nat.pow_lt_pow_right (by decide : 1 < 10) (lt_of_not_ge hb)
        rw [if_neg hb,add_zero,if_neg (by omega : ¬u i+10^b ≤ u (i+1)),
          if_neg (by omega : ¬u (i+1)+10^b ≤ u i)]
    · have e : mass d b (u i) = mass d b (u (i+1)) + if b ≤ k then 1 else 0 :=
        rise_mass he hk (h.box _ hil.le) b
      have hp : 0 < (10:ℕ)^k := by positivity
      have hb0 : 0 < (10:ℕ)^b := by positivity
      unfold w wt
      rw [e]
      by_cases hb : b ≤ k
      · have g := Nat.pow_le_pow_right (by decide : 0 < 10) hb
        rw [if_pos hb,pow_succ,if_pos (by omega : u (i+1)+10^b ≤ u i),
          if_neg (by omega : ¬u i+10^b ≤ u (i+1))]
        omega
      · have g := Nat.pow_lt_pow_right (by decide : 1 < 10) (lt_of_not_ge hb)
        rw [if_neg hb,add_zero,if_neg (by omega : ¬u i+10^b ≤ u (i+1)),
          if_neg (by omega : ¬u (i+1)+10^b ≤ u i)]
  have e := sum_congr (s₁ := Ico a L) rfl local_step
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter,
    ← sum_filter, ← mul_sum] at e
  have he : (∑ i ∈ Ico a L, w (i+1)) + w a = (∑ i ∈ Ico a L, w i) + w L := by
    have w1 := sum_range_add_sum_Ico (fun i => w (i+1)) h.start
    have w2 := sum_range_add_sum_Ico w h.start
    have w3 := (sum_range_succ' w a).symm.trans (sum_range_succ w a)
    have w4 := (sum_range_succ' w L).symm.trans (sum_range_succ w L)
    omega
  have hw : w a ≤ w L := by
    have : w a = 1 := by simp [w, wt, mass, dig, h.zero]
    rw [this]
    unfold w wt
    exact Nat.one_le_pow _ _ (by decide)
  have sub : ((Ico a L).filter fun i => u i+10^b ≤ u (i+1)) ⊆ up a L u b := by
    intro i hi
    obtain ⟨g,e⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Ico.mp g).1,(mem_Ico.mp g).2.le⟩, Or.inr e⟩
  have le := sum_le_sum_of_subset (f:=w) sub
  change (∑ i ∈ down a L u b, w i) ≤ 2*(∑ i ∈ up a L u b, w i)
  unfold down
  omega

def blank (x b : ℕ) : Prop := ∀ j : ℕ, b ≤ j → j < b+3 → dig x j = 0
def claim (x y b : ℕ) : Prop :=
  blank x b ∧ ∃ j : ℕ, b ≤ j ∧ j < b+3 ∧ y = x+10^j

lemma unique (hx : claim x i b) (hy : claim y i b) : x = y := by
  obtain ⟨ex,j,hj,ej,rfl⟩ := hx
  obtain ⟨ey,k,hk,ek,e⟩ := hy
  have h₁ := ex j hj ej
  have h₂ := ey k hk ek
  have eq := congrArg (fun z => dig z j) e
  change dig (x+10^j) j = dig (y+10^k) j at eq
  rw [step_digit (by omega : dig x j ≠ 9),step_digit (by omega : dig y k ≠ 9),
    h₁,ey j hj ej,if_pos rfl] at eq
  split_ifs at eq with he
  · subst k; omega
  · omega

lemma Base.cheaper (h : Base d L a u) (hi : i ∈ up a L u b)
    (hy : y < 10^d) (hg : Adj (u i) y) (hs : y < u i+10^b) :
    ∃ j < i, u j = y := by
  obtain ⟨hi,hup⟩ := mem_filter.mp hi
  obtain ⟨_,hil⟩ := mem_Icc.mp hi
  by_contra! g
  have hn : u i ≠ y := by
    obtain ⟨k,⟨e,-⟩|⟨e,-⟩⟩ := hg <;> have hp : 0 < (10:ℕ)^k := by positivity
    all_goals omega
  have := h.greedy i hil y hy hg (fun j hj => by
    rcases hj.eq_or_lt with hji|hji
    · exact hji ▸ hn
    · exact g j hji)
  omega

lemma Base.paid (h : Base d L a u) (hi : i ∈ up a L u (b+3))
    (hz : blank (u i) b) (hd : b+3 ≤ d) (hj : b ≤ j) (hj' : j < b+3) :
    ∃ t, u t = u i+10^j ∧ (t < a ∨ t ∈ down a L u b) ∧
      mass d 0 (u t) = mass d 0 (u i) + 1 := by
  have hil := (mem_Icc.mp (mem_filter.mp hi).1).2
  have hp : dig (u i) j ≠ 9 := by rw [hz j hj hj']; decide
  have hr := room (h.box i hil) (hj'.trans_le hd) hp
  have hu : Adj (u i) (u i+10^j) := ⟨j, Or.inl ⟨rfl,hp⟩⟩
  obtain ⟨t,ht,eg⟩ := h.cheaper hi hr hu
    (Nat.add_lt_add_left (Nat.pow_lt_pow_right (by decide : 1 < 10) hj') _)
  refine ⟨t, eg, ?_, rise_mass eg hp (h.box _ (by omega)) 0⟩
  by_cases e : t < a
  · exact Or.inl e
  right
  have back : Adj (u t) (u i) := ⟨j, Or.inr ⟨eg,hp⟩⟩
  have g := h.greedy t (by omega) (u i) (h.box i hil) back fun z hz he =>
    (show z ≠ i by omega) (h.inj z (by omega) i hil he)
  have hjb := Nat.pow_le_pow_right (by decide : 0 < 10) hj
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩

noncomputable def fee (d b x y : ℕ) : ℕ := if claim x y b then wt d b y else 0

lemma two_fees (i j : ℕ) (hi : i ∈ down a L u b) (hj : j ∈ down a L u b)
    (he : i ≠ j) (ei : fee d b x (u i) = 2*wt d b x)
    (ej : fee d b x (u j) = 2*wt d b x) :
    4*wt d b x ≤ ∑ t ∈ down a L u b, fee d b x (u t) := by
  have hs : ({i,j} : Finset ℕ) ⊆ down a L u b := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    exact ht.elim (fun e => e.symm ▸ hi) (fun e => e.symm ▸ hj)
  have h := sum_le_sum_of_subset (f:=fun t => fee d b x (u t)) hs
  rw [sum_pair he,ei,ej] at h
  omega

lemma Base.fees (h : Base d L a u) (hi : i ∈ up a L u (b+3))
    (hz : blank (u i) b) (hd : b+3 ≤ d) :
    4*wt d b (u i) ≤ ∑ t ∈ down a L u b, fee d b (u i) (u t) := by
  have hil := (mem_Icc.mp (mem_filter.mp hi).1).2
  have ok (j : ℕ) (hj : b ≤ j) (hj' : j < b+3) (t : ℕ) (ht : u t = u i+10^j) :
      fee d b (u i) (u t) = 2*wt d b (u i) := by
    unfold fee
    rw [if_pos (show claim (u i) (u t) b from ⟨hz,j,hj,hj',ht⟩),ht]
    have e : dig (u i) j ≠ 9 := by rw [hz _ hj hj']; decide
    exact inc e (room (h.box i hil) (by omega) e) hj
  obtain ⟨p,ep,hp,mp⟩ := h.paid hi hz hd le_rfl (by omega)
  obtain ⟨q,eq,hq,mq⟩ := h.paid (j:=b+1) hi hz hd (by omega) (by omega)
  obtain ⟨r,er,hr,mr⟩ := h.paid (j:=b+2) hi hz hd (by omega) (by omega)
  have wp := ok b le_rfl (by omega) p ep
  have wq := ok (b+1) (by omega) (by omega) q eq
  have wr := ok (b+2) (by omega) (by omega) r er
  have hpq : p ≠ q := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 10) (show b < b+1 by omega)
    intro e; subst p; omega
  have hqr : q ≠ r := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 10) (show b+1 < b+2 by omega)
    intro e; subst q; omega
  have hpr : p ≠ r := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 10) (show b < b+2 by omega)
    intro e; subst p; omega
  rcases hp with h₁|h₁
  · exact two_fees q r (hq.resolve_left (fun h₂ => hpq (h.descent _ h₁ _ h₂ (mp.trans mq.symm))))
      (hr.resolve_left (fun h₂ => hpr (h.descent _ h₁ _ h₂ (mp.trans mr.symm)))) hqr wq wr
  · rcases hq with h₂|h₂
    · exact two_fees p r h₁
        (hr.resolve_left (fun h₃ => hqr (h.descent _ h₂ _ h₃ (mq.trans mr.symm)))) hpr wp wr
    · exact two_fees p q h₁ h₂ hpq wp wq

lemma high_weight (x : ℕ) (hd : b+3 ≤ d) :
    wt d (b+3) x ≤ wt d b x ∧ (¬ blank x b → 2*wt d (b+3) x ≤ wt d b x) := by
  have e : mass d b x = (∑ j ∈ Ico b (b+3), dig x j) + mass d (b+3) x :=
    (sum_Ico_consecutive (dig x) (by omega) hd).symm
  unfold wt
  rw [e,pow_add]
  refine ⟨Nat.le_mul_of_pos_left _ (by positivity),fun no => ?_⟩
  unfold blank at no
  push Not at no
  obtain ⟨j,hj,hj',hne⟩ := no
  have h := single_le_sum (f:=dig x) (fun i _ => Nat.zero_le _) (mem_Ico.mpr ⟨hj,hj'⟩)
  exact Nat.mul_le_mul_right _ (show 2^1 ≤ 2^(∑ i ∈ Ico b (b+3), dig x i) from
    Nat.pow_le_pow_right (by decide) (by omega))

lemma Base.no_double (h : Base d L a u) (x : ℕ) :
    (∑ i ∈ up a L u (b+3), fee d b (u i) x) ≤ wt d b x := by
  by_cases he : ∃ i ∈ up a L u (b+3), claim (u i) x b
  · obtain ⟨i,hi,hc⟩ := he
    rw [sum_eq_single_of_mem i hi]
    · exact le_of_eq (if_pos hc)
    intro j hj hne
    exact if_neg (fun he => hne (h.inj _ (mem_Icc.mp (mem_filter.mp hj).1).2 _
        (mem_Icc.mp (mem_filter.mp hi).1).2 (unique he hc)))
  · rw [sum_eq_zero fun i hi => show fee d b (u i) x = 0 from
      if_neg (fun hc => he ⟨i,hi,hc⟩)]
    exact Nat.zero_le _

-- Keep only every third scale. A nonzero digit in the intervening
-- block doubles the weight, and a zero block pays for two earlier falls.
lemma Base.contract (h : Base d L a u) (hd : b+3 ≤ d) :
    4 * R d a L u (b+3) ≤ 3 * R d a L u b := by
  have sub : up a L u (b+3) ⊆ up a L u b := by
    intro i hi
    obtain ⟨g,e⟩ := mem_filter.mp hi
    have := Nat.pow_le_pow_right (by decide : 0 < 10) (show b ≤ b+3 by omega)
    exact mem_filter.mpr ⟨g,by omega⟩
  have local_est (i : ℕ) (hi : i ∈ up a L u (b+3)) :
      8*wt d (b+3) (u i) ≤ 4*wt d b (u i) + ∑ t ∈ down a L u b, fee d b (u i) (u t) := by
    obtain ⟨he,hn⟩ := high_weight (u i) hd
    by_cases hz : blank (u i) b
    · have := h.fees hi hz hd
      omega
    · specialize hn hz
      omega
  have e := sum_le_sum local_est
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm (s:=up a L u (b+3))
    (t:=down a L u b)] at e
  have g := sum_le_sum_of_subset (f:=fun i => wt d b (u i)) sub
  have p := (sum_le_sum (s:=down a L u b) (fun t _ => h.no_double (b:=b) (u t))).trans
    (h.budget b)
  unfold R at *
  omega

lemma Base.lower_bound (h : Base d L a u) (k : ℕ) (hk : 9*k ≤ d) :
    2^k ≤ R d a L u 0 := by
  have le (l : ℕ) (hl : l ≤ k) : 2^l * R d a L u (9*l) ≤ R d a L u 0 := by
    induction l with
    | zero => simp
    | succ l ih =>
      have p := h.contract (b:=9*l) (by omega)
      have q := h.contract (b:=9*l+3) (by omega)
      have r := h.contract (b:=9*l+3+3) (by omega)
      rw [show 9*l+3+3+3 = 9*(l+1) by omega] at r
      rw [pow_succ, mul_assoc]
      exact le_trans (Nat.mul_le_mul_left _ (by omega)) (ih (by omega))
  have hs := h.start
  have he : L ∈ up a L u (9*k) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hs,le_rfl⟩,Or.inl rfl⟩
  have hpos : 0 < R d a L u (9*k) := by
    exact lt_of_lt_of_le (show 0 < wt d (9*k) (u L) from by unfold wt; positivity)
      (single_le_sum (f:=fun i => wt d (9*k) (u i)) (fun i _ => Nat.zero_le _) he)
  exact le_trans (Nat.le_mul_of_pos_right _ hpos) (le k le_rfl)

def post (a L : ℕ) (u : ℕ → ℕ) := (Icc a L).image u

lemma Base.total (h : Base d L a u) :
    (∑ x ∈ post a L u, wt d 0 x) ≤ 3*R d a L u 0 := by
  have inj : Set.InjOn u ↑(Icc a L) := fun i hi j hj =>
    h.inj i (mem_Icc.mp hi).2 j (mem_Icc.mp hj).2
  have cov : Icc a L ⊆ up a L u 0 ∪ down a L u 0 := by
    intro i hi
    obtain ⟨ha,hL⟩ := mem_Icc.mp hi
    by_cases e : i = L
    · exact mem_union_left _ (mem_filter.mpr ⟨hi, Or.inl e⟩)
    have hn : u i ≠ u (i+1) := fun eq =>
      (show i ≠ i+1 by omega) (h.inj i hL _ (by omega) eq)
    simp only [up, down, mem_union, mem_filter, mem_Ico, mem_Icc, pow_zero]
    omega
  have e := sum_le_sum_of_subset (f:=fun i => wt d 0 (u i)) cov
  have g := sum_union_inter (s₁:=up a L u 0) (s₂:=down a L u 0) (f:=fun i => wt d 0 (u i))
  have p := h.budget 0
  unfold post R at *
  rw [sum_image inj]
  omega

lemma Base.digit_cost (h : Base d L a u) (hi : i ∈ up a L u 0) :
    mass d 0 (u i) * wt d 0 (u i) ≤ 9*wt d 0 (u i) +
      9 * ∑ y ∈ post a L u, if Edge (u i) y then wt d 0 (u i) else 0 := by
  let x := u i
  let J := (Ico 0 d).filter fun j => 0 < dig x j
  let f := fun j => x-10^j
  have hm : mass d 0 x ≤ 9*J.card := by
    calc
      _ = ∑ j ∈ J, dig x j := by
        symm
        unfold J mass
        exact sum_subset (filter_subset _ _) fun j hj hj' => by
          simp only [mem_filter, hj,true_and, not_lt] at hj'
          exact Nat.eq_zero_of_le_zero hj'
      _ ≤ ∑ _j ∈ J, 9 := sum_le_sum fun j _ =>
        Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide : 0 < 10))
      _ = _ := by simp [mul_comm]
  have inj : Set.InjOn f ↑J := by
    intro j hj k hk he
    have ej := (lower (mem_filter.mp hj).2).1
    have ek := (lower (mem_filter.mp hk).2).1
    apply (pow_right_strictMono₀ (show 1 < (10:ℕ) by decide)).injective
    unfold f at he
    rw [he] at ej
    exact Nat.add_left_cancel (ej.symm.trans ek)
  let S := (post a L u).filter (Edge x)
  have hil := (mem_Icc.mp (mem_filter.mp hi).1).2
  have aux (y : ℕ) (hy : y ∈ J.image f \ S) :
      ∃ j < a, u j = y ∧ mass d 0 x = mass d 0 (u j) + 1 := by
    obtain ⟨g,hn⟩ := mem_sdiff.mp hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp g
    obtain ⟨eq,ed⟩ := lower (mem_filter.mp hk).2
    have base : x < 10^d := h.box i hil
    have hlt : f k ≤ x := Nat.sub_le _ _
    have e : Edge x (f k) := ⟨k,eq,ed⟩
    obtain ⟨j,hj,ej⟩ := h.cheaper hi (hlt.trans_lt base)
      ⟨k,Or.inr ⟨eq,ed⟩⟩ (lt_of_le_of_lt hlt (by unfold x; simp))
    refine ⟨j,?_,ej,?_⟩
    · by_contra! bad
      exact hn (mem_filter.mpr ⟨mem_image.mpr ⟨j,mem_Icc.mpr ⟨bad,by omega⟩,ej⟩,e⟩)
    · rw [ej]
      exact rise_mass eq ed base 0
  have cap : (J.image f \ S).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨j,hj,ej,mj⟩ := aux y hy
    obtain ⟨k,hk,ek,mk⟩ := aux z hz
    have := h.descent j hj k hk (by omega)
    subst k
    exact ej.symm.trans ek
  have hcard : J.card ≤ 1+S.card := by
    have e := card_sdiff_add_card_inter (J.image f) S
    have g := card_le_card (inter_subset_right (s₁:=J.image f) (s₂:=S))
    rw [card_image_of_injOn inj] at e
    omega
  rw [← sum_filter,sum_const,smul_eq_mul]
  change mass d 0 x * wt d 0 x ≤ 9*wt d 0 x + 9*(S.card*wt d 0 x)
  have e : mass d 0 x ≤ 9 + 9*S.card := by omega
  simpa only [add_mul,mul_assoc] using Nat.mul_le_mul_right (wt d 0 x) e

lemma Base.average (h : Base d L a u) (k : ℕ) (hk : L+1 ≤ 2^k) :
    (∑ i ∈ up a L u 0, mass d 0 (u i) * wt d 0 (u i)) ≤
      (9+54*k)*R d a L u 0 := by
  have e := sum_le_sum (s:=up a L u 0) fun i hi => h.digit_cost hi
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at e
  have inj : Set.InjOn u ↑(up a L u 0) := fun i hi j hj =>
    h.inj i (mem_Icc.mp (mem_filter.mp hi).1).2 j (mem_Icc.mp (mem_filter.mp hj).1).2
  have s : (up a L u 0).image u ⊆ post a L u :=
    image_mono u (filter_subset _ _)
  have ce := sum_le_sum_of_subset (f:=fun x =>
    ∑ y ∈ post a L u, if Edge x y then wt d 0 x else 0) s
  rw [sum_image inj] at ce
  have hb : ∀ x ∈ post a L u, x < 10^d := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact h.box _ (mem_Icc.mp hi).2
  have small : (post a L u).card ≤ 2^k := by
    apply card_image_le.trans
    rw [Nat.card_Icc]
    omega
  have q := ce.trans ((edge_budget _ hb k small).trans (Nat.mul_le_mul_left _ h.total))
  unfold R at *
  exact e.trans (by nlinarith only [q])

-- Tangent inequality at m = k, with integer exponents.
lemma tangent (m k : ℕ) :
    (k+1)*2^m ≤ m*2^m + 2^k := by
  rcases lt_or_ge k m with h|h
  · exact (Nat.mul_le_mul_right (2^m) h).trans (Nat.le_add_right _ _)
  have e : k-m+1 ≤ (2:ℕ)^(k-m) := Nat.lt_two_pow_self
  calc
    _ = m*2^m + (k-m+1)*2^m := by rw [← add_mul, show m+(k-m+1) = k+1 by omega]
    _ ≤ m*2^m + 2^(k-m)*2^m := Nat.add_le_add_left (Nat.mul_le_mul_right _ e) _
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel h]

lemma Base.upper_bound (h : Base d L a u) (k : ℕ) (hk : L+1 ≤ 2^k) :
    R d a L u 0 ≤ 2^(9+55*k) := by
  let z := 9+54*k
  have e := sum_le_sum (s:=up a L u 0) fun i _ => tangent (mass d 0 (u i)) z
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at e
  have hs : (up a L u 0).card ≤ 2^k := by
    apply (card_le_card (filter_subset _ _)).trans
    rw [Nat.card_Icc]
    omega
  have g := h.average k hk
  rw [show 9+55*k = k+z by unfold z;omega, pow_add]
  apply le_trans _ (Nat.mul_le_mul_right (2^z) hs)
  change (z+1)*R d a L u 0 ≤ (∑ i ∈ up a L u 0, mass d 0 (u i) * wt d 0 (u i)) +
    (up a L u 0).card * 2^z at e
  rw [add_mul,one_mul] at e
  change _ ≤ z*R d a L u 0 at g
  omega

lemma Path.terminal (h : Path d L u) : d ≤ L := by
  let x := u L
  have hh (j : ℕ) (hj : j ∈ range d) : ∃ i < L, u i = x + 10^j ∨ x = u i + 10^j := by
    have hx := h.box L le_rfl
    have aux (y : ℕ) (hy : y < 10^d) (he : Adj x y) (hne : x ≠ y) : ∃ i < L, u i = y := by
      by_contra! g
      have hg := h.greedy L le_rfl _ hy he fun i hi => by
        rcases hi.eq_or_lt with rfl|e
        · exact hne
        · exact g _ e
      omega
    have hp : 0 < (10:ℕ)^j := by positivity
    by_cases hd : dig x j = 9
    · obtain ⟨e,ne⟩ := lower (by omega : 0 < dig x j)
      obtain ⟨i,hi,hi'⟩ := aux (x-10^j) ((Nat.sub_le _ _).trans_lt hx)
        ⟨j,Or.inr ⟨e,ne⟩⟩ (by omega)
      exact ⟨i,hi,Or.inr (by rw [hi']; exact e)⟩
    · obtain ⟨i,hi,hi'⟩ := aux (x+10^j) (room hx (mem_range.mp hj) hd)
        ⟨j,Or.inl ⟨rfl,hd⟩⟩ (by omega)
      exact ⟨i,hi,Or.inl hi'⟩
  choose! f hf hg using hh
  rw [← card_range d, ← card_range L]
  refine card_le_card_of_injOn f (fun i hi => mem_range.mpr (hf i hi)) ?_
  intro i hi j hj e
  have a := hg i hi
  have b := hg j hj
  rw [e] at a
  have hp : 0 < (10:ℕ)^i := by positivity
  have hq : 0 < (10:ℕ)^j := by positivity
  have he : (10:ℕ)^i = 10^j := by omega
  exact (pow_right_strictMono₀ (show 1 < (10:ℕ) by decide)).injective he

theorem growth (h : Path d L u) : 2^d ≤ (L+1)^600 := by
  obtain ⟨a,g⟩ := h.origin
  let k := Nat.log 2 (L+1)
  have hl : 2^k ≤ L+1 := Nat.pow_log_le_self 2 (by omega)
  have hu : L+1 < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hd : d ≤ k*600 := by
    by_cases hk : 6 ≤ k
    · have e := (g.lower_bound (d/9) (by omega)).trans (g.upper_bound (k+1) hu.le)
      have hp := (pow_right_strictMono₀ (show 1 < (2:ℕ) by decide)).le_iff_le.mp e
      omega
    · have hp := h.terminal
      have e : L+1 < 64 := hu.trans_le (show 2^(k+1) ≤ 2^6 from
        Nat.pow_le_pow_right (by decide) (by omega))
      by_cases hk' : k = 0
      · rw [hk'] at hu; norm_num at hu; omega
      · omega
  calc
    _ ≤ (2:ℕ)^(k*600) := Nat.pow_le_pow_right (by decide) hd
    _ = (2^k)^600 := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left hl _

end DecimalScan

theorem OMA.solution : OMA.R_oeis_a261725_R2_H2_R2.H1 := by
  intro d u L h
  obtain ⟨b,i,s,g⟩ := h
  exact (DecimalScan.growth (d:=d) (L:=L) (u:=u) ⟨b,i,s,g⟩).trans
    (Nat.pow_le_pow_right (by omega) (by decide))

