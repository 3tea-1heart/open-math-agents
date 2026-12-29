import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R3
import Mathlib
/-!
For an n-vertex simple graph admitting the labelling in H2, some set of
⌊n/2⌋ vertices induces at most n²/50 edges.

For n > 0, merge label 0 into the hub and normalize the masses to total 10.
We prove by contradiction that some selection of mass 5 costs at most 2.
Two complementary rows of words give two selections. Choosing columns
using diagonally opposite cells bounds their combined cost. Seven
quadratic identities rule out the remaining cases. Scale to the required
integer size and move weight between vertices until all weights are binary.

The parent file attributes the inequality to J. Nunez Gallego-Albertos,
“The inertia structure of sparse halves”, companion 03. We have not seen
that work. No priority or novelty is claimed.
Written by an AI model (GPT-6.3 Astra).
-/

namespace OMA.PairedHalves
open Finset SimpleGraph
noncomputable section

abbrev Lab := Fin 7 ⊕ Fin 8
abbrev Vec := Fin 8 → ℝ

def label (i : Fin 16) : Lab :=
  if h : i.val < 8 then .inl ⟨i.val - 1, by omega⟩
  else .inr ⟨i.val - 8, by omega⟩

def forward : Lab → Lab → Bool
  | .inl i, .inl j => decide (i.val % 2 = 1 ∧ j.val = i.val + 1)
  | .inl i, .inr j => if i.val = 0 then true else
      decide (j.val.testBit ((i.val-1)/2) = decide ((i.val-1)%2=1))
  | .inr _, _ => false

def table (i j:Fin 16):Bool:=
 if i.val=0 ∨ j.val=0 then false
 else if i.val=1 then decide (8 ≤ j.val)
 else if j.val=1 then decide (8 ≤ i.val)
 else if i.val<8 then
  if j.val<8 then decide ((i.val-2)/2=(j.val-2)/2 ∧ (i.val-2)%2≠(j.val-2)%2)
  else decide (((j.val-8).testBit ((i.val-2)/2))=decide ((i.val-2)%2=1))
 else if j.val<8 then decide (((i.val-8).testBit ((j.val-2)/2))=decide ((j.val-2)%2=1))
 else false

def cost {V : Type} [Fintype V] (K : V → V → Bool) (x : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if K i j then x i * x j else 0

def Half : Prop := ∀ c : Lab → ℝ, (∀ i, 0 ≤ c i) → ∑ i, c i = 10 →
  ∃ x : Lab → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ c i) ∧ ∑ i, x i = 5 ∧ cost forward x ≤ 2

def mass (w : Vec) := ∑ i, w i
def part (s : Fin 8 → Bool) (w : Vec) := ∑ i, if s i then w i else 0

structure Pair where
  a : ℝ
  b : ℝ
  s : Fin 8 → Bool
  pos : 0 ≤ b
  ord : b ≤ a

def Can (P : Pair) (w : Vec) (x e : ℝ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ a ≤ P.a ∧ 0 ≤ b ∧ b ≤ P.b ∧ a+b=x ∧
    a*b + a*(mass w - part P.s w) + b*part P.s w ≤ e

def Bad (h : ℝ) (P Q R : Pair) (w : Vec) : Prop :=
  0 ≤ h ∧ (∀ i, 0 ≤ w i) ∧ h+P.a+P.b+Q.a+Q.b+R.a+R.b+mass w=10 ∧
  ∀ (y : Vec), (∀ i, 0 ≤ y i ∧ y i ≤ w i) →
    ∀ g x z t e f l : ℝ, 0 ≤ g → g ≤ h → Can P y x e → Can Q y z f → Can R y t l →
      g+x+z+t+mass y=5 → 2 < g*mass y+e+f+l

def avg (p _b u v W r : ℝ) :=
  2*p*((5-p-u-v)-r)+u*W+v*((5-p-u-v)+(W-r))-8

def Rows (p b u v W r m : ℝ) : Prop :=
  m ≤ 5-p-u-v ∧ r ≤ m ∧
  2 < p*(5-p-u-v-m)+(u+v)*(5-p-u-v)/2 ∧
  2 < b*(m-r)+(u+v)*(W-r)/2

def Primary (p b u v W r m : ℝ) : Prop :=
  1 ≤ b → Rows p b u v W r m ∧ (1 ≤ r → 2 ≤ p*r →
    2*(p-b)*(m-r) < avg p b u v W r)

theorem host_edges : ∀ i j, table i j = true →
    forward (label i) (label j) = true ∨ forward (label j) (label i) = true := by decide

theorem no_loop : ∀ i, forward (label i) (label i) = false := by decide

section
variable {V : Type} [Fintype V] [DecidableEq V]

def move (x : V → ℝ) (i j : V) (t : ℝ) (v : V) :=
  x v + (if i = v then t else 0) - (if j = v then t else 0)

theorem move_sum (x : V → ℝ) (i j : V) (t : ℝ) :
    ∑ v, move x i j t v = ∑ v, x v := by
  simp [move, sum_sub_distrib, sum_add_distrib]

theorem move_dot (x y : V → ℝ) (i j : V) (t : ℝ) :
    ∑ v, move x i j t v * y v = ∑ v, x v * y v + t*y i - t*y j := by
  simp [move, sub_mul, add_mul, ite_mul, sum_sub_distrib, sum_add_distrib]

def links (K : V → V → Bool) (x : V → ℝ) (v : V) : ℝ :=
  ∑ u, x u * (if K v u then 1 else 0)

def slope (K : V → V → Bool) (x : V → ℝ) (v : V) :=
  links K x v + links (flip K) x v

omit [DecidableEq V] in
theorem split_cost (K : V → V → Bool) (x : V → ℝ) :
    cost K x = ∑ v, x v * links K x v := by
  simp [cost, links, mul_sum, mul_ite]

theorem move_links (K : V → V → Bool) (x : V → ℝ) (i j : V) (t : ℝ) (v : V) :
    links K (move x i j t) v = links K x v +
      t*(if K v i then 1 else 0) - t*(if K v j then 1 else 0) :=
  move_dot _ (fun u => if K v u then 1 else 0) _ _ _

theorem move_cross (K : V → V → Bool) (x : V → ℝ) (i j : V) (t : ℝ) :
    ∑ v, x v * links K (move x i j t) v =
      cost K x + t*links (flip K) x i - t*links (flip K) x j := by
  rw [split_cost]
  simp only [move_links, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  simp only [links, flip, mul_sum, mul_left_comm t]
  rfl

theorem move_decr (K : V → V → Bool) (hl : ∀ i, K i i = false) (x : V → ℝ)
    (i j : V) (hs : slope K x i ≤ slope K x j) (t : ℝ) (ht : 0 ≤ t) :
    cost K (move x i j t) ≤ cost K x := by
  rw [split_cost, move_dot, move_cross, move_links, move_links, hl, hl]
  have hi : (0:ℝ) ≤ if K i j then 1 else 0 := by split <;> norm_num
  have hj : (0:ℝ) ≤ if K j i then 1 else 0 := by split <;> norm_num
  simp only [Bool.false_eq_true, if_false, mul_zero]
  unfold slope at hs
  linarith only [mul_le_mul_of_nonneg_left hs ht, mul_nonneg (sq_nonneg t) hi,
    mul_nonneg (sq_nonneg t) hj]


def interior (x : V → ℝ) : Finset V := univ.filter fun v => 0 < x v ∧ x v < 1

theorem fractional_pair {x : V → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    {k : ℕ} (ht : ∑ i, x i = (k : ℝ)) {i : V} (hi : i ∈ interior x) :
    ∃ j ∈ interior x, i ≠ j := by
  by_contra! hn
  let T := univ.filter fun v => x v = 1
  have hi' := (mem_filter.mp hi).2
  have eq (v : V) : x v = (if v ∈ T then 1 else 0) + (if i = v then x i else 0) := by
    by_cases e : i = v
    · subst v
      simp [T, hi'.2.ne]
    by_cases a : x v = 1
    · simp [T, a, e]
    have b : x v = 0 := by
      by_contra ne
      exact e (hn v (mem_filter.mpr ⟨mem_univ _, (hx v).1.lt_of_ne (Ne.symm ne),
        (hx v).2.lt_of_ne a⟩))
    simp [T, b, e]
  have z : (T.card : ℝ) + x i = k := by
    conv_rhs => rw [← ht, sum_congr rfl (fun v _ => eq v)]
    simp [sum_add_distrib]
  have h₁ : T.card < k := by exact_mod_cast (show (T.card : ℝ) < k by linarith)
  have h₂ : k < T.card + 1 := by exact_mod_cast (show (k : ℝ) < T.card + 1 by linarith)
  omega

theorem transfer (K : V → V → Bool) (hl : ∀ i, K i i = false)
    {x : V → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    {i j : V} (hi : i ∈ interior x) (hj : j ∈ interior x) (ne : i ≠ j)
    (hs : slope K x i ≤ slope K x j) :
    ∃ y : V → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ (∑ v, y v) = ∑ v, x v ∧
      cost K y ≤ cost K x ∧ (interior y).card < (interior x).card := by
  let t := min (1-x i) (x j)
  have ht : 0 ≤ t := le_min (sub_nonneg.mpr (hx i).2) (hx j).1
  have hu : t ≤ 1-x i := min_le_left _ _
  have hv : t ≤ x j := min_le_right _ _
  let y := move x i j t
  have yi : y i = x i + t := by simp [y, move, ne.symm]
  have yj : y j = x j - t := by simp [y, move, ne]
  have yo (v : V) (a : i ≠ v) (b : j ≠ v) : y v = x v := by simp [y, move, a, b]
  refine ⟨y, ?_, move_sum _ _ _ _, move_decr K hl _ _ _ hs t ht, card_lt_card ?_⟩
  · intro v
    by_cases a : i = v
    · rw [← a, yi]; constructor <;> linarith [(hx i).1]
    by_cases b : j = v
    · rw [← b, yj]; constructor <;> linarith [(hx j).2]
    rw [yo v a b]; exact hx v
  · constructor
    · intro v h
      by_cases a : i = v
      · exact a ▸ hi
      by_cases b : j = v
      · exact b ▸ hj
      exact mem_filter.mpr ⟨mem_univ _, (yo v a b) ▸ (mem_filter.mp h).2⟩
    · intro h
      rcases le_total (1-x i) (x j) with e|e
      · rw [show t = 1-x i from min_eq_left e] at yi
        linarith [(mem_filter.mp (h hi)).2.2]
      · rw [show t = x j from min_eq_right e] at yj
        linarith [(mem_filter.mp (h hj)).2.1]

theorem round_counts (K : V → V → Bool) (hl : ∀ i, K i i = false)
    (x : V → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (k : ℕ) (ht : ∑ i, x i = (k : ℝ)) :
    ∃ T : Finset V, T.card = k ∧ cost K (fun i => if i ∈ T then 1 else 0) ≤ cost K x := by
  by_cases h : (interior x).Nonempty
  · obtain ⟨i,hi⟩ := h
    obtain ⟨j,hj,ne⟩ := fractional_pair hx ht hi
    have step : ∃ y : V → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ (∑ v, y v) = ∑ v, x v ∧
        cost K y ≤ cost K x ∧ (interior y).card < (interior x).card := by
      rcases le_total (slope K x i) (slope K x j) with a|a
      · exact transfer K hl hx hi hj ne a
      · exact transfer K hl hx hj hi ne.symm a
    obtain ⟨y,hy,he,hc,hd⟩ := step
    obtain ⟨T,hT,hb⟩ := round_counts K hl y hy k (he.trans ht)
    exact ⟨T,hT,hb.trans hc⟩
  · let T := univ.filter fun i => x i = 1
    have eq : (fun i => if i ∈ T then (1:ℝ) else 0) = x := by
      funext i
      by_cases e : x i = 1
      · simp [T,e]
      have z : x i = 0 := by
        by_contra ne
        exact h ⟨i, mem_filter.mpr ⟨mem_univ _, (hx i).1.lt_of_ne (Ne.symm ne), (hx i).2.lt_of_ne e⟩⟩
      simp [T,z]
    refine ⟨T,?_,by rw [eq]⟩
    have hc : (T.card : ℝ) = k := by
      rw [← ht, ← eq]
      simp
    exact_mod_cast hc
termination_by (interior x).card
decreasing_by exact hd

end
section
variable {V : Type} [Fintype V]

def totals (f : V → Lab) (x : V → ℝ) (a : Lab) :=
  ∑ i ∈ univ.filter (fun i => f i = a), x i

theorem total_sum (f : V → Lab) (x : V → ℝ) :
    ∑ a, totals f x a = ∑ i, x i :=
  sum_fiberwise univ f x

theorem total_cost (f : V → Lab) (x : V → ℝ) :
    cost (fun i j => forward (f i) (f j)) x = cost forward (totals f x) := by
  unfold cost
  rw [← sum_fiberwise univ f (fun i => ∑ j, if forward (f i) (f j) then x i*x j else 0)]
  apply sum_congr rfl
  intro a _
  unfold totals
  simp only [sum_mul]
  simp only [mul_sum, ite_sum_zero]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← sum_fiberwise univ f (fun j => if forward (f i) (f j) then x i*x j else 0)]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro j hj
  rw [(mem_filter.mp hi).2, (mem_filter.mp hj).2]

theorem realize (f : V → Lab) (y : Lab → ℝ)
    (hy : ∀ a, 0 ≤ y a ∧ y a ≤ totals f (fun _ => 1) a) :
    ∃ x : V → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ totals f x = y := by
  let n := totals f (fun _ => 1)
  let x := fun i => y (f i) / n (f i)
  refine ⟨x, fun i => ?_, ?_⟩
  · obtain ⟨a,b⟩ := hy (f i)
    show 0 ≤ y (f i) / n (f i) ∧ y (f i) / n (f i) ≤ 1
    have c : 0 ≤ n (f i) := a.trans b
    refine ⟨div_nonneg a c, ?_⟩
    rcases c.eq_or_lt with e|e
    · rw [← e, div_zero]; norm_num
    exact (div_le_one e).mpr b
  · funext a
    have e : totals f x a = n a * (y a / n a) := by
      change _ = (∑ i ∈ univ.filter (fun i => f i = a), (1:ℝ)) * _
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      simp only [x,(mem_filter.mp hi).2,one_mul]
    rw [e]
    rcases ((hy a).1.trans (show y a ≤ n a from (hy a).2)).eq_or_lt with h|h
    · have z := le_antisymm (show y a ≤ 0 from (hy a).2.trans h.ge) (hy a).1
      rw [z,zero_div,mul_zero]
    exact mul_div_cancel₀ _ h.ne'

theorem scale_half (hh : Half) (f : V → Lab) :
    ∃ x : V → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      ∑ i, x i = ((Fintype.card V / 2 : ℕ) : ℝ) ∧
      50 * cost (fun i j => forward (f i) (f j)) x ≤ (Fintype.card V : ℝ)^2 := by
  let n : ℝ := Fintype.card V
  let k : ℝ := (Fintype.card V / 2 : ℕ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have kn : 2*k ≤ n := by
    unfold k n
    exact_mod_cast (show 2*(Fintype.card V/2) ≤ Fintype.card V by omega)
  by_cases hn : n = 0
  · have z : k = 0 := by linarith
    refine ⟨fun _ => 0, fun _ => by norm_num, ?_, ?_⟩
    · simpa only [sum_const_zero] using z.symm
    · simp [cost]
  have hn' : 0 < n := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hn)
  let a := totals f (fun _ => 1)
  have ha (i) : 0 ≤ a i := sum_nonneg fun _ _ => zero_le_one
  let c := fun i => 10 * a i / n
  have hc : ∑ i, c i = 10 := by
    simp only [c, div_eq_mul_inv, ← sum_mul, ← mul_sum, a, total_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
    rw [← div_eq_mul_inv]
    exact mul_div_cancel_right₀ _ hn
  obtain ⟨z,hz,hs,he⟩ := hh c (fun i => div_nonneg (mul_nonneg (by norm_num) (ha i)) hn'.le) hc
  let y := fun i => k/5 * z i
  have hy (i) : 0 ≤ y i ∧ y i ≤ a i := by
    have kt : 0 ≤ k/5 := by positivity
    refine ⟨mul_nonneg kt (hz i).1, (mul_le_mul_of_nonneg_left (hz i).2 kt).trans ?_⟩
    unfold c
    rw [← mul_div_assoc, div_le_iff₀ hn']
    linarith only [mul_le_mul_of_nonneg_right kn (ha i)]
  obtain ⟨x,hx,eq⟩ := realize f y hy
  refine ⟨x,hx,?_,?_⟩
  · rw [← total_sum f,eq]
    change ∑ i, k/5*z i = k
    rw [← mul_sum,hs]; ring
  · rw [total_cost,eq]
    have ec : cost forward y = (k/5)^2 * cost forward z := by
      unfold cost
      simp only [mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      unfold y
      split <;> ring
    rw [ec]
    change _ ≤ n^2
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (k/5)),
      pow_le_pow_left₀ (show 0 ≤ 2*k by positivity) kn 2]

end

section
variable {V : Type} [Fintype V] [DecidableEq V]

theorem induced_bound (G : SimpleGraph V) (K : V → V → Bool)
    (he : ∀ i j, G.Adj i j → K i j = true ∨ K j i = true) (T : Finset V) :
    ((G.induce (T : Set V)).edgeSet.ncard : ℝ) ≤
      cost K (fun i => if i ∈ T then 1 else 0) := by
  classical
  let S := (univ : Finset (↥T × ↥T)).filter fun p => K p.1 p.2
  let g : ↥T × ↥T → Sym2 ↥T := fun p => s(p.1,p.2)
  have sub : (G.induce (T : Set V)).edgeSet ⊆ g '' (S : Set (↥T × ↥T)) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro h
      rcases he x y h with a|a
      · exact ⟨(x,y), mem_filter.mpr ⟨mem_univ _,a⟩,rfl⟩
      · exact ⟨(y,x), mem_filter.mpr ⟨mem_univ _,a⟩,Sym2.eq_swap⟩
  have b : (G.induce (T : Set V)).edgeSet.ncard ≤ S.card := by
    simpa only [Set.ncard_coe_finset] using (Set.ncard_le_ncard sub).trans (Set.ncard_image_le)
  apply le_trans (Nat.cast_le.mpr b)
  have eq : (S.card : ℝ) = ∑ i ∈ T, ∑ j ∈ T, if K i j then (1:ℝ) else 0 := by
    calc
      _ = ∑ p : ↥T × ↥T, if K p.1 p.2 then (1:ℝ) else 0 := by
        rw [← sum_filter]; simp [S]
      _ = _ := by
        rw [Fintype.sum_prod_type]
        conv_rhs => rw [← sum_attach T (fun i => ∑ j ∈ T, if K i j then (1:ℝ) else 0)]
        apply sum_congr rfl
        intro i _
        exact sum_attach T (fun j => if K i j then (1:ℝ) else 0)
  rw [eq]
  apply le_of_eq
  unfold cost
  rw [← sum_subset (subset_univ T) (f := fun i => ∑ j,
    if K i j then (if i ∈ T then (1:ℝ) else 0) * (if j ∈ T then 1 else 0) else 0)
    (fun i _ h => by simp [h])]
  apply sum_congr rfl
  intro i hi
  rw [← sum_subset (subset_univ T) (f := fun j =>
    if K i j then (if i ∈ T then (1:ℝ) else 0) * (if j ∈ T then 1 else 0) else 0)
    (fun j _ h => by simp [h])]
  exact sum_congr rfl fun j hj => by simp [hi,hj]

end

theorem certI1 {A B C D E F h W r : ℝ}
    (ew : W=10-A-B-C-D-E-F-h) (er : r=5-A-(C+E+h))
    (hli : (0:ℝ) < A*r-(A-C)*D-(A-E)*F-2)
    (ham : (0:ℝ) < avg A B D F W r-2*(A-B)*(4-2*(5-W)-r))
    (haa : (0:ℝ) < avg A B D F W r)
    (s3 : (0:ℝ) ≤ A-B)
    (s4 : (0:ℝ) ≤ A-1)
    (s5 : (0:ℝ) ≤ C-D)
    (s6 : (0:ℝ) ≤ B-(5-W))
    (s7 : (0:ℝ) ≤ A-C)
    (s8 : (0:ℝ) ≤ D)
    (s9 : (0:ℝ) ≤ D-F)
    (s10 : (0:ℝ) ≤ C-E)
    (s11 : (0:ℝ) ≤ F)
    (s12 : (0:ℝ) ≤ 2-r)
    (s13 : (0:ℝ) ≤ 2*F-1)
    (s14 : (0:ℝ) ≤ h)
    (s15 : (0:ℝ) ≤ 4-W)
    (s16 : (0:ℝ) ≤ r-1)
    (s17 : (0:ℝ) ≤ 2*A+r-4)
    (s18 : (0:ℝ) ≤ 2*(C+E+h)+r-4)
    : False := by
  have ep := (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos (mul_pos (by norm_num : (0:ℝ) < 74) hli)
           (add_pos (mul_pos (by norm_num : (0:ℝ) < 7) ham)
             (mul_pos (by norm_num : (0:ℝ) < 9) haa)))
         (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) (mul_nonneg s3 s4))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (mul_nonneg s5 s6))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 36) (mul_nonneg s7 s8)))))
       (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 22) (mul_nonneg s7 s9))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg s10 s11))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (mul_nonneg s10 s12))))
         (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (mul_nonneg s10 s13))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 40) (mul_nonneg s11 s14))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (mul_nonneg s11 s15))))))
     (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (mul_nonneg s14 s12))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (mul_nonneg s14 s16))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 28) (mul_nonneg s15 s15))))
         (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 28) (mul_nonneg s15 s16))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (mul_nonneg s15 s4))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 14) (mul_nonneg s15 s6)))))
       (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg s15 s9))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 30) (mul_nonneg s12 s12))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 22) (mul_nonneg s12 s9))))
         (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 40) (mul_nonneg s4 s13))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 14) (mul_nonneg s17 s13)))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (mul_nonneg s18 s6))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (mul_nonneg s6 s9)))))))
  apply (ne_of_gt ep)
  have eh : h = 5-A-C-E-r := by linarith only [er]
  have et : W = 5-B-D-F+r := by linarith only [ew,er]
  unfold avg
  rw [et,eh]
  ring

theorem certI2 {A B C D E F h W r : ℝ}
    (ew : W=10-A-B-C-D-E-F-h) (er : r=5-A-(C+E+h))
    (hli : (0:ℝ) < A*r-(A-C)*D-(A-E)*F-2)
    (ham : (0:ℝ) < avg A B D F W r-2*(A-B)*(4-2*(5-W)-r))
    (haa : (0:ℝ) < avg A B D F W r)
    (s3 : (0:ℝ) ≤ A-B)
    (s4 : (0:ℝ) ≤ C-D)
    (s5 : (0:ℝ) ≤ A+2*r-4)
    (s6 : (0:ℝ) ≤ 3-2*B)
    (s7 : (0:ℝ) ≤ E-F)
    (s8 : (0:ℝ) ≤ h)
    (s9 : (0:ℝ) ≤ 1-2*F)
    (s10 : (0:ℝ) ≤ A-C)
    (s11 : (0:ℝ) ≤ C-E)
    (s12 : (0:ℝ) ≤ 4-W)
    (s13 : (0:ℝ) ≤ r-1)
    (s14 : (0:ℝ) ≤ D-F)
    (s15 : (0:ℝ) ≤ F)
    (s16 : (0:ℝ) ≤ 11-5*(C+E+h))
    (s17 : (0:ℝ) ≤ 2-r)
    (s18 : (0:ℝ) ≤ A-1)
    (s19 : (0:ℝ) ≤ 2*(C+E+h)+r-4)
    (s20 : (0:ℝ) ≤ 2*A+r-4)
    (s21 : (0:ℝ) ≤ B-1)
    (s22 : (0:ℝ) ≤ (C+E+h)+2*r-4)
    (s23 : (0:ℝ) ≤ B-(5-W))
    : False := by
  have ep := (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos (add_pos (mul_pos (by norm_num : (0:ℝ) < 71) hli)
             (mul_pos (by norm_num : (0:ℝ) < 35) ham))
           (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0:ℝ) < 35) haa)
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 66) (mul_nonneg s3 s3))))
         (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 20) (mul_nonneg s4 s5))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (mul_nonneg s4 s6)))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg s7 s7))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg s7 s8)))))
       (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 22) (mul_nonneg s7 s9))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 1) (mul_nonneg s10 s11)))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1) (mul_nonneg s10 s8))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 48) (mul_nonneg s10 s12))))
         (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 41) (mul_nonneg s10 s13))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 41) (mul_nonneg s10 s5)))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 23) (mul_nonneg s10 s14))
             (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 28) (mul_nonneg s10 s6))
               (mul_nonneg (by norm_num : (0:ℝ) ≤ 24) (mul_nonneg s11 s15)))))))
     (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (mul_nonneg s11 s5))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 1) (mul_nonneg s15 s8)))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (mul_nonneg s15 s12))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 19) (mul_nonneg s15 s16))))
         (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (mul_nonneg s15 s14))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 19) (mul_nonneg s15 s9)))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 10) (mul_nonneg s8 s17))
             (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (mul_nonneg s8 s18))
               (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (mul_nonneg s8 s19))))))
       (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 74) (mul_nonneg s12 s12))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 129) (mul_nonneg s12 s13)))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 11) (mul_nonneg s5 s20))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 1) (mul_nonneg s5 s21))))
         (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1) (mul_nonneg s22 s21))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 10) (mul_nonneg s19 s23)))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 25) (mul_nonneg s23 s23))
             (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 29) (mul_nonneg s23 s14))
               (mul_nonneg (by norm_num : (0:ℝ) ≤ 27) (mul_nonneg s23 s6))))))))
  apply (ne_of_gt ep)
  have eh : h = 5-A-C-E-r := by linarith only [er]
  have et : W = 5-B-D-F+r := by linarith only [ew,er]
  unfold avg
  rw [et,eh]
  ring

theorem certI3 {A B C D E F h W r : ℝ}
    (ew : W=10-A-B-C-D-E-F-h) (er : r=5-A-(C+E+h))
    (hli : (0:ℝ) < A*r-(A-C)*D-(A-E)*F-2)
    (hhi : (0:ℝ) < (C+E+h)*r-2)
    (ham : (0:ℝ) < avg A B D F W r-2*(A-B)*(4-2*(5-W)-r))
    (haa : (0:ℝ) < avg A B D F W r)
    (s4 : (0:ℝ) ≤ A-B)
    (s5 : (0:ℝ) ≤ F)
    (s6 : (0:ℝ) ≤ A+2*r-4)
    (s7 : (0:ℝ) ≤ B-(5-W))
    (s8 : (0:ℝ) ≤ 2*B-3)
    (s9 : (0:ℝ) ≤ E-F)
    (s10 : (0:ℝ) ≤ D-F)
    (s11 : (0:ℝ) ≤ A-C)
    (s12 : (0:ℝ) ≤ D)
    (s13 : (0:ℝ) ≤ h)
    (s14 : (0:ℝ) ≤ 4-W)
    (s15 : (0:ℝ) ≤ r-1)
    (s16 : (0:ℝ) ≤ (C+E+h)+2*r-4)
    (s17 : (0:ℝ) ≤ 1-2*(D+F))
    : False := by
  have ep := (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos (add_pos (mul_pos (by norm_num : (0:ℝ) < 12) hli)
           (mul_pos (by norm_num : (0:ℝ) < 4) hhi))
         (add_pos (mul_pos (by norm_num : (0:ℝ) < 3) ham)
           (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0:ℝ) < 6) haa)
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) (mul_nonneg s4 s4)))))
       (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 13) (mul_nonneg s4 s5))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) (mul_nonneg s4 s6))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (mul_nonneg s4 s7))))
         (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (mul_nonneg s4 s8))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (mul_nonneg s9 s10))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (mul_nonneg s11 s10))))))
     (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (mul_nonneg s12 s5))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (mul_nonneg s12 s13))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (mul_nonneg s5 s13))))
         (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1) (mul_nonneg s5 s14))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) (mul_nonneg s5 s15))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) (mul_nonneg s5 s8)))))
       (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) (mul_nonneg s14 s14))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 15) (mul_nonneg s14 s15))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) (mul_nonneg s14 s6))))
         (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 20) (mul_nonneg s15 s15))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (mul_nonneg s15 s6))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (mul_nonneg s16 s17)))))))
  apply (ne_of_gt ep)
  have eh : h = 5-A-C-E-r := by linarith only [er]
  have et : W = 5-B-D-F+r := by linarith only [ew,er]
  unfold avg
  rw [et,eh]
  ring

theorem certI4 {A B C D E F h W r : ℝ}
    (ew : W=10-A-B-C-D-E-F-h) (er : r=5-A-(C+E+h))
    (hli : (0:ℝ) < A*r-(A-C)*D-(A-E)*F-2)
    (ham : (0:ℝ) < avg A B D F W r-2*(A-B)*(4-2*(5-W)-r))
    (haa : (0:ℝ) < avg A B D F W r)
    (s3 : (0:ℝ) ≤ A-B)
    (s4 : (0:ℝ) ≤ A-C)
    (s5 : (0:ℝ) ≤ F)
    (s6 : (0:ℝ) ≤ A+2*r-4)
    (s7 : (0:ℝ) ≤ B-(5-W))
    (s8 : (0:ℝ) ≤ E-F)
    (s9 : (0:ℝ) ≤ 2-r)
    (s10 : (0:ℝ) ≤ 11-5*(C+E+h))
    (s11 : (0:ℝ) ≤ 11-5*A)
    (s12 : (0:ℝ) ≤ 1-2*F)
    (s13 : (0:ℝ) ≤ 4-W)
    (s14 : (0:ℝ) ≤ 2*(D+F)-1)
    (s15 : (0:ℝ) ≤ C-E)
    (s16 : (0:ℝ) ≤ r-1)
    (s17 : (0:ℝ) ≤ D-F)
    (s18 : (0:ℝ) ≤ h)
    (s19 : (0:ℝ) ≤ r-F)
    (s20 : (0:ℝ) ≤ 2*(C+E+h)+r-4)
    (s21 : (0:ℝ) ≤ 2*B-3)
    : False := by
  have ep := (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos (mul_pos (by norm_num : (0:ℝ) < 1260) hli)
           (add_pos (mul_pos (by norm_num : (0:ℝ) < 315) ham)
             (mul_pos (by norm_num : (0:ℝ) < 315) haa)))
         (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 630) (mul_nonneg s3 s3))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 210) (mul_nonneg s3 s4))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 105) (mul_nonneg s3 s5)))))
       (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 210) (mul_nonneg s3 s6))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 630) (mul_nonneg s3 s7))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 45) (mul_nonneg s8 s9))))
         (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) (mul_nonneg s8 s10))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 51) (mul_nonneg s8 s11)))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 210) (mul_nonneg s8 s7))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 315) (mul_nonneg s8 s12))))))
     (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 210) (mul_nonneg s4 s13))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 630) (mul_nonneg s4 s14))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 945) (mul_nonneg s15 s5))))
         (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 105) (mul_nonneg s5 s13))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 630) (mul_nonneg s5 s16)))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 315) (mul_nonneg s5 s17))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 70) (mul_nonneg s18 s9)))))
       (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 175) (mul_nonneg s18 s19))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 105) (mul_nonneg s18 s20))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 210) (mul_nonneg s18 s7))))
         (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 70) (mul_nonneg s18 s12))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 630) (mul_nonneg s13 s13)))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 210) (mul_nonneg s13 s6))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 630) (mul_nonneg s16 s21)))))))
  apply (ne_of_gt ep)
  have eh : h = 5-A-C-E-r := by linarith only [er]
  have et : W = 5-B-D-F+r := by linarith only [ew,er]
  unfold avg
  rw [et,eh]
  ring

theorem certII1 {A B C D E F h W r : ℝ}
    (ew : W=10-A-B-C-D-E-F-h) (er : r=5-A-(C+E+h))
    (hlj : (0:ℝ) < C*r-(C-E)*F-2)
    (s1 : (0:ℝ) ≤ 1)
    (s2 : (0:ℝ) ≤ A-C)
    (s3 : (0:ℝ) ≤ h)
    (s4 : (0:ℝ) ≤ E-F)
    (s5 : (0:ℝ) ≤ 2-r)
    (s6 : (0:ℝ) ≤ r-1)
    (s7 : (0:ℝ) ≤ C-E)
    (s8 : (0:ℝ) ≤ F)
    (s9 : (0:ℝ) ≤ (5-W)-B)
    (s10 : (0:ℝ) ≤ 1-D)
    : False := by
  have ep := (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0:ℝ) < 6) hlj)
         (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (mul_nonneg s1 s2))
           (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (mul_nonneg s1 s3))))
       (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (mul_nonneg s4 s5))
         (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1) (mul_nonneg s2 s6))
           (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg s7 s8)))))
     (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (mul_nonneg s7 s9))
         (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (mul_nonneg s7 s10))
           (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg s8 s5))))
       (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1) (mul_nonneg s3 s6))
         (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1) (mul_nonneg s5 s9))
           (mul_nonneg (by norm_num : (0:ℝ) ≤ 1) (mul_nonneg s5 s10))))))
  apply (ne_of_gt ep)
  have eh : h = 5-A-C-E-r := by linarith only [er]
  have et : W = 5-B-D-F+r := by linarith only [ew,er]
  rw [et,eh]
  ring

theorem certII2 {A B C D E F h W r : ℝ}
    (ew : W=10-A-B-C-D-E-F-h) (er : r=5-A-(C+E+h))
    (hlj : (0:ℝ) < C*r-(C-E)*F-2)
    (hac : (0:ℝ) < avg C D B F W r)
    (s2 : (0:ℝ) ≤ C-D)
    (s3 : (0:ℝ) ≤ 4-W)
    (s4 : (0:ℝ) ≤ E-F)
    (s5 : (0:ℝ) ≤ A-C)
    (s6 : (0:ℝ) ≤ h)
    (s7 : (0:ℝ) ≤ A+2*r-4)
    (s8 : (0:ℝ) ≤ D-B)
    (s9 : (0:ℝ) ≤ (C+E+h)+2*r-4)
    (s10 : (0:ℝ) ≤ C-E)
    (s11 : (0:ℝ) ≤ F)
    (s12 : (0:ℝ) ≤ 2*A+r-4)
    (s13 : (0:ℝ) ≤ 2*C+r-4)
    (s14 : (0:ℝ) ≤ D-1)
    (s15 : (0:ℝ) ≤ r-1)
    : False := by
  have ep := (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos (mul_pos (by norm_num : (0:ℝ) < 6) hlj)
           (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0:ℝ) < 3) hac)
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (mul_nonneg s2 s3))))
         (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg s4 s4))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg s4 s5))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (mul_nonneg s4 s6)))))
       (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1) (mul_nonneg s4 s7))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg s4 s8))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg s5 s5))))
         (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (mul_nonneg s5 s6))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1) (mul_nonneg s5 s9))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 1) (mul_nonneg s5 s8))))))
     (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1) (mul_nonneg s10 s11))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (mul_nonneg s11 s6))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 1) (mul_nonneg s11 s3))))
         (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg s11 s12))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) (mul_nonneg s11 s13))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 1) (mul_nonneg s11 s14)))))
       (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1) (mul_nonneg s6 s6))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1) (mul_nonneg s6 s9))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg s6 s8))))
         (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (mul_nonneg s3 s3))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (mul_nonneg s3 s15))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 1) (mul_nonneg s7 s8)))))))
  apply (ne_of_gt ep)
  have eh : h = 5-A-C-E-r := by linarith only [er]
  have et : W = 5-B-D-F+r := by linarith only [ew,er]
  unfold avg
  rw [et,eh]
  ring

theorem certII3 {A B C D E F h W r : ℝ}
    (ew : W=10-A-B-C-D-E-F-h) (er : r=5-A-(C+E+h))
    (hlj : (0:ℝ) < C*r-(C-E)*F-2)
    (haa : (0:ℝ) < avg A B D F W r)
    (s2 : (0:ℝ) ≤ C-D)
    (s3 : (0:ℝ) ≤ B-D)
    (s4 : (0:ℝ) ≤ E-F)
    (s5 : (0:ℝ) ≤ h)
    (s6 : (0:ℝ) ≤ D-1)
    (s7 : (0:ℝ) ≤ A-C)
    (s8 : (0:ℝ) ≤ r-1)
    (s9 : (0:ℝ) ≤ (5-W)-B)
    (s10 : (0:ℝ) ≤ C-1)
    (s11 : (0:ℝ) ≤ C-E)
    (s12 : (0:ℝ) ≤ F)
    (s13 : (0:ℝ) ≤ D)
    (s14 : (0:ℝ) ≤ 4-W)
    (s15 : (0:ℝ) ≤ 2*A+r-4)
    (s16 : (0:ℝ) ≤ r-F)
    (s17 : (0:ℝ) ≤ 11-5*A)
    (s18 : (0:ℝ) ≤ 2*C+r-4)
    : False := by
  have ep := (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos (mul_pos (by norm_num : (0:ℝ) < 44) hlj)
           (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0:ℝ) < 22) haa)
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) (mul_nonneg s2 s3))))
         (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 11) (mul_nonneg s4 s4))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 22) (mul_nonneg s4 s5))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 22) (mul_nonneg s4 s6)))))
       (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 33) (mul_nonneg s7 s7))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 44) (mul_nonneg s7 s8))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 66) (mul_nonneg s7 s9))))
         (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 44) (mul_nonneg s7 s10))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) (mul_nonneg s7 s3))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 22) (mul_nonneg s11 s12))))))
     (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) (mul_nonneg s13 s3))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 22) (mul_nonneg s12 s14))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 22) (mul_nonneg s12 s6))))
         (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 11) (mul_nonneg s5 s5))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 22) (mul_nonneg s5 s8))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 22) (mul_nonneg s5 s9)))))
       (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 11) (mul_nonneg s14 s9))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 11) (mul_nonneg s14 s6))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 22) (mul_nonneg s8 s15))))
         (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 11) (mul_nonneg s16 s3))
           (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1) (mul_nonneg s17 s3))
             (mul_nonneg (by norm_num : (0:ℝ) ≤ 44) (mul_nonneg s9 s18)))))))
  apply (ne_of_gt ep)
  have eh : h = 5-A-C-E-r := by linarith only [er]
  have et : W = 5-B-D-F+r := by linarith only [ew,er]
  unfold avg
  rw [et,eh]
  ring

theorem amgm_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 2 ≤ x*y) :
    4 ≤ x+2*y := by
  by_contra! e
  linarith only [sq_nonneg (x-2*y), h,
    mul_pos (sub_pos.mpr e) (show 0 < 4+(x+2*y) by linarith)]

theorem signs {x r : ℝ} (hx : 0 ≤ x) (hr : r ≤ 2) (h : 2 ≤ x*r) :
    0 ≤ x-1 ∧ 0 ≤ x+2*r-4 ∧ 0 ≤ 2*x+r-4 ∧ 14 ≤ 5*(x+r) := by
  have hr0 : 0 ≤ r := by
    by_contra! e
    linarith [mul_nonpos_of_nonneg_of_nonpos hx e.le]
  refine ⟨by linarith [mul_le_mul_of_nonneg_left hr hx],
    sub_nonneg.mpr (amgm_two hx hr0 h), ?_, ?_⟩
  · linarith [amgm_two hr0 hx (by simpa [mul_comm] using h)]
  · by_contra! e
    linarith only [sq_nonneg (x-r), h, mul_pos (sub_pos.mpr e)
      (show 0 < 14+5*(x+r) by linarith)]

theorem r_lower {A H r : ℝ} (_hr : r ≤ 2) (er : r = 5-A-H)
    (ha : 2 ≤ A*r) (hh : 2 ≤ H*r) : 1 ≤ r := by
  by_contra! e
  linarith only [ha,hh, mul_pos (sub_pos.mpr e) (show 0 < 4-r by linarith),
    congrArg (fun z => z*r) er]

theorem positive_avg {p b u v W r m : ℝ} (bp : b ≤ p) (hb : 1 ≤ b) (hr : 1 ≤ r)
    (pr : 2 ≤ p*r) (hp : Primary p b u v W r m) :
    0 < avg p b u v W r := by
  have a := hp hb
  exact lt_of_le_of_lt (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr bp))
    (sub_nonneg.mpr a.1.2.1)) (a.2 hr pr)

theorem caseI_false {A B C D E F h W r m : ℝ}
    (sg : 0 ≤ F ∧ F ≤ D ∧ D ≤ C ∧ F ≤ E ∧ E ≤ C ∧ C ≤ A ∧ B ≤ A ∧ 0 ≤ h)
    (eq : W = 10-A-B-C-D-E-F-h) (er : r = 5-A-(C+E+h))
    (hw : W ≤ 4) (hb : 5-W ≤ B) (hr : r ≤ 2)
    (li : 2 < A*r-(A-C)*D-(A-E)*F) (hi : 2 < (C+E+h)*r)
    (hm : 2 < (5-W)*m) (hp : Primary A B D F W r m) : False := by
  obtain ⟨f0,df,cd,ef,ce,ac,ab,h0⟩ := sg
  have d0 := f0.trans df
  have a0 := (d0.trans cd).trans ac
  have y0 : 0 ≤ C+E+h := by linarith
  have ar : 2 ≤ A*r := by
    linarith only [li,mul_nonneg (sub_nonneg.mpr ac) d0,
      mul_nonneg (sub_nonneg.mpr (ce.trans ac)) f0]
  have r1 := r_lower hr er ar hi.le
  obtain ⟨a1,a2,a3,al⟩ := signs a0 hr ar
  obtain ⟨_,y2,y3,yl⟩ := signs y0 hr hi.le
  have yH : 0 ≤ 11-5*(C+E+h) := by linarith only [al,er]
  have yA : 0 ≤ 11-5*A := by linarith only [yl,er]
  have hf : F ≤ r := by linarith only [er,eq,hb,d0]
  have b : 1 ≤ B := by linarith only [hb,hw]
  have b1 := sub_nonneg.mpr b
  have haa := positive_avg ab b r1 ar hp
  have ml := (hp b).1.2.1
  have md := amgm_two (show 0 ≤ m by linarith) (show 0 ≤ 5-W by linarith)
    (show 2 ≤ m*(5-W) by linarith only [hm])
  have ham : 0 < avg A B D F W r-2*(A-B)*(4-2*(5-W)-r) := by
    linarith only [(hp b).2 r1 ar,mul_le_mul_of_nonneg_left md (sub_nonneg.mpr ab)]
  have hli := sub_pos.mpr li
  have hhi := sub_pos.mpr hi
  rcases le_total 1 (2*F) with fc|fc
  · exact certI1 eq er hli ham haa (sub_nonneg.mpr ab) a1 (sub_nonneg.mpr cd)
      (sub_nonneg.mpr hb) (sub_nonneg.mpr ac) d0 (sub_nonneg.mpr df) (sub_nonneg.mpr ce)
      f0 (sub_nonneg.mpr hr) (sub_nonneg.mpr fc) h0 (sub_nonneg.mpr hw)
      (sub_nonneg.mpr r1) a3 y3
  rcases le_total (2*B) 3 with bc|bc
  · exact certI2 eq er hli ham haa (sub_nonneg.mpr ab) (sub_nonneg.mpr cd) a2
      (sub_nonneg.mpr bc) (sub_nonneg.mpr ef) h0 (sub_nonneg.mpr fc) (sub_nonneg.mpr ac)
      (sub_nonneg.mpr ce) (sub_nonneg.mpr hw) (sub_nonneg.mpr r1) (sub_nonneg.mpr df) f0
      yH (sub_nonneg.mpr hr) a1 y3 a3 b1 y2 (sub_nonneg.mpr hb)
  rcases le_total (2*(D+F)) 1 with uc|uc
  · exact certI3 eq er hli hhi ham haa (sub_nonneg.mpr ab) f0 a2 (sub_nonneg.mpr hb)
      (sub_nonneg.mpr bc) (sub_nonneg.mpr ef) (sub_nonneg.mpr df) (sub_nonneg.mpr ac) d0
      h0 (sub_nonneg.mpr hw) (sub_nonneg.mpr r1) y2 (sub_nonneg.mpr uc)
  · exact certI4 eq er hli ham haa (sub_nonneg.mpr ab) (sub_nonneg.mpr ac) f0 a2
      (sub_nonneg.mpr hb) (sub_nonneg.mpr ef) (sub_nonneg.mpr hr) yH yA
      (sub_nonneg.mpr fc) (sub_nonneg.mpr hw) (sub_nonneg.mpr uc) (sub_nonneg.mpr ce)
      (sub_nonneg.mpr r1) (sub_nonneg.mpr df) h0 (sub_nonneg.mpr hf) y3
      (sub_nonneg.mpr bc)

theorem caseII_false {A B C D E F h W r m n : ℝ}
    (sg : 0 ≤ F ∧ 0 ≤ D ∧ 0 ≤ B ∧ D ≤ C ∧ F ≤ E ∧ E ≤ C ∧ C ≤ A ∧ B ≤ A ∧ 0 ≤ h)
    (eq : W = 10-A-B-C-D-E-F-h) (er : r = 5-A-(C+E+h))
    (hw : W ≤ 4) (hb : B ≤ 5-W) (hr : r ≤ 2) (hf : F ≤ r)
    (lj : 2 < C*r-(C-E)*F)
    (hp : Primary A B D F W r m) (hq : Primary C D B F W r n) : False := by
  obtain ⟨f0,d0,b0,cd,ef,ce,ac,ab,h0⟩ := sg
  have c0 := d0.trans cd
  have a0 := c0.trans ac
  have y0 : 0 ≤ C+E+h := by linarith
  have cr : 2 ≤ C*r := by linarith only [lj,mul_nonneg (sub_nonneg.mpr ce) f0]
  have r0 := f0.trans hf
  have ar := cr.trans (mul_le_mul_of_nonneg_right ac r0)
  have yr := cr.trans (mul_le_mul_of_nonneg_right (show C ≤ C+E+h by linarith) r0)
  have r1 := r_lower hr er ar yr
  obtain ⟨_,a2,a3,_⟩ := signs a0 hr ar
  obtain ⟨c1,_,c3,_⟩ := signs c0 hr cr
  obtain ⟨_,y2,_,yl⟩ := signs y0 hr yr
  have yA : 0 ≤ 11-5*A := by linarith only [yl,er]
  have hlj := sub_pos.mpr lj
  rcases le_total D 1 with dc|dc
  · exact certII1 eq er hlj zero_le_one (sub_nonneg.mpr ac) h0 (sub_nonneg.mpr ef)
      (sub_nonneg.mpr hr) (sub_nonneg.mpr r1) (sub_nonneg.mpr ce) f0 (sub_nonneg.mpr hb)
      (sub_nonneg.mpr dc)
  rcases le_total B D with bd|bd
  · have hac := positive_avg cd dc r1 cr hq
    exact certII2 eq er hlj hac (sub_nonneg.mpr cd) (sub_nonneg.mpr hw) (sub_nonneg.mpr ef)
      (sub_nonneg.mpr ac) h0 a2 (sub_nonneg.mpr bd) y2 (sub_nonneg.mpr ce) f0 a3 c3
      (sub_nonneg.mpr dc) (sub_nonneg.mpr r1)
  · have haa := positive_avg ab (dc.trans bd) r1 ar hp
    exact certII3 eq er hlj haa (sub_nonneg.mpr cd) (sub_nonneg.mpr bd) (sub_nonneg.mpr ef)
      h0 (sub_nonneg.mpr dc) (sub_nonneg.mpr ac) (sub_nonneg.mpr r1) (sub_nonneg.mpr hb)
      c1 (sub_nonneg.mpr ce) f0 d0 (sub_nonneg.mpr hw) a3 (sub_nonneg.mpr hf) yA c3

def subvec (y w : Vec) : Prop := ∀ i, 0 ≤ y i ∧ y i ≤ w i
def cut (s : Fin 8 → Bool) (w : Vec) : Vec := fun i => if s i then w i else 0
def opp (s : Fin 8 → Bool) : Fin 8 → Bool := fun i => !(s i)

theorem opp_opp (s : Fin 8 → Bool) : opp (opp s) = s := by
  funext i; simp [opp]

theorem part_opp (s : Fin 8 → Bool) (w : Vec) : part (opp s) w = mass w - part s w := by
  unfold part mass
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases h : s i <;> simp [opp,h]

theorem mass_add (u v : Vec) : mass (u+v) = mass u + mass v := by
  simp [mass,sum_add_distrib]

theorem part_add (s : Fin 8 → Bool) (u v : Vec) :
    part s (u+v) = part s u + part s v := by
  unfold part
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases s i <;> simp

theorem cut_sub (s : Fin 8 → Bool) {w : Vec} (hw : ∀ i, 0 ≤ w i) : subvec (cut s w) w := by
  intro i
  unfold cut
  split <;> simp [hw]

theorem part_bounds (s : Fin 8 → Bool) {w : Vec} (hw : ∀ i, 0 ≤ w i) :
    0 ≤ part s w ∧ part s w ≤ mass w :=
  ⟨sum_nonneg (fun i _ => (cut_sub s hw i).1),sum_le_sum (fun i _ => (cut_sub s hw i).2)⟩

theorem combine {w y z : Vec} {s : Fin 8 → Bool}
    (hy : subvec y (cut s w)) (hz : subvec z (cut (opp s) w)) :
    subvec (y+z) w ∧ part s (y+z) = mass y := by
  constructor
  · intro i
    obtain ⟨a,b⟩ := hy i
    obtain ⟨c,d⟩ := hz i
    refine ⟨add_nonneg a c, ?_⟩
    change y i + z i ≤ _
    cases e : s i <;> simp [cut,opp,e] at b d <;> linarith
  · apply sum_congr rfl
    intro i _
    obtain ⟨a,b⟩ := hy i
    obtain ⟨c,d⟩ := hz i
    cases e : s i <;> simp [cut,opp,e] at b d ⊢ <;> linarith

theorem take_mass {w : Vec} (hw : ∀ i, 0 ≤ w i) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ mass w) :
    ∃ y, subvec y w ∧ mass y = x := by
  rcases (hx.trans hu).eq_or_lt with e|e
  · exact ⟨0,fun i => ⟨le_rfl,hw i⟩,by simp [mass, show x=0 by linarith]⟩
  refine ⟨fun i => (x / mass w)*w i,fun i => ⟨mul_nonneg (div_nonneg hx e.le) (hw i),
    mul_le_of_le_one_left (hw i) ((div_le_one e).mpr hu)⟩,?_⟩
  unfold mass
  rw [← mul_sum]
  exact div_mul_cancel₀ _ e.ne'

theorem take_side {w : Vec} (hw : ∀ i, 0 ≤ w i) (s : Fin 8 → Bool)
    {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ mass w) :
    ∃ y, subvec y w ∧ mass y = q ∧ part s y = min q (part s w) := by
  let x := min q (part s w)
  have a : x ≤ q := min_le_left _ _
  have b : x ≤ part s w := min_le_right _ _
  have c : q-x ≤ mass (cut (opp s) w) := by
    change q-min q (part s w) ≤ part (opp s) w
    rw [part_opp]
    rcases le_total q (part s w) with e|e
    · rw [min_eq_left e]; linarith [(part_bounds s hw).2]
    · rw [min_eq_right e]; linarith
  obtain ⟨y,hy,ey⟩ := take_mass (fun i => (cut_sub s hw i).1)
    (le_min hq (part_bounds s hw).1) (show x ≤ mass (cut s w) from b)
  obtain ⟨z,hz,ez⟩ := take_mass (fun i => (cut_sub (opp s) hw i).1) (sub_nonneg.mpr a) c
  exact ⟨y+z,(combine hy hz).1,by rw [mass_add,ey,ez]; unfold x; ring,
    (combine hy hz).2.trans ey⟩

def save (x y d : ℝ) := x - max 0 (y-d)

theorem avoid_cell {w : Vec} (hw : ∀ i, 0 ≤ w i) (s t : Fin 8 → Bool)
    {q : ℝ} (hq : part s w ≤ q) (hu : q ≤ mass w) :
    ∃ y, subvec y w ∧ mass y = q ∧ part s y = part s w ∧
      q-part t y = part s w - save (part t (cut s w))
        (part (opp t) (cut (opp s) w)) (mass w-q) := by
  have b : q-part s w ≤ mass (cut (opp s) w) := by
    change _ ≤ part (opp s) w
    rw [part_opp]; linarith
  obtain ⟨z,hz,ez,et⟩ := take_side (fun i => (cut_sub (opp s) hw i).1) t (sub_nonneg.mpr hq) b
  have h := combine (w:=w) (s:=s) (y:=cut s w) (fun i => ⟨(cut_sub s hw i).1,le_rfl⟩) hz
  refine ⟨cut s w + z,h.1,?_,h.2,?_⟩
  · rw [mass_add,ez,show mass (cut s w) = part s w from rfl]; ring
  · rw [part_add,et,part_opp,show mass (cut (opp s) w) = part (opp s) w from rfl,part_opp]
    unfold save
    rcases le_total (q-part s w) (part t (cut (opp s) w)) with e|e
    · rw [min_eq_left e,max_eq_left (by linarith)]; ring
    · rw [min_eq_right e,max_eq_right (by linarith)]; ring

theorem Pair.nonneg (P : Pair) : 0 ≤ P.a := P.pos.trans P.ord

theorem useA (P : Pair) (w : Vec) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ P.a) :
    Can P w x (x*(mass w-part P.s w)) :=
  ⟨x,0,hx,hu,le_rfl,P.pos,by ring,by simp⟩

theorem useB (P : Pair) (w : Vec) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ P.b) :
    Can P w x (x*part P.s w) :=
  ⟨0,x,le_rfl,P.nonneg,hx,hu,by ring,by simp⟩

theorem choose_side (P : Pair) (w : Vec) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ P.b) :
    Can P w x (x*mass w/2) := by
  rcases le_total (2*part P.s w) (mass w) with a|a
  · exact ⟨0,x,le_rfl,P.nonneg,hx,hu,by ring,by linarith only [mul_le_mul_of_nonneg_left a hx]⟩
  · exact ⟨x,0,hx,hu.trans P.ord,le_rfl,P.pos,by ring,
      by linarith only [mul_le_mul_of_nonneg_left a hx]⟩

theorem no_words (P : Pair) {a b : ℝ} (ha : 0 ≤ a) (ua : a ≤ P.a) (hb : 0 ≤ b) (ub : b ≤ P.b) :
    Can P 0 (a+b) (a*b) :=
  ⟨a,b,ha,ua,hb,ub,rfl,by simp [part,mass]⟩

theorem Bad.swap {h : ℝ} {P Q R : Pair} {w : Vec} (hb : Bad h P Q R w) :
    Bad h Q P R w := by
  obtain ⟨a,b,c,d⟩ := hb
  refine ⟨a,b,by linarith,?_⟩
  intro y hy g x z t e f l hg gu p q r eq
  linarith only [d y hy g z x t f e l hg gu q p r (by linarith)]

theorem Bad.last {h : ℝ} {P Q R : Pair} {w : Vec} (hb : Bad h P Q R w) :
    Bad h P R Q w := by
  obtain ⟨a,b,c,d⟩ := hb
  refine ⟨a,b,by linarith,?_⟩
  intro y hy g x z t e f l hg gu p q r eq
  linarith only [d y hy g x t z e l f hg gu p r q (by linarith)]

theorem split3 {x a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hu : x ≤ a+b+c) :
    ∃ u v t : ℝ, 0 ≤ u ∧ u ≤ a ∧ 0 ≤ v ∧ v ≤ b ∧ 0 ≤ t ∧ t ≤ c ∧ u+v+t=x := by
  rcases le_total x a with h|h
  · exact ⟨x,0,0,hx,h,le_rfl,hb,le_rfl,hc,by ring⟩
  rcases le_total (x-a) b with e|e
  · exact ⟨a,x-a,0,ha,le_rfl,sub_nonneg.mpr h,e,le_rfl,hc,by ring⟩
  · exact ⟨a,b,x-a-b,ha,le_rfl,hb,le_rfl,sub_nonneg.mpr e,by linarith,by ring⟩

section
variable {h : ℝ} {P Q R : Pair} {w : Vec}

theorem Bad.literal (hb : Bad h P Q R w)
    {x y z : ℝ} (hx : 0 ≤ x) (ux : x ≤ P.b) (hy : 0 ≤ y) (uy : y ≤ Q.b)
    (hz : 0 ≤ z) (uz : z ≤ R.b) (eq : h+P.a+Q.a+R.a+x+y+z = 5) :
    2 < P.a*x+Q.a*y+R.a*z := by
  have e := hb.2.2.2 0 (fun i => ⟨le_rfl,hb.2.1 i⟩) h _ _ _ _ _ _ hb.1 le_rfl
    (no_words P P.nonneg le_rfl hx ux) (no_words Q Q.nonneg le_rfl hy uy)
    (no_words R R.nonneg le_rfl hz uz) (by rw [show mass 0 = 0 by simp [mass]]; linarith)
  simpa [mass] using e

theorem Bad.large (hb : Bad h P Q R w) : h+P.a+Q.a+R.a < 5 := by
  by_contra! e
  let g := min 5 h
  have gu : g ≤ h := min_le_right _ _
  have gn : 0 ≤ g := le_min (by norm_num) hb.1
  have hg : 0 ≤ 5-g := sub_nonneg.mpr (min_le_left _ _)
  have hs : 5-g ≤ P.a+Q.a+R.a := by
    unfold g
    rcases le_total (5:ℝ) h with a|a
    · rw [min_eq_left a]; linarith [P.nonneg,Q.nonneg,R.nonneg]
    · rw [min_eq_right a]; linarith
  obtain ⟨x,y,z,hx,ux,hy,uy,hz,uz,eq⟩ := split3 P.nonneg Q.nonneg R.nonneg hg hs
  have t := hb.2.2.2 0 (fun i => ⟨le_rfl,hb.2.1 i⟩) g _ _ _ _ _ _ gn gu
    (no_words P hx ux le_rfl P.pos) (no_words Q hy uy le_rfl Q.pos)
    (no_words R hz uz le_rfl R.pos) (by rw [show mass 0 = 0 by simp [mass]]; linarith)
  norm_num [mass] at t

theorem Bad.words (hb : Bad h P Q R w) : mass w ≤ 4 := by
  have u : mass w ≤ 5 := by
    by_contra! a
    obtain ⟨y,hy,ey⟩ := take_mass hb.2.1 (by norm_num : (0:ℝ) ≤ 5) a.le
    have t := hb.2.2.2 y hy 0 _ _ _ _ _ _ le_rfl hb.1 (useB P y le_rfl P.pos)
      (useB Q y le_rfl Q.pos) (useB R y le_rfl R.pos) (by linarith)
    norm_num at t
  have v : 5-mass w ≤ P.b+Q.b+R.b := by linarith only [hb.large,hb.2.2.1]
  obtain ⟨x,y,z,hx,ux,hy,uy,hz,uz,eq⟩ := split3 P.pos Q.pos R.pos (sub_nonneg.mpr u) v
  have t := hb.2.2.2 w (fun i => ⟨hb.2.1 i,le_rfl⟩) 0 _ _ _ _ _ _ le_rfl hb.1
    (choose_side P w hx ux) (choose_side Q w hy uy) (choose_side R w hz uz) (by linarith)
  by_contra! a
  linarith only [t,congrArg (fun z => z*mass w) eq,
    mul_nonneg (sub_nonneg.mpr a.le) (show 0 ≤ mass w-1 by linarith)]

end

def Fits (P : Pair) (s : Fin 8 → Bool) (p : ℝ) :=
  ∀ y : Vec, Can P y p (p*(mass y - part s y))

theorem fitsA (P : Pair) : Fits P P.s P.a :=
  fun y => useA P y P.nonneg le_rfl

theorem fitsMin (P : Pair) : Fits P P.s P.b :=
  fun y => useA P y P.pos P.ord

theorem fitsB (P : Pair) : Fits P (opp P.s) P.b := by
  intro y
  rw [part_opp,sub_sub_cancel]
  exact useB P y P.pos le_rfl

section
variable {h p q r : ℝ} {P Q R : Pair} {w : Vec} {s t : Fin 8 → Bool}

theorem row_cost (hb : Bad h P Q R w) (hs : Fits P s p)
    (hp : 1 ≤ p) (eq : p+Q.b+R.b+q=5) (hq : 0 ≤ q) (hu : q ≤ mass w) :
    part s w ≤ q ∧ 2 < p*(q-part s w)+(Q.b+R.b)*q/2 := by
  obtain ⟨y,hy,ey,es⟩ := take_side hb.2.1 s hq hu
  have c := hb.2.2.2 y hy 0 _ _ _ _ _ _ le_rfl hb.1 (hs y)
    (choose_side Q y Q.pos le_rfl) (choose_side R y R.pos le_rfl) (by linarith)
  rw [ey,es] at c
  rcases le_total q (part s w) with a|a
  · rw [min_eq_left a] at c
    have z : (Q.b+R.b+q)^2 ≤ (4:ℝ)^2 :=
      pow_le_pow_left₀ (by linarith [Q.pos,R.pos]) (by linarith) 2
    exfalso
    linarith only [c,z,sq_nonneg (Q.b+R.b-q)]
  · rw [min_eq_right a] at c
    exact ⟨a,by linarith only [c]⟩

theorem cell_cost (hb : Bad h P Q R w) (hs : Fits P s p) (ht : Fits Q t Q.b)
    (eq : p+Q.b+R.b+q=5) (hq : part s w ≤ q) (hu : q ≤ mass w) :
    2 < p*(q-part s w) + Q.b*(part s w - save (part t (cut s w))
      (part (opp t) (cut (opp s) w)) (mass w-q)) + R.b*q/2 := by
  obtain ⟨y,hy,ey,es,et⟩ := avoid_cell hb.2.1 s t hq hu
  have c := hb.2.2.2 y hy 0 _ _ _ _ _ _ le_rfl hb.1 (hs y)
    (ht y) (choose_side R y R.pos le_rfl) (by linarith)
  rw [ey,es,et,zero_mul,zero_add] at c
  exact c

end

theorem upper_K {p U r : ℝ} (hp : 1 ≤ p) (hu : 0 ≤ U) (hr : 1 ≤ r) (pr : 2 ≤ p*r)
    (hq : 2*r ≤ 5-p-U) : p*(5-p-U-2*r)+U*(5-p-U)/2 ≤ 2 := by
  rcases le_total 2 p with a|a
  · linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr hp),
      mul_nonneg hu (show 0 ≤ 3*p+U-5 by linarith),
      mul_nonneg (show 0 ≤ p by linarith) (sub_nonneg.mpr hr)]
  · linarith only [pr, mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ 3-p-U by linarith),
      mul_nonneg hu (show 0 ≤ p-1+U by linarith)]

theorem row_interval {p b u v W r m : ℝ}
    (sg : 1 ≤ b ∧ b ≤ p ∧ 0 ≤ u ∧ 0 ≤ v) (et : W-r=5-b-u-v)
    (hr : 1 ≤ r) (pr : 2 ≤ p*r) (rows : Rows p b u v W r m) :
    2*(5-p-u-v)-W ≤ m ∧ m ≤ 2*r := by
  obtain ⟨hb,bp,hu,hv⟩ := sg
  obtain ⟨hm,hm',c,d⟩ := rows
  rcases le_total (5-p-u-v) (2*r) with e|e
  · constructor <;> linarith
  have z := upper_K (hb.trans bp) (add_nonneg hu hv) hr pr (by linarith)
  constructor
  · by_contra! a
    have mb : m-r ≤ 5-p-u-v-2*r-(p-b) := by linarith
    have eq : W-r=5-b-u-v := et
    linarith only [d,z,mul_le_mul_of_nonneg_left mb (show 0 ≤ b by linarith only [hb]),
      mul_nonneg (sub_nonneg.mpr bp) (show 0 ≤ 5-p-u-v-2*r+b-(u+v)/2 by linarith),
      congrArg (fun t => (u+v)*t) eq]
  · by_contra! a
    linarith only [c,z,mul_nonneg (show 0 ≤ p by linarith) (sub_nonneg.mpr a.le)]

theorem diagonal_savings {W q r m : ℝ} (hw : W ≤ 4) (hr : 1 ≤ r) (hq : q ≤ W-r)
    (lo : 2*q-W ≤ m) (hi : m ≤ 2*r)
    (x y : Bool → ℝ) (ex : x true + x false = m) (ey : y true + y false = W-m) :
    ∃ i j, W/2 ≤ save (x i) (y i) (W-q) + save (y j) (x j) r := by
  obtain ⟨i,hx⟩ : ∃ i, m ≤ 2*x i := by
    rcases le_total (x true) (x false) with e|e
    · exact ⟨false,by linarith⟩
    · exact ⟨true,by linarith⟩
  obtain ⟨j,hy⟩ : ∃ j, W-m ≤ 2*y j := by
    rcases le_total (y true) (y false) with e|e
    · exact ⟨false,by linarith⟩
    · exact ⟨true,by linarith⟩
  rcases le_total (W-q) (y i) with a|a
  · refine ⟨i,i,?_⟩
    unfold save
    rw [max_eq_right (sub_nonneg.mpr a),max_def]
    split <;> linarith
  rcases le_total r (x j) with b|b
  · refine ⟨j,j,?_⟩
    unfold save
    rw [max_eq_right (sub_nonneg.mpr b),max_def]
    split <;> linarith
  refine ⟨i,j,?_⟩
  unfold save
  rw [max_eq_left (sub_nonpos.mpr a),max_eq_left (sub_nonpos.mpr b)]
  linarith

def column (Q : Pair) (i : Bool) := if i then Q.s else opp Q.s

theorem colFits (Q : Pair) (i : Bool) : Fits Q (column Q i) Q.b ∧ Fits Q (opp (column Q i)) Q.b := by
  cases i
  · simp only [column,Bool.false_eq_true,if_false,opp_opp]
    exact ⟨fitsB Q,fitsMin Q⟩
  · exact ⟨fitsMin Q,fitsB Q⟩

theorem two_halves {h q r : ℝ} {P Q R : Pair} {w : Vec} (hb : Bad h P Q R w)
    (hw : mass w ≤ 4) (hr : 1 ≤ r) (eq : P.a+Q.b+R.b+q=5)
    (et : P.b+Q.b+R.b+(mass w-r)=5)
    (hm : part P.s w ≤ q) (hm' : r ≤ part P.s w)
    (lo : 2*q-mass w ≤ part P.s w) (hi : part P.s w ≤ 2*r) :
    2*(P.a-P.b)*(part P.s w-r) < avg P.a P.b Q.b R.b (mass w) r := by
  let x := fun i => part (column Q i) (cut P.s w)
  let y := fun i => part (opp (column Q i)) (cut (opp P.s) w)
  have ex : x true + x false = part P.s w := by
    change part Q.s _ + part (opp Q.s) _ = _
    rw [part_opp,add_comm,sub_add_cancel]
    rfl
  have ey : y true + y false = mass w-part P.s w := by
    change part (opp Q.s) _ + part (opp (opp Q.s)) _ = _
    rw [opp_opp,part_opp,sub_add_cancel]
    exact part_opp P.s w
  have hq : q ≤ mass w-r := by linarith only [eq,et,P.ord]
  obtain ⟨i,j,sav⟩ := diagonal_savings hw hr hq lo hi x y ex ey
  have a := cell_cost hb (fitsA P) (colFits Q i).1 eq hm (by linarith)
  have b := cell_cost hb (fitsB P) (colFits Q j).2 et
    (by rw [part_opp]; linarith) (by linarith)
  rw [opp_opp,opp_opp,part_opp,sub_sub_cancel] at b
  have eq' : 5-P.a-Q.b-R.b = q := by linarith only [eq]
  unfold avg
  rw [eq']
  unfold x y at sav
  linarith only [a,b,mul_le_mul_of_nonneg_left sav Q.pos]

theorem primary {h : ℝ} {P Q R : Pair} {w : Vec} (hb : Bad h P Q R w)
    (hw : mass w ≤ 4) {r : ℝ} (er : r = 5-h-P.a-Q.a-R.a) (hr : 0 < r) :
    Primary P.a P.b Q.b R.b (mass w) r (part P.s w) := by
  intro b
  let q := 5-P.a-Q.b-R.b
  have eq : P.a+Q.b+R.b+q=5 := by unfold q; ring
  have et : mass w-r=5-P.b-Q.b-R.b := by linarith only [hb.2.2.1,er]
  have qr : r ≤ q := by linarith only [eq,er,hb.1,Q.ord,R.ord]
  have qt : q ≤ mass w-r := by linarith only [eq,et,P.ord]
  obtain ⟨m1,c⟩ := row_cost hb (fitsA P) (b.trans P.ord) eq (by linarith) (by linarith)
  have et' : P.b+Q.b+R.b+(mass w-r)=5 := by linarith
  obtain ⟨m2,d⟩ := row_cost hb (fitsB P) b et' (by linarith) (by linarith)
  rw [part_opp] at m2 d
  have m3 : r ≤ part P.s w := by linarith only [m2]
  have rows : Rows P.a P.b Q.b R.b (mass w) r (part P.s w) :=
    ⟨m1,m3,c,by linarith only [d]⟩
  refine ⟨rows,?_⟩
  intro r1 pr
  obtain ⟨lo,hi⟩ := row_interval ⟨b,P.ord,Q.pos,R.pos⟩ et r1 pr rows
  exact two_halves hb hw r1 eq et' m1 m3 lo hi

section
variable {h r : ℝ} {P Q R : Pair} {w : Vec}

theorem hub_fill (hb : Bad h P Q R w) (er : r = 5-h-P.a-Q.a-R.a)
    (hr : 0 < r) (hm : r ≤ part P.s w) : 2 < (Q.a+R.a+h)*r := by
  obtain ⟨y,hy,ey,es⟩ := take_side hb.2.1 P.s hr.le (hm.trans (part_bounds P.s hb.2.1).2)
  rw [min_eq_left hm] at es
  have c := hb.2.2.2 y hy h _ _ _ _ _ _ hb.1 le_rfl (fitsA P y) (fitsA Q y) (fitsA R y)
    (by linarith only [er,ey])
  rw [ey,es] at c
  have hy0 := fun i => (hy i).1
  linarith only [c,mul_nonneg Q.nonneg (part_bounds Q.s hy0).1,
    mul_nonneg R.nonneg (part_bounds R.s hy0).1]

theorem all_words (hb : Bad h P Q R w) (hd : 5-mass w ≤ P.b) :
    2 < (5-mass w)*part P.s w := by
  have d0 : 0 ≤ 5-mass w := by linarith [hb.words]
  have c := hb.2.2.2 w (fun i => ⟨hb.2.1 i,le_rfl⟩) 0 _ _ _ _ _ _ le_rfl hb.1
    (useB P w d0 hd) (useB Q w le_rfl Q.pos) (useB R w le_rfl R.pos) (by ring)
  simpa using c

theorem first_case (hb : Bad h P Q R w) (ac : Q.a ≤ P.a) (ce : R.a ≤ Q.a)
    (er : r = 5-h-P.a-Q.a-R.a) (hr : 0 < r) (hu : r ≤ 2)
    (hd : 5-mass w ≤ P.b) : False := by
  have hw := hb.words
  have eq : mass w = 10-P.a-P.b-Q.a-Q.b-R.a-R.b-h := by linarith only [hb.2.2.1]
  have er' : r = 5-P.a-(Q.a+R.a+h) := by linarith
  have b1 : 1 ≤ P.b := by linarith
  have hp := primary hb hw er hr
  have hi := hub_fill hb er hr (hp b1).1.2.1
  have hm := all_words hb hd
  have li := hb.literal (sub_nonneg.mpr hd) (show P.b-(5-mass w) ≤ P.b by linarith)
    Q.pos le_rfl R.pos le_rfl (by linarith)
  have rel : r = P.b-(5-mass w)+Q.b+R.b := by linarith only [er,eq]
  rcases le_total R.b Q.b with df|fd
  · apply caseI_false ⟨R.pos,df,Q.ord,R.ord,ce,ac,P.ord,hb.1⟩ eq er' hw hd hu _ hi hm hp
    rw [rel]
    linarith only [li]
  · have hp' := primary hb.last hw (show r = 5-h-P.a-R.a-Q.a by linarith) hr
    have eq' : mass w = 10-P.a-P.b-Q.a-R.b-R.a-Q.b-h := by linarith
    apply caseI_false ⟨Q.pos,fd,R.ord.trans ce,fd.trans R.ord,ce,ac,P.ord,hb.1⟩
      eq' er' hw hd hu _ hi hm hp'
    rw [rel]
    linarith only [li,mul_nonneg (sub_nonneg.mpr ce) (sub_nonneg.mpr fd)]

theorem second_case (hb : Bad h P Q R w) (ac : Q.a ≤ P.a) (ce : R.a ≤ Q.a)
    (er : r = 5-h-P.a-Q.a-R.a) (hr : 0 < r) (hu : r ≤ 2)
    (hd : P.b ≤ 5-mass w) (hd' : 5-mass w ≤ P.b+Q.b) : False := by
  have hw := hb.words
  have eq : mass w = 10-P.a-P.b-Q.a-Q.b-R.a-R.b-h := by linarith only [hb.2.2.1]
  have er' : r = 5-P.a-(Q.a+R.a+h) := by linarith
  have hp := primary hb hw er hr
  have hq := primary hb.swap hw (show r=5-h-Q.a-P.a-R.a by linarith) hr
  have hf : R.b ≤ r := by linarith
  have lj := hb.literal le_rfl P.pos (sub_nonneg.mpr hf)
    (show r-R.b ≤ Q.b by linarith) R.pos le_rfl (by linarith)
  apply caseII_false ⟨R.pos,Q.pos,P.pos,Q.ord,R.ord,ce,ac,P.ord,hb.1⟩
    eq er' hw hd hu hf _ hp hq
  linarith only [lj]

theorem impossible (hb : Bad h P Q R w) (ac : Q.a ≤ P.a) (ce : R.a ≤ Q.a) : False := by
  let r := 5-h-P.a-Q.a-R.a
  have hr : 0 < r := by unfold r; linarith only [hb.large]
  have hu : r ≤ 2 := by
    unfold r
    linarith only [hb.words,hb.2.2.1,hb.1,P.ord,Q.ord,R.ord]
  rcases le_total (5-mass w) P.b with a|a
  · exact first_case hb ac ce rfl hr hu a
  rcases le_total (5-mass w) (P.b+Q.b) with b|b
  · exact second_case hb ac ce rfl hr hu a b
  have eq : h+P.a+Q.a+R.a+r = 5 := by unfold r; ring
  have hf : r ≤ R.b := by linarith only [eq,b,hb.2.2.1]
  have e := hb.literal le_rfl P.pos le_rfl Q.pos hr.le hf (by linarith)
  have z : 3*R.a ≤ 5-r := by linarith only [ac,ce,eq,hb.1]
  linarith only [e,mul_le_mul_of_nonneg_right z hr.le,
    mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 3-r by linarith)]

theorem no_bad (hb : Bad h P Q R w) : False := by
  rcases le_total Q.a P.a with a|a
  · rcases le_total R.a Q.a with b|b
    · exact impossible hb a b
    rcases le_total R.a P.a with c|c
    · exact impossible hb.last c b
    · exact impossible hb.last.swap c a
  · rcases le_total R.a P.a with b|b
    · exact impossible hb.swap a b
    rcases le_total R.a Q.a with c|c
    · exact impossible hb.swap.last c b
    · exact impossible hb.swap.last.swap c a

end

def bit (k : ℕ) : Fin 8 → Bool := fun i => i.val.testBit k

def pairCost (a b : ℝ) (s : Fin 8 → Bool) (w : Vec) :=
  a*b + a*(mass w-part s w) + b*part s w

theorem sum7 (f : Fin 7 → ℝ) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rfl

theorem host_cost (z : Fin 7 → ℝ) (w : Vec) :
    cost forward (Sum.elim z w) = z 0 * mass w +
    pairCost (z 1) (z 2) (bit 0) w + pairCost (z 3) (z 4) (bit 1) w +
    pairCost (z 5) (z 6) (bit 2) w := by
  have none (i : Fin 8) : links forward (Sum.elim z w) (.inr i) = 0 := by
    simp [links,forward]
  rw [split_cost,Fintype.sum_sum_type,sum7]
  simp only [none,mul_zero,sum_const_zero,add_zero,Sum.elim_inl]
  have row (i : Fin 7) : links forward (Sum.elim z w) (.inl i) =
      (∑ j : Fin 7, if forward (.inl i) (.inl j) then z j else 0) +
        part (fun j => forward (.inl i) (.inr j)) w := by
    simp only [links,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_ite,mul_one,mul_zero,part]
  have li (i : Fin 7) : (∑ j : Fin 7, if forward (.inl i) (.inl j) then z j else 0) =
      ![0,z 2,0,z 4,0,z 6,0] i := by
    fin_cases i <;> norm_num [sum7,forward]
  have wi (i : Fin 7) : (fun j => forward (.inl i) (.inr j)) =
      ![(fun _ => true),opp (bit 0),bit 0,opp (bit 1),bit 1,opp (bit 2),bit 2] i := by
    funext j
    fin_cases i <;> fin_cases j <;> decide
  have un : part (fun _ => true) w = mass w := by simp [part,mass]
  simp only [row,li,wi]
  change z 0*(0+part (fun _ => true) w) +
    (z 1*(z 2+part (opp (bit 0)) w) + (z 2*(0+part (bit 0) w) +
    (z 3*(z 4+part (opp (bit 1)) w) + (z 4*(0+part (bit 1) w) +
    (z 5*(z 6+part (opp (bit 2)) w) + z 6*(0+part (bit 2) w)))))) = _
  rw [un,part_opp,part_opp,part_opp]
  unfold pairCost
  ring

def arrange (a b : ℝ) (s : Fin 8 → Bool) (ha : 0 ≤ a) (hb : 0 ≤ b) : Pair :=
  if e : b ≤ a then ⟨a,b,s,hb,e⟩ else ⟨b,a,opp s,ha,(not_le.mp e).le⟩

theorem arrange_sum {a b : ℝ} (s : Fin 8 → Bool) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (arrange a b s ha hb).a + (arrange a b s ha hb).b = a+b := by
  unfold arrange
  split <;> simp [add_comm]

theorem unpack {a b x e : ℝ} {s : Fin 8 → Bool} {w : Vec} {ha : 0 ≤ a} {hb : 0 ≤ b}
    (hx : Can (arrange a b s ha hb) w x e) :
    ∃ u v, (0 ≤ u ∧ u ≤ a) ∧ (0 ≤ v ∧ v ≤ b) ∧ u+v=x ∧ pairCost u v s w ≤ e := by
  unfold arrange at hx
  split at hx
  · obtain ⟨u,v,hu,ua,hv,vb,eq,c⟩ := hx
    exact ⟨u,v,⟨hu,ua⟩,⟨hv,vb⟩,eq,c⟩
  · obtain ⟨u,v,hu,ub,hv,va,eq,c⟩ := hx
    refine ⟨v,u,⟨hv,va⟩,⟨hu,ub⟩,by linarith,?_⟩
    change u*v+u*(mass w-part (opp s) w)+v*part (opp s) w ≤ e at c
    rw [part_opp] at c
    unfold pairCost
    linarith only [c]

theorem weighted_half : Half := by
  intro c hc hs
  let z : Fin 7 → ℝ := fun i => c (.inl i)
  let w : Vec := fun i => c (.inr i)
  have hz : ∀ i, 0 ≤ z i := fun i => hc (.inl i)
  let P := arrange _ _ (bit 0) (hz 1) (hz 2)
  let Q := arrange _ _ (bit 1) (hz 3) (hz 4)
  let R := arrange _ _ (bit 2) (hz 5) (hz 6)
  by_contra hn
  apply no_bad (h:=z 0) (P:=P) (Q:=Q) (R:=R) (w:=w)
  refine ⟨hz 0,fun i => hc (.inr i),?_,?_⟩
  · rw [Fintype.sum_sum_type,sum7] at hs
    change z 0+(z 1+(z 2+(z 3+(z 4+(z 5+z 6)))))+mass w = 10 at hs
    unfold P Q R
    linarith only [hs,arrange_sum (bit 0) (hz 1) (hz 2),
      arrange_sum (bit 1) (hz 3) (hz 4),arrange_sum (bit 2) (hz 5) (hz 6)]
  · intro y hy g x t u e f l hg gu p q r eq
    obtain ⟨a,b,ha,hb,ex,ca⟩ := unpack p
    obtain ⟨d,k,hd,hk,et,cd⟩ := unpack q
    obtain ⟨m,n,hm,hn',eu,cm⟩ := unpack r
    by_contra! lt
    let v : Fin 7 → ℝ := ![g,a,b,d,k,m,n]
    apply hn
    refine ⟨Sum.elim v y,?_,?_,?_⟩
    · rintro (i|i)
      · change 0 ≤ v i ∧ v i ≤ z i
        fin_cases i
        · exact ⟨hg,gu⟩
        · exact ha
        · exact hb
        · exact hd
        · exact hk
        · exact hm
        · exact hn'
      · exact hy i
    · rw [Fintype.sum_sum_type,sum7]
      change g+(a+(b+(d+(k+(m+n)))))+mass y = 5
      linarith only [ex,et,eu,eq]
    · rw [host_cost]
      change g*mass y + pairCost a b (bit 0) y + pairCost d k (bit 1) y +
        pairCost m n (bit 2) y ≤ 2
      linarith only [lt,ca,cd,cm]

theorem main : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R3.H2 := by
  intro V _ _ G _ _ hf
  obtain ⟨f,hf⟩ := hf
  let K := fun i j => forward (label (f i)) (label (f j))
  obtain ⟨x,hx,ht,hc⟩ := scale_half weighted_half (label ∘ f)
  obtain ⟨T,hs,hle⟩ := round_counts K (fun i => no_loop (f i)) x hx _ ht
  have he := induced_bound G K (fun i j a => host_edges _ _ (hf i j a)) T
  refine ⟨T,hs,?_⟩
  have h := (mul_le_mul_of_nonneg_left (he.trans hle) (by norm_num : (0:ℝ) ≤ 50)).trans hc
  exact_mod_cast h

end
end OMA.PairedHalves

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R3.H2 := by
  exact OMA.PairedHalves.main
