import OMAReductions.R_mo_514705_R1_H2_R1_H2_R1_H2_R2_H1_R1

-- Credit: @Aranduil
/-!
One forced singleton in the weighted five-point question.

Use the forcing forest alternative of @KishanBagaria and the local
certificate method of the two and three missing coatom cases.
A single choice of global weights would require more than the local
inequalities. Instead we test two sets of weights, then exchange
indices between windows to compare the masses of their bad layers.
-/
namespace OneCenter
open Finset OMA.FiveTransport
open scoped Classical
variable {α : Type} [DecidableEq α]

def mass (U : Finset α) (x : α → ℝ) (T : Finset α) := ∏ i ∈ U \ T, x i

def layer (U L : Finset α) (b : α) (k : ℕ) :=
  (U.powersetCard 5).filter (fun T => b ∈ T ∧ (T ∩ L).card = k)

def volume (U L : Finset α) (b : α) (x : α → ℝ) (k : ℕ) :=
  ∑ T ∈ layer U L b k, mass U x T

lemma layer_mem {U L T : Finset α} {b : α} {k : ℕ} : T ∈ layer U L b k ↔
    (T ⊆ U ∧ T.card = 5) ∧ b ∈ T ∧ (T ∩ L).card = k := by
  simp only [layer,mem_filter,mem_powersetCard]

def choices (L : Finset α) (b : α) (p : Finset α × Finset α) : Finset (α × α) :=
  ((p.1 ∩ L) \ p.2) ×ˢ ((p.2 \ insert b L) \ p.1)

def moves (U L : Finset α) (b : α) (i j : ℕ) :=
  ((layer U L b (i+1)) ×ˢ (layer U L b j)).sigma (choices L b)

abbrev Move (α : Type) := Σ _ : Finset α × Finset α, α × α

def turn (p : Move α) : Move α :=
  ⟨(insert p.2.1 (p.1.2.erase p.2.2), insert p.2.2 (p.1.1.erase p.2.1)),p.2⟩

lemma swap_layer {U L T : Finset α} {b a z : α} {k : ℕ}
    (ht : T ∈ layer U L b k) (at' : a ∈ T) (an : a ≠ b) (zu : z ∈ U) (zt : z ∉ T) :
    insert z (T.erase a) ∈ layer U L b
      (k - (if a ∈ L then 1 else 0) + (if z ∈ L then 1 else 0)) := by
  obtain ⟨⟨sub,sz⟩,bt,hk⟩ := layer_mem.mp ht
  have zo : z ∉ T.erase a := fun h => zt (mem_erase.mp h).2
  refine layer_mem.mpr ⟨⟨insert_subset zu ((erase_subset _ _).trans sub),?_⟩,
    mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm an,bt⟩),?_⟩
  · rw [card_insert_of_notMem zo,card_erase_of_mem at',sz]
  have e : T.erase a ∩ L = (T ∩ L).erase a := by ext; simp
  have h : (T.erase a ∩ L).card = k - (if a ∈ L then 1 else 0) := by
    rw [e]
    split
    · rw [card_erase_of_mem (mem_inter.mpr ⟨at',by assumption⟩),hk]
    · rw [erase_eq_of_notMem (by simp [*]),hk,Nat.sub_zero]
  by_cases hz : z ∈ L
  · have eq : insert z (T.erase a) ∩ L = insert z (T.erase a ∩ L) := by
      ext t
      by_cases tz : t = z
      · subst t; simp [hz]
      · simp [tz,and_assoc]
    rw [eq,card_insert_of_notMem (by simp [zt]),h,if_pos hz]
  · have eq : insert z (T.erase a) ∩ L = T.erase a ∩ L := by
      ext t
      by_cases tz : t = z
      · subst t; simp [hz]
      · simp [tz,and_assoc]
    rw [eq,h,if_neg hz,add_zero]

lemma move_turn {U L : Finset α} {b : α} (hb : b ∉ L) {i j : ℕ}
    {p : Move α} (hp : p ∈ moves U L b i j) :
    turn p ∈ moves U L b j i ∧ turn (turn p) = p := by
  rcases p with ⟨⟨T,S⟩,a,z⟩
  simp only [moves,mem_sigma,mem_product,choices,mem_sdiff,mem_inter,mem_insert,
    not_or] at hp
  obtain ⟨⟨ht,hs⟩,⟨⟨ha,al⟩,ao⟩,⟨hz,zn,zl⟩,zo⟩ := hp
  have an : a ≠ b := by rintro rfl; contradiction
  have ne : a ≠ z := by rintro rfl; contradiction
  constructor
  · have v := swap_layer ht ha an ((layer_mem.mp hs).1.1 hz) zo
    have w := swap_layer hs hz zn ((layer_mem.mp ht).1.1 ha) ao
    simp only [if_pos al,if_neg zl, Nat.add_sub_cancel, add_zero, Nat.sub_zero] at v w
    simp only [moves,mem_sigma,mem_product,turn,choices,mem_sdiff,mem_inter,mem_insert,not_or]
    exact ⟨⟨w,v⟩,⟨⟨Or.inl True.intro,al⟩,by simp [ne]⟩,⟨Or.inl True.intro,zn,zl⟩,by simp [Ne.symm ne]⟩
  · simp [turn,erase_insert (show z ∉ T.erase a by simp [zo]),
      erase_insert (show a ∉ S.erase z by simp [ao]),insert_erase ha,insert_erase hz]

lemma mass_exchange {U T : Finset α} (x : α → ℝ) {a z : α}
    (at' : a ∈ T) (au : a ∈ U) (zu : z ∈ U) (zo : z ∉ T) :
    mass U x T = x z * ∏ i ∈ (U \ T).erase z, x i ∧
    mass U x (insert z (T.erase a)) = x a * ∏ i ∈ (U \ T).erase z, x i := by
  have eq : U \ insert z (T.erase a) = insert a ((U \ T).erase z) := by
    ext t
    by_cases h : t = a
    · subst t
      have ne : a ≠ z := by rintro rfl; contradiction
      simp [au,ne]
    · simp [h,and_left_comm]
  unfold mass
  rw [eq,prod_insert (by simp [at']),mul_prod_erase _ _ (mem_sdiff.mpr ⟨zu,zo⟩)]
  exact ⟨rfl,rfl⟩
lemma total_moves {U L : Finset α} {b : α} (hb : b ∉ L) (x : α → ℝ) (i j : ℕ) :
    (∑ p ∈ moves U L b i j, mass U x p.1.1 * mass U x p.1.2) =
      ∑ p ∈ moves U L b j i, mass U x p.1.1 * mass U x p.1.2 := by
  apply sum_bij' (fun p _ => turn p) (fun p _ => turn p)
    (fun p h => (move_turn hb h).1) (fun p h => (move_turn hb h).1)
    (fun p h => (move_turn hb h).2) (fun p h => (move_turn hb h).2)
  rintro ⟨⟨T,S⟩,a,z⟩ hp
  simp only [moves,mem_sigma,mem_product,choices,mem_sdiff,mem_inter] at hp
  obtain ⟨⟨ht,hs⟩,⟨⟨ha,_⟩,ao⟩,⟨hz,_⟩,zo⟩ := hp
  have au := (layer_mem.mp ht).1.1 ha
  have zu := (layer_mem.mp hs).1.1 hz
  obtain ⟨h1,h2⟩ := mass_exchange x ha au zu zo
  obtain ⟨h3,h4⟩ := mass_exchange x hz zu au ao
  simp only [turn,h1,h2,h3,h4]
  ring

lemma number_choices {U L T S : Finset α} {b : α} (hb : b ∉ L) {i j : ℕ}
    (ht : T ∈ layer U L b i) (hs : S ∈ layer U L b j) :
    (i-j)*(i-j) ≤ (choices L b (T,S)).card ∧ (choices L b (T,S)).card ≤ i*(4-j) := by
  obtain ⟨⟨_,tc⟩,bt,tl⟩ := layer_mem.mp ht
  obtain ⟨⟨_,sc⟩,bs,sl⟩ := layer_mem.mp hs
  have sz (W : Finset α) (w : W.card = 5) (bw : b ∈ W) :
      (W \ insert b L).card + 1 + (W ∩ L).card = 5 := by
    have e : W ∩ insert b L = insert b (W ∩ L) := by
      ext t
      by_cases tb : t = b
      · subst t; simp [bw]
      · simp [tb]
    have z := card_sdiff_add_card_inter W (insert b L)
    rw [e,card_insert_of_notMem (by simp [hb])] at z
    omega
  have s := sz S sc bs
  have t := sz T tc bt
  simp only [choices,card_product]
  constructor
  · apply Nat.mul_le_mul
    · have h := card_sdiff_add_card_inter (T ∩ L) S
      have l : ((T ∩ L) ∩ S).card ≤ (S ∩ L).card :=
        card_le_card (fun _ hx => mem_inter.mpr ⟨(mem_inter.mp hx).2,(mem_inter.mp (mem_inter.mp hx).1).2⟩)
      omega
    · have h := card_sdiff_add_card_inter (S \ insert b L) T
      have l : ((S \ insert b L) ∩ T).card ≤ (T \ insert b L).card :=
        card_le_card (fun _ hx => mem_sdiff.mpr ⟨(mem_inter.mp hx).2,(mem_sdiff.mp (mem_inter.mp hx).1).2⟩)
      omega
  · exact Nat.mul_le_mul ((card_le_card sdiff_subset).trans_eq tl)
      ((card_le_card sdiff_subset).trans_eq (show (S \ insert b L).card = 4-j by omega))
lemma mass_pos (U : Finset α) {x : α → ℝ} (hx : ∀ i, 0 ≤ x i) (T : Finset α) :
    0 ≤ mass U x T := prod_nonneg (fun i _ => hx i)

lemma log_concave (U L : Finset α) (b : α) (hb : b ∉ L)
    (x : α → ℝ) (hx : ∀ i, 0 ≤ x i) :
    9 * (volume U L b x 4 * volume U L b x 1) ≤
      2 * (volume U L b x 2 * volume U L b x 3) := by
  let w (p : Finset α × Finset α) := mass U x p.1 * mass U x p.2
  have hw (p : Finset α × Finset α) : 0 ≤ w p := mul_nonneg (mass_pos U hx _) (mass_pos U hx _)
  have both (i j : ℕ) :
      (((i+1-j)*(i+1-j) : ℕ) : ℝ) * (volume U L b x (i+1) * volume U L b x j) ≤
        (∑ p ∈ moves U L b i j, mass U x p.1.1 * mass U x p.1.2) ∧
      (∑ p ∈ moves U L b i j, mass U x p.1.1 * mass U x p.1.2) ≤
        (((i+1)*(4-j) : ℕ) : ℝ) * (volume U L b x (i+1) * volume U L b x j) := by
    have eq : volume U L b x (i+1) * volume U L b x j =
        ∑ p ∈ (layer U L b (i+1)) ×ˢ (layer U L b j), w p := by
      rw [sum_product]
      simp only [volume,w,sum_mul,mul_sum]
      rw [sum_comm]
    rw [eq,moves,sum_sigma,mul_sum,mul_sum]
    constructor
    · refine sum_le_sum fun p hp => ?_
      obtain ⟨ht,hs⟩ := mem_product.mp hp
      dsimp only
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (number_choices hb ht hs).1) (hw p)
    · refine sum_le_sum fun p hp => ?_
      obtain ⟨ht,hs⟩ := mem_product.mp hp
      dsimp only
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (number_choices hb ht hs).2) (hw p)
  have h := (both 3 1).1.trans ((total_moves hb x 3 1).le.trans (both 1 3).2)
  norm_num at h
  exact h

lemma two_tests (a b c d : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hc : 0 ≤ c) (_hd : 0 ≤ d)
    (h : 9*(d*a) ≤ 2*(b*c)) :
    0 ≤ 2*a + 4*b + c - 10*d ∨ 0 ≤ -6*a + 3*c + 8*d := by
  by_contra! e
  have dp : 0 < d := by linarith
  have u : b < 5/2*d := by linarith
  have v : c < 3/2*a := by linarith
  have ap : 0 < a := by linarith
  have r := (mul_le_mul_of_nonneg_right u.le _hc).trans_lt (mul_lt_mul_of_pos_left v (by positivity))
  nlinarith [mul_pos dp ap]
open Finset

/- A cell of a certificate prices the intersection inequality with the indicated
two masks. Repeating the same mask prices its upper bound one. -/
abbrev Charge := ℕ × ℕ × ℕ
abbrev Certificate := ℕ × List Charge

def delta (p : Charge) (s : ℕ) : ℤ :=
  (if s = p.2.1 then (p.1 : ℤ) else 0) +
  (if s = p.2.2 then (p.1 : ℤ) else 0) -
  (if s = (p.2.1 &&& p.2.2) then (p.1 : ℤ) else 0)

def changeBy (ps : List Charge) (s : ℕ) : ℤ :=
  (ps.map (fun p => delta p s)).sum

def budget (ps : List Charge) : ℤ := (ps.map (fun p => (p.1 : ℤ))).sum

def validPrices (ps : List Charge) : Bool :=
  ps.all (fun p => decide (p.2.1 < 32 ∧ p.2.2 < 32))

lemma priced (v : ℕ → ℤ)
    (meet : ∀ s t : ℕ, v s + v t ≤ 1 + v (s &&& t))
    (ps : List Charge) (h : validPrices ps = true) :
    (∑ s ∈ range 32, changeBy ps s * v s) ≤ budget ps := by
  induction ps with
  | nil => simp [changeBy,budget]
  | cons p ps ih =>
    simp [validPrices] at h
    have old := ih (by simpa [validPrices] using h.2)
    have z : (∑ s ∈ range 32, delta p s * v s) ≤ (p.1 : ℤ) := by
      have ha := h.1.1
      have hb := h.1.2
      have hc : p.2.1 &&& p.2.2 < 32 := lt_of_le_of_lt Nat.and_le_left ha
      simp only [delta,add_mul,sub_mul,sum_sub_distrib,sum_add_distrib,ite_mul,zero_mul,
        sum_ite_eq',mem_range,ha,hb,hc,if_true]
      have hmul := mul_le_mul_of_nonneg_left (meet p.2.1 p.2.2) (Int.natCast_nonneg p.1)
      simpa only [mul_add,mul_one,sub_le_iff_le_add] using hmul
    simpa only [changeBy,budget,List.map_cons,List.sum_cons,add_mul,sum_add_distrib]
      using add_le_add z old

def residual (c : ℕ → ℤ) (p : Certificate) (s : ℕ) : ℤ :=
  (p.1 : ℤ) * c s + changeBy p.2 s

def contribution (yes : ℕ → Bool) (c : ℕ → ℤ) (p : Certificate) (s : ℕ) : ℤ :=
  if yes s then residual c p s else 0

def checkLocal (yes no : ℕ → Bool) (c : ℕ → ℤ) (p : Certificate) : Bool :=
  decide (0 < p.1) && validPrices p.2 &&
  (List.range 32).all (fun s => decide (0 ≤ residual c p s) || yes s || no s) &&
  decide (budget p.2 ≤ ((List.range 32).map (contribution yes c p)).sum)

lemma certified (yes no : ℕ → Bool) (c : ℕ → ℤ) (p : Certificate)
    (hc : checkLocal yes no c p = true)
    (v : ℕ → ℤ) (pos : ∀ s, 0 ≤ v s)
    (meet : ∀ s t : ℕ, v s + v t ≤ 1 + v (s &&& t))
    (hyes : ∀ s, yes s = true → v s = 1)
    (hno : ∀ s, no s = true → v s = 0) :
    0 ≤ ∑ s ∈ range 32, c s * v s := by
  simp only [checkLocal,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,Bool.or_eq_true] at hc
  obtain ⟨⟨⟨hp,hvalid⟩,hcases⟩,hcost⟩ := hc
  have hbase : budget p.2 ≤ ∑ s ∈ range 32, contribution yes c p s := by
    rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
    exact hcost
  have htotal : budget p.2 ≤ ∑ s ∈ range 32, residual c p s * v s := by
    apply hbase.trans
    refine sum_le_sum fun s hs => ?_
    unfold contribution
    by_cases h : yes s = true
    · simp [h,hyes s h]
    rw [if_neg h]
    rcases hcases s (mem_range.mp hs) with (hn|hy)|hn
    · exact mul_nonneg hn (pos s)
    · contradiction
    · simp [hno s hn]
  simp only [residual,add_mul,mul_assoc,sum_add_distrib,← mul_sum] at htotal
  have hpriced := priced v meet p.2 hvalid
  have hscale : 0 < (p.1 : ℤ) := by exact_mod_cast hp
  apply nonneg_of_mul_nonneg_right _ hscale
  omega
def mask (s : ℕ) : Finset (Fin 5) := univ.filter (fun i => s.testBit i.val)
lemma mask_meet (s t : ℕ) : mask (s &&& t) = mask s ∩ mask t := by
  ext i
  simp [mask,Nat.testBit_and]

def hit (D : Finset (Finset α)) (f : Fin 5 ↪ α) (s : ℕ) : ℤ :=
  if (mask s).map f ∈ D then 1 else 0

lemma hit_meet {D : Finset (Finset α)}
    (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D) (f : Fin 5 ↪ α) (s t : ℕ) :
    hit D f s + hit D f t ≤ 1 + hit D f (s &&& t) := by
  simp only [hit,mask_meet,map_inter]
  split_ifs with a b c <;> first | omega | exact (c (meet _ a _ b)).elim

def prices (a b c d e : Fin 4) (second : Bool) : Certificate :=
  match a.val,b.val,c.val,d.val,e.val,second with
  | 0,1,1,1,1,false => (1, [(2, 7, 7), (2, 11, 11), (2, 13, 13), (12, 15, 15), (2, 19, 19), (2, 21, 21), (12, 23, 23), (2, 25, 25), (12, 27, 27), (12, 29, 29), (22, 31, 31)])
  | 0,1,1,1,1,true => (1, [(4, 23, 27), (4, 19, 19), (4, 13, 13), (4, 15, 29), (8, 31, 31)])
  | 0,1,1,1,2,false => (1, [(4, 7, 7), (4, 11, 11), (4, 13, 13), (14, 15, 15), (10, 23, 27), (10, 19, 29), (20, 31, 31)])
  | 0,1,1,1,2,true => (1, [(2, 7, 7), (2, 11, 11), (2, 13, 13), (6, 15, 15), (1, 27, 29), (1, 23, 27), (1, 23, 29), (6, 31, 31)])
  | 0,1,1,1,3,false => (1, [(7, 7, 7), (7, 11, 11), (7, 13, 13), (17, 15, 15)])
  | 0,1,1,1,3,true => (1, [(2, 7, 7), (2, 11, 11), (2, 13, 13), (6, 15, 15)])
  | 0,1,1,2,2,false => (1, [(6, 7, 7), (2, 19, 29), (2, 21, 27), (8, 15, 15), (2, 13, 27), (4, 15, 27), (12, 23, 23), (6, 11, 29), (18, 31, 31)])
  | 0,1,1,2,2,true => (1, [(4, 7, 7), (4, 15, 15), (4, 23, 23), (4, 31, 31)])
  | 0,1,1,2,3,false => (1, [(9, 7, 7), (5, 11, 13), (15, 15, 15)])
  | 0,1,1,2,3,true => (1, [(4, 7, 7), (4, 15, 15)])
  | 0,1,1,3,3,false => (1, [(12, 7, 7)])
  | 0,1,1,3,3,true => (1, [(4, 7, 7)])
  | 0,1,2,2,2,false => (1, [(2, 11, 29), (2, 11, 11), (8, 15, 15), (4, 19, 19), (10, 23, 23), (10, 27, 27), (2, 15, 28), (4, 7, 29), (16, 31, 31)])
  | 0,1,2,2,2,true => (1, [(2, 7, 7), (2, 11, 11), (2, 15, 15), (2, 19, 19), (2, 23, 23), (2, 27, 27), (2, 31, 31)])
  | 0,1,2,2,3,false => (1, [(4, 7, 7), (7, 11, 11), (3, 7, 13), (13, 15, 15)])
  | 0,1,2,2,3,true => (1, [(2, 7, 7), (2, 11, 11), (2, 15, 15)])
  | 0,1,2,3,3,false => (1, [(10, 7, 7)])
  | 0,1,2,3,3,true => (1, [(2, 7, 7)])
  | 0,2,2,2,2,false => (1, [(4, 7, 29), (2, 7, 30), (2, 21, 27), (2, 22, 26), (2, 22, 28), (2, 11, 29), (2, 13, 27), (2, 25, 30), (6, 30, 30), (4, 7, 27), (8, 15, 23), (2, 19, 29), (2, 14, 26), (2, 14, 28), (14, 31, 31)])
  | 0,2,2,2,3,false => (2, [(3, 3, 3), (5, 11, 13), (2, 6, 6), (3, 9, 9), (3, 5, 5), (2, 10, 10), (5, 7, 11), (2, 12, 12), (5, 7, 13), (14, 14, 14), (22, 15, 15)])
  | 0,2,2,3,3,false => (1, [(2, 3, 3), (2, 5, 5), (4, 6, 6), (8, 7, 7)])
  | 0,2,3,3,3,false => (1, [(5, 3, 3)])
  | 2,2,2,2,2,false => (1, [(3, 6, 6), (9, 15, 23), (3, 13, 27), (3, 21, 28), (6, 7, 30), (3, 19, 29), (3, 11, 30), (3, 22, 27), (3, 7, 27), (3, 25, 26), (3, 14, 29), (3, 7, 29), (15, 31, 31)])
  | 2,2,2,2,3,false => (1, [(6, 11, 13), (6, 9, 9), (6, 6, 6), (6, 7, 14), (12, 15, 15)])
  | 2,2,2,3,3,false => (1, [(3, 3, 3), (3, 5, 5), (3, 6, 6), (9, 7, 7)])
  | 2,2,3,3,3,false => (1, [(6, 3, 3)])
  | _,_,_,_,_,_ => (1,[])

/-- The four labels are the center, one of its leaves, any other
    active representative, and a position unused in the trace. -/
def wt (second : Bool) (t : Fin 4) : ℕ :=
  if second then (if t = 1 then 2 else 0)
  else if t = 0 then 2 else if t = 1 then 5 else if t = 2 then 3 else 0

def floorScore (second : Bool) (k : ℕ) : ℤ :=
  if second then [0,-6,0,3,8][k]?.getD 0 else [0,2,4,1,-10][k]?.getD 0

def required (y : Fin 5 → Fin 4) (s : ℕ) : Bool :=
  decide (s = 0 ∨ (∃ i : Fin 5, (y i = 0 ∨ y i = 2) ∧ mask s = {i}) ∨
    (∃ i : Fin 5, y i = 1 ∧ mask s = {0,i}))

def forbidden (y : Fin 5 → Fin 4) (s : ℕ) : Bool :=
  decide (∃ i : Fin 5, i ∈ mask s ∧ (y i = 3 ∨ y i = 1 ∧ 0 ∉ mask s))

def offset (y : Fin 5 → Fin 4) (second : Bool) : ℤ :=
  floorScore second ((univ.filter fun i => y i = 1).card)

def cost (y : Fin 5 → Fin 4) (second : Bool) (s : ℕ) : ℤ :=
  (∑ i : Fin 5, (wt second (y i) : ℤ) * (if i ∈ mask s then -1 else 1)) -
    if s = 0 then offset y second else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem all_prices : ∀ a b c d e : Fin 4, a ≤ b → b ≤ c → c ≤ d → d ≤ e →
    b ≠ 0 → a ≠ 1 → ∀ u : Bool,
      let y : Fin 5 → Fin 4 := ![a,b,c,d,e]
      checkLocal (required y) (forbidden y) (cost y u) (prices a b c d e u) = true := by
  decide +kernel

def score (D : Finset (Finset α)) (i : α) : ℤ :=
  (D.card : ℤ) - 2 * ((D.filter (i ∈ ·)).card : ℤ)

lemma zero_mask : mask 0 = ∅ := by decide +kernel

lemma rearrange (D : Finset (Finset α)) (bot : ∅ ∈ D)
    (T : Finset α) (sub : ∀ X ∈ D, X ⊆ T)
    (f : Fin 5 ↪ α) (hf : univ.map f = T)
    (y : α → Fin 4) (u : Bool) :
    (∑ s ∈ range 32, cost (y ∘ f) u s * hit D f s) =
      (∑ i ∈ T, (wt u (y i) : ℤ) * score D i) -
        floorScore u (T.filter fun i => y i = 1).card := by
  let L := (univ : Finset (Finset (Fin 5))).filter fun X => X.map f ∈ D
  have lm (X : Finset (Fin 5)) : X ∈ L ↔ X.map f ∈ D := by simp [L]
  have es : L.map (mapEmbedding f).toEmbedding = D := by
    ext A
    constructor
    · intro h
      obtain ⟨X,hX,rfl⟩ := mem_map.mp h
      exact (lm _).mp hX
    · intro hD
      have hT := sub _ hD
      rw [← hf] at hT
      obtain ⟨X,_,rfl⟩ := subset_map_iff.mp hT
      exact mem_map.mpr ⟨X,(lm _).mpr hD,rfl⟩
  have bij : ∀ s ∈ range 32, ∀ t ∈ range 32, mask s = mask t → s = t := by decide +kernel
  have total : (range 32).image mask = (univ : Finset (Finset (Fin 5))) := by decide +kernel
  let g (X : Finset (Fin 5)) :=
    ∑ i : Fin 5, (wt u (y (f i)) : ℤ) * (if i ∈ X then -1 else 1)
  have st : (∑ s ∈ range 32, g (mask s) * hit D f s) =
      ∑ i ∈ T, (wt u (y i) : ℤ) * score D i := by
    calc
      _ = ∑ s ∈ range 32, if (mask s).map f ∈ D then g (mask s) else 0 := by
        simp only [hit,mul_ite,mul_zero,mul_one]
      _ = ∑ X : Finset (Fin 5), if X.map f ∈ D then g X else 0 := by
        rw [← total,sum_image (fun s hs t ht he => bij s hs t ht he)]
      _ = ∑ X ∈ L, g X := by rw [← sum_filter]
      _ = _ := by
        unfold g
        rw [sum_comm,← es,← hf,sum_map]
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_sum]
        exact congrArg (fun z : ℤ => (wt u (y (f i)) : ℤ) * z)
          ((score_map f L i).trans (score_as_sum L i)).symm
  have first : hit D f 0 = 1 := by simp [hit,zero_mask,bot]
  have ofs : offset (y ∘ f) u = floorScore u (T.filter fun i => y i = 1).card := by
    rw [← hf,filter_map,card_map]
    rfl
  simp only [cost,sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq',mem_range,
    show 0 < 32 by decide,if_true,first,mul_one,ofs]
  exact congrArg (fun z : ℤ => z - floorScore u (T.filter fun i => y i = 1).card) st

lemma arrange {n : ℕ} (T : Finset (Fin n)) (y : Fin n → Fin 4) (sz : T.card = 5) :
    ∃ f : Fin 5 ↪ Fin n, univ.map f = T ∧ Monotone (y ∘ f) := by
  let e : Fin n ↪ Lex (Fin 4 × Fin n) :=
    ⟨fun i => toLex (y i,i), fun _ _ h => congrArg (fun z => (ofLex z).2) h⟩
  let Z := T.map e
  have num : Z.card = 5 := (card_map _).trans sz
  let g := Z.orderEmbOfFin num
  have mg : univ.map g.toEmbedding = T.map e := Z.map_orderEmbOfFin_univ num
  have mem (i : Fin 5) : g i ∈ T.map e := by
    rw [← mg]
    exact mem_map.mpr ⟨i,mem_univ i,rfl⟩
  choose h inside eq using fun i => mem_map.mp (mem i)
  let f : Fin 5 ↪ Fin n := ⟨h,fun i j he => g.injective ((eq i).symm.trans
    ((congrArg e he).trans (eq j)))⟩
  refine ⟨f,?_,?_⟩
  · have z : f.trans e = g.toEmbedding := Function.Embedding.ext eq
    apply (mapEmbedding e).injective
    change (univ.map f).map e = T.map e
    rw [map_map,z,mg]
  · intro i j ij
    have le : e (h i) ≤ e (h j) := by rw [eq,eq]; exact g.monotone ij
    exact Prod.Lex.monotone_fst _ _ le

/-- All feasible traces after collapsing repeated membership columns. -/
lemma local_table {n : ℕ} (T : Finset (Fin n)) (y : Fin n → Fin 4) (sz : T.card = 5)
    (D : Finset (Finset (Fin n))) (sub : ∀ X ∈ D, X ⊆ T)
    (bot : ∅ ∈ D) (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (b : Fin n) (zero : ∀ i ∈ T, y i = 0 ↔ i = b)
    (single : ∀ i ∈ T, y i = 0 ∨ y i = 2 → {i} ∈ D)
    (pair : ∀ i ∈ T, y i = 1 → {b,i} ∈ D)
    (allowed : ∀ X ∈ D, ∀ i ∈ X, y i ≠ 3 ∧ (y i = 1 → b ∈ X))
    (u : Bool) :
    floorScore u (T.filter fun i => y i = 1).card ≤
      ∑ i ∈ T, (wt u (y i) : ℤ) * score D i := by
  obtain ⟨f,ft,mono⟩ := arrange T y sz
  have fi (i : Fin 5) : f i ∈ T := by rw [← ft]; exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  let r := y ∘ f
  have leaf (i : Fin 5) (h : r i = 1) : f 0 = b := by
    have bt := sub _ (pair _ (fi i) h) (mem_insert_self _ _)
    rw [← ft] at bt
    obtain ⟨j,_,hj⟩ := mem_map.mp bt
    have le : r 0 ≤ r j := mono (Fin.zero_le _)
    have z : r j = 0 := (zero _ (fi j)).mpr hj
    exact (zero _ (fi 0)).mp (le_antisymm (le.trans_eq z) (Fin.zero_le _))
  have a : r 1 ≠ 0 := by
    intro h
    have h0 : r 0 = 0 := le_antisymm ((mono (show (0:Fin 5) ≤ 1 by decide)).trans_eq h)
      (Fin.zero_le _)
    exact (by decide : (0 : Fin 5) ≠ 1) (f.injective (((zero _ (fi 0)).mp h0).trans
      ((zero _ (fi 1)).mp h).symm))
  have c : r 0 ≠ 1 := fun h =>
    (by decide : (0 : Fin 4) ≠ 1) (((zero _ (fi 0)).mpr (leaf 0 h)).symm.trans h)
  have fine := all_prices (r 0) (r 1) (r 2) (r 3) (r 4) (mono (by decide : (0:Fin 5) ≤ 1))
    (mono (by decide : (1:Fin 5) ≤ 2)) (mono (by decide : (2:Fin 5) ≤ 3))
    (mono (by decide : (3:Fin 5) ≤ 4)) a c u
  have eq : ![r 0,r 1,r 2,r 3,r 4] = r := by funext i; fin_cases i <;> rfl
  dsimp only at fine
  rw [eq] at fine
  have yes (s) (hs : required r s = true) : hit D f s = 1 := by
    unfold hit
    apply if_pos
    rcases of_decide_eq_true hs with e | ⟨i,h,e⟩ | ⟨i,h,e⟩
    · simpa only [e,zero_mask,map_empty] using bot
    · rw [e,map_singleton]
      exact single _ (fi i) h
    · rw [e,map_insert,map_singleton,leaf i h]
      exact pair _ (fi i) h
  have no (s) (hs : forbidden r s = true) : hit D f s = 0 := by
    unfold hit
    apply if_neg
    intro h
    obtain ⟨i,hi,forbid⟩ := of_decide_eq_true hs
    have z := allowed _ h (f i) (mem_map.mpr ⟨i,hi,rfl⟩)
    rcases forbid with ne|⟨he,out⟩
    · exact z.1 ne
    · have h0 := z.2 he
      rw [← leaf i he,mem_map'] at h0
      exact out h0
  have nn (s) : 0 ≤ hit D f s := by unfold hit; split <;> omega
  have result := certified _ _ _ _ fine _ nn (hit_meet closed f) yes no
  rw [show r = y ∘ f from rfl, rearrange D bot T sub f ft y u] at result
  exact sub_nonneg.mp result

def impliesIn (D : Finset (Finset α)) (i j : α) := ∀ X ∈ D, i ∈ X → j ∈ X

noncomputable def core (D : Finset (Finset α)) (U : Finset α) (i : α) :=
  U.filter (impliesIn D i)

def compactForm (D : Finset (Finset α)) (U : Finset α) :=
  ∀ i ∈ U, (core D U i).card ≤ 3 ∧
    (3 ≤ (core D U i).card → ∀ j ∈ core D U i, impliesIn D j i)

lemma core_exists (D : Finset (Finset α)) (U : Finset α)
    (sub : ∀ X ∈ D, X ⊆ U) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    {i : α} {X : Finset α} (xd : X ∈ D) (ix : i ∈ X) :
    core D U i ∈ D ∧ core D U i ⊆ X := by
  obtain ⟨h,prop⟩ := OMA.ZeroSinks.properties D meet i
  obtain ⟨e,k⟩ := prop X xd ix
  have eq : core D U i = _ := show core D U i = (if z : (D.filter (i ∈ ·)).Nonempty then
      Classical.choose ((D.filter (i ∈ ·)).exists_min_image Finset.card z) else {i}) from by
    refine Subset.antisymm (fun j hj => (mem_filter.mp hj).2 _ e h) ?_
    intro j hj
    exact mem_filter.mpr ⟨sub _ e hj,fun A ad ia => (prop A ad ia).2 hj⟩
  rw [eq]
  exact ⟨e,k⟩

lemma only_center (D : Finset (Finset α)) (U : Finset α)
    (sub : ∀ X ∈ D, X ⊆ U) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (shape : compactForm D U) (size : 5 < U.card) (b : α)
    (unique : ∀ j ∈ U, {j} ∈ D → ∀ i ∈ U, i ≠ j → impliesIn D i j → j = b)
    {i j : α} (iu : i ∈ U) (ju : j ∈ U) (ij : impliesIn D i j) (ji : ¬ impliesIn D j i) :
    j = b ∧ {j,i} ∈ D := by
  have ne : j ≠ i := by rintro rfl; contradiction
  have jj : j ∈ core D U i := mem_filter.mpr ⟨ju,ij⟩
  have ii : i ∈ core D U i := mem_filter.mpr ⟨iu,fun _ _ h => h⟩
  have cap : (core D U i).card ≤ 2 :=
    Nat.le_of_not_gt fun h => ji ((shape i iu).2 h j jj)
  have eq : ({j,i} : Finset α) = core D U i :=
    eq_of_subset_of_card_le (insert_subset jj (singleton_subset_iff.mpr ii))
      (by simpa [ne] using cap)
  have pair : ({j,i} : Finset α) ∈ D := by
    rw [eq]
    by_cases some : ∃ X ∈ D, i ∈ X
    · obtain ⟨X,hX,h⟩ := some
      exact (core_exists D U sub meet hX h).1
    · exact False.elim (by
        have all : U ⊆ core D U i := fun z hz =>
          mem_filter.mpr ⟨hz,fun X xd ix => (some ⟨X,xd,ix⟩).elim⟩
        have := card_le_card all
        omega)
  unfold impliesIn at ji
  push Not at ji
  obtain ⟨X,xd,jx,ix⟩ := ji
  have sing : ({j,i} : Finset α) ∩ X = {j} := by
    ext z
    simp only [mem_inter,mem_insert,mem_singleton]
    grind
  exact ⟨unique _ ju (sing ▸ meet _ pair _ xd) _ iu ne.symm ij,pair⟩

def Separates (D : Finset (Finset α)) (J : Finset α) :=
  ∀ X ∈ D, ∀ Y ∈ D, X ∩ J = Y ∩ J → X = Y

lemma representatives {n : ℕ} (D : Finset (Finset (Fin n))) (U : Finset (Fin n))
    (sub : ∀ X ∈ D, X ⊆ U) :
    ∃ J ⊆ U, Separates D J ∧
      ∀ i ∈ J, ∀ j ∈ J, impliesIn D i j → impliesIn D j i → i = j := by
  let R (i) (j) := ∀ X ∈ D, i ∈ X ↔ j ∈ X
  let J := U.filter fun i => ∀ j ∈ U, R i j → i ≤ j
  have rep (i) (iu : i ∈ U) : ∃ j ∈ J, R i j := by
    let A := U.filter (R i)
    have ne : A.Nonempty := ⟨i,mem_filter.mpr ⟨iu,fun X _ => Iff.rfl⟩⟩
    have mem := mem_filter.mp (min'_mem A ne)
    refine ⟨A.min' ne,mem_filter.mpr ⟨mem.1,?_⟩,mem.2⟩
    intro k ku kr
    exact min'_le A _ (mem_filter.mpr ⟨ku,fun X xd => (mem.2 X xd).trans (kr X xd)⟩)
  refine ⟨J,filter_subset _ _,?_,?_⟩
  · intro X xd Y yd eq
    ext i
    by_cases h : i ∈ U
    · obtain ⟨j,jm,r⟩ := rep i h
      rw [r X xd,r Y yd]
      simpa only [mem_inter,jm,and_true] using
        (show j ∈ X ∩ J ↔ j ∈ Y ∩ J by rw [eq])
    · exact iff_of_false (fun hx => h (sub _ xd hx)) (fun hy => h (sub _ yd hy))
  · intro i hi j hj ij ji
    exact le_antisymm
      ((mem_filter.mp hi).2 j (mem_filter.mp hj).1 (fun X xd => ⟨ij X xd,ji X xd⟩))
      ((mem_filter.mp hj).2 i (mem_filter.mp hi).1 (fun X xd => ⟨ji X xd,ij X xd⟩))

def Star (D : Finset (Finset α)) (U J L : Finset α) (b : α) : Prop :=
  b ∈ J ∧ {b} ∈ D ∧ J ⊆ U ∧ Separates D J ∧ L ⊆ J ∧ b ∉ L ∧ L.Nonempty ∧
  (∀ i ∈ L, impliesIn D i b ∧ {b,i} ∈ D) ∧
  ∀ i ∈ J, i ∉ L → ∀ X ∈ D, i ∈ X → ∃ A ∈ D, A ⊆ X ∧ A ∩ J = {i}

lemma make_star {n : ℕ} (D : Finset (Finset (Fin n))) (U : Finset (Fin n))
    (sub : ∀ X ∈ D, X ⊆ U) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (bot : ∅ ∈ D) (shape : compactForm D U) (size : 5 < U.card) (b : Fin n)
    (bd : {b} ∈ D) (a : Fin n) (au : a ∈ U) (ab : a ≠ b) (forces : impliesIn D a b)
    (unique : ∀ j ∈ U, {j} ∈ D → ∀ i ∈ U, i ≠ j → impliesIn D i j → j = b) :
    ∃ J L, Star D U J L b := by
  obtain ⟨J,ju,sep,rep⟩ := representatives D U sub
  have bj : b ∈ J := by
    by_contra h
    have e : ({b} : Finset (Fin n)) ∩ J = ∅ ∩ J := by simp [h]
    have := sep _ bd _ bot e
    simp at this
  let L := (J.erase b).filter fun i => impliesIn D i b
  have lj : L ⊆ J := (filter_subset _ _).trans (erase_subset _ _)
  have he (i) (ne : i ≠ b) : ¬ impliesIn D b i := fun f =>
    ne (mem_singleton.mp (f _ bd (mem_singleton_self _)))
  have ad := (only_center D U sub meet shape size b unique au (ju bj) forces (he a ab)).2
  have aj : a ∈ J := by
    by_contra h
    have e : ({b,a} : Finset (Fin n)) ∩ J = {b} ∩ J := by
      ext z
      simp only [mem_inter,mem_insert,mem_singleton]
      grind
    have eq := sep _ ad _ bd e
    have am : a ∈ ({b,a} : Finset (Fin n)) := by simp
    rw [eq] at am
    exact ab (mem_singleton.mp am)
  refine ⟨J,L,bj,bd,ju,sep,lj,fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl,
    ⟨a,mem_filter.mpr ⟨mem_erase.mpr ⟨ab,aj⟩,forces⟩⟩,?_,?_⟩
  · intro i hi
    have z := (mem_filter.mp hi).2
    exact ⟨z,(only_center D U sub meet shape size b unique (ju (lj hi)) (ju bj) z
      (he i (mem_erase.mp (mem_filter.mp hi).1).1)).2⟩
  · intro i ij il X xd ix
    obtain ⟨d,k⟩ := core_exists D U sub meet xd ix
    refine ⟨_,d,k,?_⟩
    ext j
    rw [mem_inter,mem_singleton]
    constructor
    · rintro ⟨hj,jj⟩
      have f := (mem_filter.mp hj).2
      by_cases ji : impliesIn D j i
      · exact rep j jj i ij ji f
      have jb := (only_center D U sub meet shape size b unique (ju ij) (ju jj) f ji).1
      subst j
      by_contra e
      exact il (mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm e,ij⟩,f⟩)
    · rintro rfl
      exact ⟨mem_filter.mpr ⟨ju ij,fun _ _ h => h⟩,ij⟩

lemma image_score (E : Finset (Finset α)) (J : Finset α)
    (sep : Separates E J) (i : α) (ij : i ∈ J) :
    score (E.image fun X => X ∩ J) i = score E i := by
  let f (X : Finset α) := X ∩ J
  have inj : Set.InjOn f E := fun X hX Y hY he => sep X hX Y hY he
  have small : Set.InjOn f ↑(E.filter (i ∈ ·)) :=
    fun X hx Y hy h => sep _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 h
  have eq : (E.image f).filter (i ∈ ·) = (E.filter (i ∈ ·)).image f := by
    ext A
    constructor
    · intro h
      obtain ⟨e,ia⟩ := mem_filter.mp h
      obtain ⟨X,hx,rfl⟩ := mem_image.mp e
      exact mem_image.mpr ⟨X,mem_filter.mpr ⟨hx,(mem_inter.mp ia).1⟩,rfl⟩
    · intro h
      obtain ⟨X,hx,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hx).1,
        mem_inter.mpr ⟨(mem_filter.mp hx).2,ij⟩⟩
  change score (E.image f) i = _
  rw [score,eq,card_image_of_injOn inj,card_image_of_injOn small]
  rfl

def role (J L : Finset α) (b i : α) : Fin 4 :=
  if i = b then 0 else if i ∈ L then 1 else if i ∈ J then 2 else 3

def gain (D : Finset (Finset α)) (T : Finset α) (w : α → ℕ) :=
  ∑ i ∈ T, (w i : ℤ) * score (D.filter (· ⊆ T)) i

lemma window {n : ℕ} (D : Finset (Finset (Fin n))) (U J L : Finset (Fin n)) (b : Fin n)
    (bot : ∅ ∈ D) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (cfg : Star D U J L b) (T : Finset (Fin n)) (sz : T.card = 5) (u : Bool) :
    (if b ∈ T then floorScore u (T ∩ L).card else 0) ≤
      gain D T (fun i => wt u (role J L b i)) := by
  obtain ⟨bj,bd,ju,sep,lj,bl,ne,leaves,atoms⟩ := cfg
  let E := D.filter (· ⊆ T)
  let G := E.image fun X => X ∩ J
  let A := J.filter fun i => ∃ X ∈ E, i ∈ X
  let y (i) := if i ∈ A then role J L b i else 3
  have ge (X) (h : X ∈ E) : X ∩ J ∈ G := mem_image_of_mem _ h
  have gb : ∅ ∈ G := by simpa using ge ∅ (mem_filter.mpr ⟨bot,empty_subset _⟩)
  have gs (X) (h : X ∈ G) : X ⊆ T := by
    obtain ⟨V,hv,rfl⟩ := mem_image.mp h
    exact inter_subset_left.trans (mem_filter.mp hv).2
  have gm (X) (h : X ∈ G) (Y) (k : Y ∈ G) : X ∩ Y ∈ G := by
    obtain ⟨V,hv,rfl⟩ := mem_image.mp h
    obtain ⟨W,hw,rfl⟩ := mem_image.mp k
    have e : V ∩ J ∩ (W ∩ J) = V ∩ W ∩ J := by ext; simp
    rw [e]
    exact ge _ (mem_filter.mpr ⟨meet _ (mem_filter.mp hv).1 _ (mem_filter.mp hw).1,
      inter_subset_left.trans (mem_filter.mp hv).2⟩)
  have center (bt : b ∈ T) : b ∈ A := mem_filter.mpr ⟨bj, {b},
    mem_filter.mpr ⟨bd,singleton_subset_iff.mpr bt⟩,mem_singleton_self _⟩
  have zero (i) (it : i ∈ T) : y i = 0 ↔ i = b := by
    by_cases h : i = b
    · subst i; simp [y,center it,role]
    · simp [y,role,h]; split_ifs <;> decide
  have one (i) : y i = 1 ↔ i ∈ L ∧ i ∈ A := by
    by_cases h : i = b
    · subst i; simp [y,role,bl]; split <;> decide
    · simp only [y,role,h,if_false]
      split_ifs <;> grind
  have single (i) (it : i ∈ T) (hi : y i = 0 ∨ y i = 2) : {i} ∈ G := by
    have ia : i ∈ A := by
      by_contra h
      simp [y,h] at hi
    have il : i ∉ L := by
      intro h
      rw [(one i).mpr ⟨h,ia⟩] at hi
      contradiction
    obtain ⟨ij,X,xe,ix⟩ := mem_filter.mp ia
    obtain ⟨V,vd,vx,eq⟩ := atoms i ij il X (mem_filter.mp xe).1 ix
    rw [← eq]
    exact ge _ (mem_filter.mpr ⟨vd,vx.trans (mem_filter.mp xe).2⟩)
  have pair (i) (it : i ∈ T) (hi : y i = 1) : {b,i} ∈ G := by
    obtain ⟨il,ia⟩ := (one i).mp hi
    obtain ⟨ij,X,xe,ix⟩ := mem_filter.mp ia
    have bt := (mem_filter.mp xe).2 ((leaves _ il).1 _ (mem_filter.mp xe).1 ix)
    have h := ge {b,i} (mem_filter.mpr ⟨(leaves _ il).2,
      insert_subset bt (singleton_subset_iff.mpr it)⟩)
    rwa [inter_eq_left.mpr (insert_subset bj (singleton_subset_iff.mpr ij))] at h
  have allowed (X) (xg : X ∈ G) (i) (ix : i ∈ X) :
      y i ≠ 3 ∧ (y i = 1 → b ∈ X) := by
    obtain ⟨V,ve,rfl⟩ := mem_image.mp xg
    obtain ⟨iv,ij⟩ := mem_inter.mp ix
    have ia : i ∈ A := mem_filter.mpr ⟨ij,V,ve,iv⟩
    constructor
    · simp only [y,ia,if_true,role,ij]; split_ifs <;> decide
    · exact fun h => mem_inter.mpr ⟨(leaves _ ((one _).mp h).1).1 _ (mem_filter.mp ve).1 iv,bj⟩
  have bound := local_table T y sz G gs gb gm b zero single pair allowed u
  have count : (T.filter fun i => y i = 1) = if b ∈ T then T ∩ L else ∅ := by
    split <;> rename_i bt
    · ext i
      rw [mem_filter,one,mem_inter]
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,mem_filter.mpr ⟨lj h.2,{b,i},
        mem_filter.mpr ⟨(leaves _ h.2).2,insert_subset bt (singleton_subset_iff.mpr h.1)⟩,
        by simp⟩⟩⟩
    · exact eq_empty_iff_forall_notMem.mpr fun i h => bt
        (gs _ (pair i (mem_filter.mp h).1 (mem_filter.mp h).2) (mem_insert_self _ _))
  have lift : (if b ∈ T then floorScore u (T ∩ L).card else 0) =
      floorScore u (T.filter fun i => y i = 1).card := by
    rw [count]
    split <;> cases u <;> rfl
  rw [lift]
  refine bound.trans (sum_le_sum fun i _ => ?_)
  change (wt u (y i) : ℤ) * score G i ≤ (wt u (role J L b i) : ℤ) * score E i
  by_cases ia : i ∈ A
  · have se : Separates E J := fun X h Y k => sep X (mem_filter.mp h).1 Y (mem_filter.mp k).1
    rw [show y i = role J L b i by simp [y,ia],image_score E J se i (mem_filter.mp ia).1]
  · have zz : wt u (y i) = 0 := by rw [show y i = 3 by simp [y,ia]]; cases u <;> rfl
    rw [zz,Nat.cast_zero,zero_mul]
    by_cases ij : i ∈ J
    · have h : E.filter (i ∈ ·) = ∅ := eq_empty_iff_forall_notMem.mpr fun X h =>
        ia (mem_filter.mpr ⟨ij,X,(mem_filter.mp h).1,(mem_filter.mp h).2⟩)
      rw [score,h,card_empty,Nat.cast_zero,mul_zero,sub_zero]
      exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    · have h : role J L b i = 3 := by
        have ib : i ≠ b := by rintro rfl; contradiction
        simp [role,ib,ij,show i ∉ L from fun il => ij (lj il)]
      rw [h,show wt u 3 = 0 by cases u <;> rfl,Nat.cast_zero,zero_mul]

def budgetSum (V : ℕ → ℝ) (u : Bool) :=
  (floorScore u 1 : ℝ) * V 1 + (floorScore u 2 : ℝ) * V 2 +
  (floorScore u 3 : ℝ) * V 3 + (floorScore u 4 : ℝ) * V 4

lemma choose_weights (U L : Finset α) (b : α) (hb : b ∉ L)
    (x : α → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ u, 0 ≤ budgetSum (volume U L b x) u := by
  let V := volume U L b x
  have pos (i) : 0 ≤ V i := sum_nonneg fun T _ => mass_pos U hx T
  rcases two_tests _ _ _ _ (pos 1) (pos 2) (pos 3) (pos 4)
      (log_concave U L b hb x hx) with h|h
  · refine ⟨false,?_⟩
    change 0 ≤ budgetSum V false
    norm_num [budgetSum,floorScore]
    linarith
  · refine ⟨true,?_⟩
    change 0 ≤ budgetSum V true
    norm_num [budgetSum,floorScore]
    linarith

lemma partition_mass (U L : Finset α) (b : α) (hb : b ∉ L) (x : α → ℝ) (u : Bool) :
    budgetSum (volume U L b x) u =
      ∑ T ∈ U.powersetCard 5, mass U x T *
        ((if b ∈ T then floorScore u (T ∩ L).card else 0 : ℤ) : ℝ) := by
  simp only [budgetSum,volume,layer,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun T ht => ?_
  by_cases bt : b ∈ T
  · have sub : T ∩ L ⊆ T.erase b := by
      intro i hi
      obtain ⟨it,il⟩ := mem_inter.mp hi
      exact mem_erase.mpr ⟨fun h => hb (h ▸ il),it⟩
    have cap := card_le_card sub
    rw [card_erase_of_mem bt,(mem_powersetCard.mp ht).2] at cap
    have options : (T ∩ L).card = 0 ∨ (T ∩ L).card = 1 ∨ (T ∩ L).card = 2 ∨
        (T ∩ L).card = 3 ∨ (T ∩ L).card = 4 := by omega
    rcases options with e|e|e|e|e <;> simp [bt,e,mul_comm]
    cases u <;> simp [floorScore]
  · simp [bt]

lemma global_gain {n : ℕ} (D : Finset (Finset (Fin n))) (U J L : Finset (Fin n)) (b : Fin n)
    (bot : ∅ ∈ D) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (cfg : Star D U J L b) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ w : Fin n → ℕ, (∃ i ∈ U, 0 < w i) ∧
      0 ≤ ∑ T ∈ U.powersetCard 5, mass U x T * (gain D T w : ℝ) := by
  have hb : b ∉ L := cfg.2.2.2.2.2.1
  obtain ⟨u,h⟩ := choose_weights U L b hb x hx
  refine ⟨fun i => wt u (role J L b i),?_,?_⟩
  · obtain ⟨i,il⟩ := cfg.2.2.2.2.2.2.1
    have ib : i ≠ b := fun e => hb (e ▸ il)
    exact ⟨i,cfg.2.2.1 (cfg.2.2.2.2.1 il),by cases u <;> simp [wt,role,ib,il]⟩
  · rw [partition_mass U L b hb x u] at h
    exact h.trans (sum_le_sum fun T ht => mul_le_mul_of_nonneg_left
      (Int.cast_le.mpr (window D U J L b bot meet cfg T (mem_powersetCard.mp ht).2 u))
      (mass_pos U hx T))

/-- Product-weighted variant of weighted_transfer_nonzero from
    @KishanBagaria. We only require a nonnegative aggregate score. -/
lemma aggregate {U : Finset α} (F : Finset (Finset α)) (hsub : ∀ A ∈ F, A ⊆ U)
    (m : ℕ) (size : U.card = m+5) (w : α → ℕ) (hw : ∃ k ∈ U, 0 < w k)
    (x : α → ℝ)
    (bound : 0 ≤ ∑ T ∈ U.powersetCard 5, mass U x T *
      (gain (F.image fun A => U \ A) T w : ℝ)) :
    ∃ k ∈ U,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i := by
  let c (B : Finset α) := ∏ i ∈ B, x i
  let balance (B : Finset α) (k : α) := ((F.filter (B ⊆ ·)).card : ℤ) -
    2*((F.filter (fun A => B ⊆ A ∧ k ∉ A)).card : ℤ)
  let f (k : α) (B : Finset α) :=
    (w k : ℝ) * (c B * (if k ∈ B then 0 else (balance B k : ℝ)))
  by_contra! neg
  have bad (k) (hk : k ∈ U) : (∑ B ∈ U.powersetCard m, f k B) ≤ 0 := by
    unfold f
    rw [← mul_sum,← point_excess F hsub m c]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_neg.mpr (neg k hk)).le
  have serious : ∃ k ∈ U, (∑ B ∈ U.powersetCard m, f k B) < 0 := by
    obtain ⟨k,hk,pos⟩ := hw
    refine ⟨k,hk,?_⟩
    unfold f
    rw [← mul_sum,← point_excess F hsub m c]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast pos) (sub_neg.mpr (neg k hk))
  have hneg := sum_neg' bad serious
  rw [sum_comm] at hneg
  apply (not_lt_of_ge bound)
  refine lt_of_eq_of_lt ?_ hneg
  symm
  apply sum_bij' (fun B _ => U \ B) (fun T _ => U \ T)
  · intro B hb
    obtain ⟨bu,bc⟩ := mem_powersetCard.mp hb
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset bu,size,bc];omega⟩
  · intro T ht
    obtain ⟨tu,tc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset tu,size,tc];omega⟩
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  intro B hB
  have bu := (mem_powersetCard.mp hB).1
  have eq : gain (F.image fun A => U \ A) (U \ B) w =
      ∑ i ∈ U \ B, (w i : ℤ) * balance B i := by
    refine sum_congr rfl fun i hi => ?_
    exact congrArg (fun z : ℤ => (w i : ℤ) * z) (complement_score hsub bu (mem_sdiff.mp hi).1)
  rw [eq,mass,Finset.sdiff_sdiff_eq_self bu,Int.cast_sum,mul_sum,sdiff_eq_filter,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases ib : i ∈ B
  · simp [f,ib]
  · simp [f,c,ib]; ring

end OneCenter

open OneCenter Finset OMA.FiveTransport

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H2_R1_H2_R2_H1_R1.H4 := by
  intro n m F x pos top unions _ nn
  obtain ⟨U,hU,size,hsub,_,num⟩ := top
  let D := F.image fun A => U \ A
  have sub : ∀ X ∈ D, X ⊆ U := by
    intro X hX
    obtain ⟨A,_,rfl⟩ := mem_image.mp hX
    exact sdiff_subset
  have bot : ∅ ∈ D := complement_empty hU
  have meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D := complement_closed unions
  rcases OMA.ZeroSinks.forced_support U D sub bot meet with ⟨i,iu,win⟩ | shape
  · let w (j) := if j = i then 1 else 0
    suffices h : 0 ≤ ∑ T ∈ U.powersetCard 5, mass U x T * (gain D T w : ℝ) by
      obtain ⟨k,_,hk⟩ := aggregate F hsub m size w ⟨i,iu,by simp [w]⟩ x h
      exact ⟨k,hk⟩
    refine sum_nonneg fun T ht => mul_nonneg (mass_pos U nn _) ?_
    rw [← Int.cast_zero (R := ℝ),Int.cast_le]
    refine sum_nonneg fun j _ => ?_
    by_cases h : j = i
    · subst j
      exact mul_nonneg (Int.natCast_nonneg _) (win T (mem_powersetCard.mp ht).2)
    · simp [w,h]
  have single (i : Fin n) (hi : i ∈ U) : {i} ∈ D ↔ U.erase i ∈ F := by
    constructor
    · intro hiD
      obtain ⟨A,hA,h⟩ := mem_image.mp hiD
      have e : U.erase i = A := by
        ext j
        have eq : j ∈ U ∧ j ∉ A ↔ j = i := by
          simpa only [mem_sdiff,mem_singleton] using
            (show j ∈ U \ A ↔ j ∈ ({i} : Finset (Fin n)) by rw [h])
        simp only [mem_erase]
        exact ⟨fun p => Classical.byContradiction fun m => p.1 (eq.mp ⟨p.2,m⟩),
          fun hj => ⟨fun same => (eq.mpr same).2 hj, hsub _ hA hj⟩⟩
      exact e.symm ▸ hA
    · intro h
      refine mem_image.mpr ⟨_,h,?_⟩
      ext j
      simp only [mem_sdiff,mem_erase,mem_singleton]
      by_cases ji : j = i
      · subst j
        simp [hi]
      · simp [ji]
  have impl (i j : Fin n) (iu : i ∈ U) (ju : j ∈ U) :
      impliesIn D i j ↔ ∀ X ∈ F, i ∉ X → j ∉ X := by
    constructor
    · intro h X xd ix
      exact (mem_sdiff.mp (h (U \ X) (mem_image_of_mem _ xd) (mem_sdiff.mpr ⟨iu,ix⟩))).2
    · intro h V vd iv
      obtain ⟨X,xd,rfl⟩ := mem_image.mp vd
      exact mem_sdiff.mpr ⟨ju,h X xd (mem_sdiff.mp iv).2⟩
  obtain ⟨b,eq⟩ := card_eq_one.mp num
  have atb := mem_filter.mp (eq.symm ▸ (mem_singleton_self b))
  obtain ⟨bu,be,a,au,ab,h⟩ := atb
  have unique (j) (ju : j ∈ U) (jd : {j} ∈ D) (i) (iu : i ∈ U) (ne : i ≠ j)
      (ij : impliesIn D i j) : j = b := by
    apply mem_singleton.mp
    rw [← eq]
    exact mem_filter.mpr ⟨ju,(single j ju).mp jd,i,iu,ne,(impl i j iu ju).mp ij⟩
  have compact : compactForm D U := by
    intro i hi
    have replace (C : Finset (Fin n))
        (hc : C.card ≤ 3 ∧ (3 ≤ C.card → ∀ j ∈ C, ∀ X ∈ D, j ∈ X → i ∈ X))
        (eq : core D U i = C) : (core D U i).card ≤ 3 ∧
          (3 ≤ (core D U i).card → ∀ j ∈ core D U i, impliesIn D j i) := by
      rw [eq]
      exact hc
    apply replace _ (shape i hi)
    ext j
    simp only [core,mem_filter,impliesIn]
  obtain ⟨J,L,cfg⟩ := make_star D U sub meet bot compact (by omega) b
    ((single b bu).mpr be) a au ab ((impl a b au bu).mpr h) unique
  obtain ⟨w,hw,hg⟩ := global_gain D U J L b bot meet cfg x nn
  obtain ⟨k,_,hk⟩ := aggregate F hsub m size w hw x hg
  exact ⟨k,hk⟩
