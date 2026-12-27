import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1
import Mathlib
/-!
# The single odd outsider in modulus 462

There are eight multiples of three, including zero and three. Project
their anchored sums modulo 42 and 66. Each lift has at most 11 or 7 choices,
respectively. The resulting restrictions on the even points are incompatible
with the existence of an odd outsider sharing a nonunit difference with each.
-/

open Finset
namespace Mod462Odd

private def accepts (d : ℕ) (s : List ℕ) : Bool :=
  let period := 32^d - 1
  let rep := period / 31
  s.all fun a =>
    let mass := (s.map (fun x => 1 + 32^((x+d-a)%d))).prod / 2 % period
    (mass + (15 - 154/d) * rep) &&& (16 * rep) == 0

private def balance (d : ℕ) (s : List ℕ) : Bool :=
  let e := s.filter (fun x => x % 2 == 0)
  if d = 22 then decide (3 ≤ e.length) && e.all (fun x => decide (e.count x ≤ 1))
  else e.all (fun x => decide (e.count x + 2 ≤ e.length))

private def permitted (d : ℕ) (s : List ℕ) : Bool :=
  let e := (s.filter (fun x => x % 2 == 0)).length
  decide (4 < e) || (decide (d = 14) && decide (e < 3)) || balance d s || !accepts d s


private def segmentOK (d i j k : ℕ) : Bool :=
  (List.range (k+1)).all fun l =>
    (List.range (l+1)).all fun m =>
      (List.range (m+1)).all fun n =>
        permitted d [0,1,i,j,k,l,m,n]

-- Each base-32 digit is a number of outcomes in a single residue class.
-- The bit at offset four of each digit stays zero after adding 15-c.
private lemma low_digit {x y z : ℕ} (h : x &&& y = 0) (h₁ : z < 16) :
    (32*x + z) &&& (32*y + 16) = 0 := by
  have h₂ : z &&& 16 = 0 := by interval_cases z <;> decide
  have lo : ((32*x + z) &&& (32*y + 16)) % 2^5 = 0 := by
    rw [Nat.and_mod_two_pow, show 2^5 = 32 by decide,
      show (32*x + z) % 32 = z by omega, show (32*y + 16) % 32 = 16 by omega, h₂]
  have hi : ((32*x + z) &&& (32*y + 16)) / 2^5 = 0 := by
    rw [Nat.and_div_two_pow, show 2^5 = 32 by decide,
      show (32*x + z) / 32 = x by omega, show (32*y + 16) / 32 = y by omega, h]
  norm_num at lo hi
  omega

private lemma mask_bits (d c : ℕ) (hc : c ≤ 15) (u : ℕ → ℕ)
    (b : ∀ i < d, u i ≤ c) :
    let M := (32^d - 1) / 31
    let w := ∑ i ∈ range d, 32^i * u i
    w ≤ c * M ∧ (w + (15-c)*M) &&& (16*M) = 0 := by
  induction d generalizing u with
  | zero => simp
  | succ d ih =>
    have v := ih (fun i => u (i+1)) (fun i hi => b _ (by omega))
    have f : (32^(d+1)-1)/31 = 32*((32^d-1)/31)+1 := by
      have e : 31 ∣ 32^d-1 := Nat.sub_dvd_pow_sub_pow 32 1 d |>.trans (by simp)
      have : 0 < 32^d := by positivity
      have := Nat.mul_div_cancel' e
      rw [pow_succ]
      omega
    dsimp only at v ⊢
    rw [f,sum_range_succ']
    simp only [pow_succ',mul_assoc,← mul_sum,pow_zero,one_mul]
    have b0 := b 0 (by omega)
    constructor
    · nlinarith only [v.1,b0]
    · convert low_digit v.2 (show u 0 + (15-c) < 16 by omega) using 2 <;> ring

private lemma pow_cycle {d : ℕ} (hd : 0 < d) (k : ℕ) :
    32^k ≡ 32^(k%d) [MOD 32^d - 1] := by
  have h : 32^d ≡ 1 [MOD 32^d - 1] := by
    have h₀ : 32 ≤ 32^d := Nat.pow_le_pow_right (by decide : 0 < 32) hd
    change 32^d % _ = 1 % _
    rw [Nat.mod_eq_of_lt (a := 1) (by omega),Nat.mod_eq_sub_mod (by omega)]
    rw [show 32^d - (32^d - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega)]
  have hv := (Nat.ModEq.refl (n := 32^d-1) (32^(k%d))).mul (h.pow (k/d))
  rwa [← pow_mul,← pow_add,Nat.mod_add_div,one_pow,mul_one] at hv

private lemma residue_mass {α : Type} (s : Finset α) (r : α → ℕ) {d c : ℕ}
    (hd : 0 < d) (hc : c ≤ 15)
    (cap : ∀ j < d, (s.powerset.filter fun T => (∑ x ∈ T, r x)%d = j).card ≤ c) :
    let M := (32^d - 1) / 31
    ((∏ x ∈ s, (1 + 32^(r x))) % (32^d - 1) + (15-c)*M) &&& (16*M) = 0 := by
  let u := fun j => (s.powerset.filter fun T => (∑ x ∈ T, r x)%d = j).card
  have w := mask_bits d c hc u cap
  have wlt : (∑ i ∈ range d, 32^i * u i) < 32^d - 1 := by
    have := w.1.trans (Nat.mul_le_mul_right _ hc)
    have z : 32 ≤ 32^d := Nat.pow_le_pow_right (by decide : 0 < 32) hd
    omega
  have eq : (∏ x ∈ s, (1 + 32^(r x))) ≡ ∑ i ∈ range d, 32^i*u i [MOD 32^d-1] := by
    rw [prod_one_add]
    let g := fun T : Finset α => (∑ x ∈ T, r x)%d
    have a : ∀ T ∈ s.powerset, g T ∈ range d := fun _ _ => mem_range.mpr (Nat.mod_lt _ hd)
    apply Nat.ModEq.trans (b := ∑ T ∈ s.powerset, (32:ℕ)^(g T))
    · refine Nat.ModEq.sum (fun T _ => ?_)
      rw [prod_pow_eq_pow_sum]
      exact pow_cycle hd _
    · rw [← sum_fiberwise_of_maps_to a]
      apply Nat.ModEq.sum
      intro j hj
      have eg : (∑ T ∈ s.powerset with g T = j, (32:ℕ)^g T) = 32^j * u j := by
        calc
          _ = ∑ _T ∈ s.powerset with g _T = j, (32:ℕ)^j := by
            refine sum_congr rfl (fun T h => ?_)
            rw [(mem_filter.mp h).2]
          _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
      rw [eg]
  rw [Nat.ModEq] at eq
  dsimp only
  rw [eq,Nat.mod_eq_of_lt wlt]
  exact w.2

private abbrev V := ZMod 462

private abbrev centered (C : Finset V) : Prop :=
  ∀ a ∈ C, ∀ S T : Finset V, S ⊆ C.erase a → T ⊆ C.erase a → S ≠ T →
    (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)

private def coord (d : ℕ) (x : V) : ℕ := x.val / 3 % d

private lemma val_cong {d : ℕ} (hd : d = 14 ∨ d = 22)
    {a x : V} (ha : a.val%3 = 0) (hx : x.val%3 = 0) :
    (x-a).val ≡ 3*((coord d x + d - coord d a)%d) [MOD 3*d] := by
  have h : ((x-a).val + a.val)%462 = x.val := by rw [← ZMod.val_add, sub_add_cancel]
  have z := Nat.mod_mod_of_dvd ((x-a).val + a.val)
    (show 3*d ∣ 462 by rcases hd with rfl | rfl <;> decide)
  rw [h] at z
  unfold coord Nat.ModEq
  rcases hd with rfl | rfl <;> omega

-- In the fibre of multiples of three, every anchored sum is a multiple
-- of three. Its projection modulo 3d has at most 154/d possible lifts.
private lemma capacity {d : ℕ} (hd : d = 14 ∨ d = 22)
    {C : Finset V} (hC : ∀ x ∈ C, x.val%3 = 0)
    (hs : centered C) {a : V} (ha : a ∈ C) (j : ℕ) (hj : j < d) :
    ((C.erase a).powerset.filter fun T =>
      (∑ x ∈ T, ((coord d x + d - coord d a)%d))%d = j).card ≤ 154/d := by
  let y := fun T : Finset V => (∑ x ∈ T, (x-a))
  let f := fun T : Finset V => (y T).val/(3*d)
  let r := fun x : V => (coord d x + d - coord d a)%d
  have val (T : Finset V) (ht : T ⊆ C.erase a) (htj : (∑ x ∈ T, r x)%d = j) :
      (y T).val % (3*d) = 3*j := by
    have h₀ : (y T).val ≡ ∑ x ∈ T, (x-a).val [MOD 462] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp only [ZMod.natCast_zmod_val,Nat.cast_sum,y]
    have h₁ : (y T).val ≡ ∑ x ∈ T, 3*r x [MOD 3*d] := by
      apply (h₀.of_dvd (show 3*d ∣ 462 by rcases hd with rfl | rfl <;> decide)).trans
      exact Nat.ModEq.sum (fun x hx => val_cong hd (hC a ha) (hC x (mem_of_mem_erase (ht hx))))
    rw [← mul_sum,Nat.ModEq,Nat.mul_mod_mul_left,htj] at h₁
    exact h₁
  rw [← card_range (154/d)]
  refine card_le_card_of_injOn f ?_ ?_
  · intro T _
    have h := (y T).val_lt
    change (y T).val < 462 at h
    rw [mem_coe,mem_range]
    unfold f
    rcases hd with rfl | rfl <;> omega
  · intro S hS T hT hST
    obtain ⟨hS,hSj⟩ := mem_filter.mp hS
    obtain ⟨hT,hTj⟩ := mem_filter.mp hT
    have iS := mem_powerset.mp hS
    have it := mem_powerset.mp hT
    by_contra hne
    apply hs a ha S T iS it hne
    apply ZMod.val_injective
    change (y S).val = (y T).val
    have l := Nat.mod_add_div (y S).val (3*d)
    have u := Nat.mod_add_div (y T).val (3*d)
    unfold f at hST
    rw [val S iS hSj,hST] at l
    rw [val T it hTj] at u
    exact l.symm.trans u

private lemma projected_pass {d : ℕ} (hd : d = 14 ∨ d = 22)
    {C : Finset V} (hC : ∀ x ∈ C, x.val%3 = 0)
    (hs : centered C) {points : List V}
    (hn : points.Nodup) (he : points.toFinset = C)
    {s : List ℕ} (hp : s.Perm (points.map (coord d))) : accepts d s = true := by
  unfold accepts
  dsimp only
  rw [List.all_eq_true]
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (hp.mem_iff.mp ha)
  have hz' : z ∈ C := by rw [← he,List.mem_toFinset]; exact hz
  let g := fun k : ℕ => 1+(32:ℕ)^((k + d - coord d z)%d)
  have prod : (s.map g).prod = ∏ x ∈ C, g (coord d x) := by
    rw [(hp.map g).prod_eq, ← he, List.prod_toFinset _ hn, List.map_map]
    rfl
  have idz : g (coord d z) = 2 := by simp [g]
  rw [← prod_erase_mul _ (fun x => g (coord d x)) hz', idz] at prod
  rw [beq_iff_eq, prod, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  exact residue_mass _ _ (by omega : 0 < d) (by rcases hd with rfl | rfl <;> decide : 154/d ≤ 15)
    (capacity hd hC hs hz')

private def table (d : ℕ) : Prop :=
  ∀ i j k : ℕ, i < d → j ≤ i → k ≤ j → segmentOK d i j k = true

-- Sort after projecting: repeated coordinates must not be discarded.
private lemma order_six {d : ℕ} {l : List ℕ} (hl : l.length = 6)
    (hb : ∀ r ∈ l, r < d) (checks : table d) :
    ∃ s : List ℕ, s.Perm (0 :: 1 :: l) ∧ permitted d s = true := by
  let cmp := fun u v : ℕ => decide (v ≤ u)
  have ho := List.pairwise_mergeSort (le := cmp)
    (fun _ _ _ => by simp [cmp]; omega) (fun _ _ => by simp [cmp]; omega) l
  have hp := List.mergeSort_perm l cmp
  have len : (l.mergeSort cmp).length = 6 := hp.length_eq.trans hl
  generalize l.mergeSort cmp = w at ho hp len
  obtain ⟨i,t₁,rfl,h₁⟩ := List.length_eq_succ_iff.mp (show w.length = 5+1 from len)
  obtain ⟨j,t₂,rfl,h₂⟩ := List.length_eq_succ_iff.mp (show t₁.length = 4+1 from h₁)
  obtain ⟨k,t₃,rfl,h₃⟩ := List.length_eq_succ_iff.mp (show t₂.length = 3+1 from h₂)
  obtain ⟨l',t₄,rfl,h₄⟩ := List.length_eq_succ_iff.mp (show t₃.length = 2+1 from h₃)
  obtain ⟨m,t₅,rfl,h₅⟩ := List.length_eq_succ_iff.mp (show t₄.length = 1+1 from h₄)
  obtain ⟨n,t₆,rfl,h₆⟩ := List.length_eq_succ_iff.mp (show t₅.length = 0+1 from h₅)
  have ht := List.length_eq_zero_iff.mp h₆
  subst t₆
  refine ⟨_, (hp.cons 1).cons 0, ?_⟩
  have hi := hb i (hp.mem_iff.mp (by simp))
  simp only [List.pairwise_cons, List.forall_mem_cons, cmp, decide_eq_true_eq] at ho
  have ok := checks i j k hi (by tauto) (by tauto)
  unfold segmentOK at ok
  simp only [List.all_eq_true,List.mem_range] at ok
  exact ok l' (by omega) m (by omega) n (by omega)

private lemma point_list {C : Finset V} (h0 : 0 ∈ C) (h3 : 3 ∈ C) (hc : C.card = 8) :
    ∃ l : List V, l.length = 6 ∧ ((0:V)::3::l).Nodup ∧ ((0:V)::3::l).toFinset = C := by
  have nz : (3:V) ≠ 0 := by decide
  have m := mem_erase.mpr (show (3:V) ≠ 0 ∧ 3 ∈ C from ⟨nz,h3⟩)
  refine ⟨((C.erase 0).erase 3).toList, ?_, ?_, ?_⟩
  · rw [← List.toFinset_card_of_nodup (nodup_toList _), toList_toFinset,
      card_erase_of_mem m, card_erase_of_mem h0, hc]
  · simp [nz,nz.symm, Finset.nodup_toList]
  · rw [List.toFinset_cons,List.toFinset_cons,toList_toFinset,insert_erase m,insert_erase h0]

private lemma even_counts {d : ℕ} (hd : d = 14 ∨ d = 22)
    {C : Finset V} (hC : ∀ x ∈ C, x.val%3 = 0) {points : List V}
    (hn : points.Nodup) (he : points.toFinset = C)
    {s : List ℕ} (hp : s.Perm (points.map (coord d))) :
    let E := C.filter (fun x => x.val%2 = 0)
    let ev := s.filter (fun x => x%2 == 0)
    ev.length = E.card ∧ ∀ j, ev.count j = (E.filter (fun x => coord d x = j)).card := by
  let even := fun i : ℕ => i%2 == 0
  let es := points.filter (even ∘ coord d)
  have nd : es.Nodup := hn.filter _
  have ef : es.toFinset = C.filter (fun x => x.val%2 = 0) := by
    unfold es
    rw [List.toFinset_filter,he]
    apply filter_congr
    intro x hx
    have hx' := hC x hx
    simp only [Function.comp_apply,even,beq_iff_eq,coord]
    rcases hd with rfl | rfl <;> omega
  have perm : (s.filter even).Perm (es.map (coord d)) := by
    have p := hp.filter even
    rw [List.filter_map] at p
    exact p
  dsimp only
  rw [← ef]
  constructor
  · rw [perm.length_eq,List.length_map,List.toFinset_card_of_nodup nd]
  · intro j
    rw [perm.count_eq,List.count_eq_length_filter,List.filter_map,List.length_map,
      ← List.toFinset_card_of_nodup (nd.filter _),List.toFinset_filter]
    simp only [Function.comp_apply, beq_iff_eq]

private lemma even_profile {d : ℕ} (hd : d = 14 ∨ d = 22) (checks : table d)
    {C : Finset V} (hC : ∀ x ∈ C, x.val%3 = 0) (h0 : 0 ∈ C) (h3 : 3 ∈ C)
    (hc : C.card = 8) (hs : centered C)
    (bounds : (C.filter (fun x => x.val%2 = 0)).card ≤ 4)
    (lo : d = 14 → 3 ≤ (C.filter (fun x => x.val%2 = 0)).card) :
    let E := C.filter (fun x => x.val%2 = 0)
    (d = 22 → 3 ≤ E.card) ∧
      ∀ j, let num := (E.filter (fun x => coord d x = j)).card
           (d = 22 → num ≤ 1) ∧ (d = 14 → num+2 ≤ E.card) := by
  obtain ⟨l,len,hn,he⟩ := point_list h0 h3 hc
  have bounded : ∀ r ∈ l.map (coord d), r < d := by
    intro r hr
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
    exact Nat.mod_lt _ (by omega)
  obtain ⟨s,hp,good⟩ := order_six ((List.length_map _).trans len) bounded checks
  have hp' : s.Perm (((0:V)::3::l).map (coord d)) := by
    rw [List.map_cons,List.map_cons,show coord d 0 = 0 by rcases hd with rfl | rfl <;> decide,
      show coord d 3 = 1 by rcases hd with rfl | rfl <;> decide]
    exact hp
  have passes := projected_pass hd hC hs hn he hp'
  obtain ⟨le,cn⟩ := even_counts hd hC hn he hp'
  let e := s.filter (fun x => x % 2 == 0)
  have hle : ¬ 4 < e.length := by rw [show e.length = _ from le]; omega
  have hlo : ¬ (d = 14 ∧ e.length < 3) := by rw [show e.length = _ from le]; omega
  have bal : balance d s = true := by
    simp only [permitted, Bool.or_eq_true, Bool.and_eq_true,decide_eq_true_eq,passes] at good
    rcases good with ((z|z)|z)|z
    · exact False.elim (hle z)
    · exact False.elim (hlo z)
    · exact z
    · contradiction
  clear good
  dsimp only at le cn ⊢
  unfold balance at bal
  dsimp only at bal
  constructor
  · intro u
    rw [if_pos u,Bool.and_eq_true,decide_eq_true_eq] at bal
    exact le ▸ bal.1
  intro j
  rw [← cn j,← le]
  change (d = 22 → e.count j ≤ 1) ∧ (d = 14 → e.count j + 2 ≤ e.length)
  by_cases mem : j ∈ e
  · constructor
    · intro u
      rw [if_pos u, Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at bal
      exact of_decide_eq_true (bal.2 j mem)
    · intro u
      rw [if_neg (by omega : d ≠ 22),List.all_eq_true] at bal
      exact of_decide_eq_true (bal j mem)
  rw [List.count_eq_zero_of_not_mem mem]
  rw [show e.length = _ from le]
  omega

-- The odd outsider must agree modulo 7 or 11 with every even member.
private lemma meet {b x : V} (hb : b.val%3 ≠ 0) (hbo : b.val%2 = 1)
    (hx : x.val%3 = 0) (hxe : x.val%2 = 0) (g : 3 ≤ (b-x).val.gcd 462) :
    x.val % 7 = b.val % 7 ∨ x.val % 11 = b.val % 11 := by
  have check : ∀ z : Fin 462, z.val%3 ≠ 0 → z.val%2 = 1 → 3 ≤ z.val.gcd 462 →
      z.val%7 = 0 ∨ z.val%11 = 0 := by decide +kernel
  have r : ((b-x).val+x.val)%462 = b.val := by rw [← ZMod.val_add,sub_add_cancel]
  have z := check ⟨(b-x).val,(b-x).val_lt⟩
  dsimp only at z
  omega

private lemma impossible (check14 : table 14) (check22 : table 22)
    {C : Finset V} (hC : ∀ x ∈ C, x.val%3 = 0) (h0 : 0 ∈ C) (h3 : 3 ∈ C)
    (hc : C.card = 8) (hs : centered C)
    (bounds : (C.filter (fun x => x.val%2 = 0)).card ≤ 4)
    {b : V} (hb : b.val%3 ≠ 0) (hbo : b.val%2 = 1)
    (cross : ∀ x ∈ C, x.val%2 = 0 → 3 ≤ (b-x).val.gcd 462) : False := by
  let E := C.filter (fun x => x.val%2 = 0)
  have r22 := even_profile (.inr rfl) check22 hC h0 h3 hc hs bounds (by omega)
  have e3 : 3 ≤ E.card := r22.1 rfl
  have r14 := even_profile (.inl rfl) check14 hC h0 h3 hc hs bounds (fun _ => e3)
  let F := fun p : ℕ => E.filter (fun x => x.val % p = b.val % p)
  have sub : E ⊆ F 7 ∪ F 11 := by
    intro x hx
    obtain ⟨xc,ev⟩ := mem_filter.mp hx
    exact mem_union.mpr ((meet hb hbo (hC x xc) ev (cross x xc ev)).imp
      (fun p => mem_filter.mpr ⟨hx,p⟩) (fun p => mem_filter.mpr ⟨hx,p⟩))
  have cap {p : ℕ} (hp : p = 7 ∨ p = 11) :
      ∃ j : ℕ, (F p).card ≤ (E.filter (fun x => coord (2*p) x = j)).card := by
    by_cases hf : (F p).Nonempty
    · obtain ⟨y,hy⟩ := hf
      obtain ⟨ey,hby⟩ := mem_filter.mp hy
      obtain ⟨cy,hye⟩ := mem_filter.mp ey
      have hy3 := hC y cy
      refine ⟨coord (2*p) y,card_le_card ?_⟩
      intro x hx
      obtain ⟨ex,hbx⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨ex,?_⟩
      obtain ⟨cx,hxe⟩ := mem_filter.mp ex
      have hx3 := hC x cx
      unfold coord
      rcases hp with rfl | rfl <;> omega
    · exact ⟨0, by rw [not_nonempty_iff_eq_empty.mp hf,card_empty]; exact Nat.zero_le _⟩
  obtain ⟨i,h7⟩ := cap (p := 7) (.inl rfl)
  obtain ⟨j,h11⟩ := cap (p := 11) (.inr rfl)
  have hleft : (F 7).card + 2 ≤ E.card :=
    (Nat.add_le_add_right h7 2).trans ((r14.2 i).2 rfl)
  have hright : (F 11).card ≤ 1 := h11.trans ((r22.2 j).1 rfl)
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

private lemma conclude (check14 : table 14) (check22 : table 22) : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1.H2 := by
  intro B card h0 _ _ unique few h3 cross one b hb bo odd
  let C := B.filter (fun x => x.val%3 = 0)
  have inB : C ⊆ B := filter_subset _ _
  have inC : ∀ x ∈ C, x.val%3 = 0 := fun _ hx => (mem_filter.mp hx).2
  have c0 : 0 ∈ C := mem_filter.mpr ⟨h0,by decide⟩
  have c3 : 3 ∈ C := mem_filter.mpr ⟨h3,by decide⟩
  have count : C.card = 8 := by
    have h := card_filter_add_card_filter_not (s := B) (fun x => x.val%3 = 0)
    change C.card + (B.filter (fun x => x.val%3 ≠ 0)).card = B.card at h
    omega
  have inj : centered C := by
    intro a ha S T hS hT ne
    exact unique a (inB ha) S T (hS.trans (erase_subset_erase _ inB))
      (hT.trans (erase_subset_erase _ inB)) ne
  exact impossible check14 check22 inC c0 c3 count inj
    ((card_le_card (filter_subset_filter _ inB)).trans few) bo odd
    (fun x hx even => cross x (inB hx) even b hb odd)

-- Two projected coordinates are 0 and 1. The other six coordinates
-- occur in nonincreasing order, with repetitions allowed. Keeping the
-- largest three coordinates fixed bounds the size of each kernel check.
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
private lemma mod14 : table 14 := by
  intro i j k hi hj hk
  interval_cases i <;> (interval_cases j <;> (interval_cases k <;> decide +kernel))

set_option maxHeartbeats 144000000 in
set_option maxRecDepth 12000 in
private lemma mod22 : table 22 := by
  intro i j k hi hj hk
  interval_cases i <;> (interval_cases j <;> (interval_cases k <;> decide +kernel))

end Mod462Odd

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1.H2 := by
  exact Mod462Odd.conclude Mod462Odd.mod14 Mod462Odd.mod22
