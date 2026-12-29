import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős 151, Four-Clique-Free Variant: Lone-Edge `H(n) = 18` Elimination of `n = 135, 136` and Sharpened `n - 81 ≤ |C|` Cover Bound

Strengthens `...R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2` (`99 ≤ n ≤ 136`, lone-edge `H(n) = 18`) in two ways:

1. **Unconditional elimination of `n = 135` and `n = 136`**:
   Using an even-degree-sum (`W + 2`) sharpening of `@Brian-Otten`'s `RamseyWeight151` (PR #378027),
   we verify `R(3, 19) ≤ 135` (`19 ≤ Erdos151.H n` for all `n ≥ 135`), immediately refuting
   `Erdos151.H n = 18` at `n = 135` and `n = 136`.

2. **Tightened lone-edge vertex-cover bound `n - 81 ≤ C.card` (+35 vertices!)**:
   For any lone-edge vertex cover `C`, every triangle-free subset `U ⊆ Cᶜ` has no lone edges in `G`,
   so `Uᶜ` is still a clique transversal of `G` (`|U| ≤ 17`). Transferring `@Brian-Otten`'s
   `FirstCharge`/`SecondCharge` `weighted_bound` + KNS `(35, 41)` + Mantel to `G[Cᶜ]` forces
   `n - C.card ≤ 81`, tightening `n - 116 ≤ C.card` to `n - 81 ≤ C.card` across all `99 ≤ n ≤ 134`.
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1

section

namespace RamseyWeight151Even

open Finset SimpleGraph

private def slot (t n : ℕ) := t >>> (32 * n)
private def lb (t n : ℕ) := (slot t n / 65536) % 65536
private def mulA (t n : ℕ) := (slot t n / 256) % 256
private def mulB (t n : ℕ) := slot t n % 256

private def verify (k r t s u : ℕ) : Bool :=
  decide (0 < s) && decide (lb u 0 = 0) &&
  (List.range (r + k + 1)).all fun n =>
    decide (lb u n % 2 = 0) &&
    (decide (n < s) || decide (mulA u n = 0)) &&
    (List.range (k + 1)).all fun d =>
      decide (n ≤ d) || decide (r + d < n) ||
        decide (mulA u n * lb u n + mulB u n * (n * d) <
          mulA u n * (n * d + 2) + mulB u n * (2 * d * d + lb t (n - d - 1)))

private lemma verify_spec {k r t s u n : ℕ} (h : verify k r t s u = true)
    (hn : n < r + k + 1) :
    lb u n % 2 = 0 ∧
    (n < s ∨ mulA u n = 0) ∧
    ∀ d, d < k + 1 → d < n → n ≤ r + d →
      mulA u n * lb u n + mulB u n * (n * d) <
        mulA u n * (n * d + 2) + mulB u n * (2 * d * d + lb t (n - d - 1)) := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨heven, left⟩, right⟩ := h.2 n hn
  refine ⟨heven, left, fun d hd hd' hr => ?_⟩
  exact (right d hd).resolve_left (not_or.mpr ⟨not_le.mpr hd', not_lt.mpr hr⟩)

private lemma verified_bound {V : Type} (A : Finset V) (d : V → ℕ)
    (k r t s u n W : ℕ) (check : verify k r t s u = true)
    (hn : A.card = n) (hw : (∑ x ∈ A, d x) = W) (hWev : Even W)
    (hd : ∀ x ∈ A, d x < k + 1 ∧ d x < n ∧ n ≤ r + d x)
    (havg : (∑ x ∈ A, (2 * d x * d x + lb t (n - d x - 1))) ≤ n * W) :
    n < s ∧ lb u n ≤ W := by
  by_cases hp : n = 0
  · rw [hp]
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at check
    exact ⟨check.1.1, by rw [check.1.2]; exact Nat.zero_le _⟩
  have he : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := he
  have hi := hd x hx
  obtain ⟨heven, left, right⟩ := verify_spec check (show n < r + k + 1 by omega)
  have each (v : V) (hv : v ∈ A) :=
    right (d v) (hd v hv).1 (hd v hv).2.1 (hd v hv).2.2
  have hsum := Finset.sum_lt_sum_of_nonempty (show A.Nonempty from ⟨x, hx⟩) each
  rw [sum_add_distrib] at havg
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hw, hn] at hsum
  have hstrict : mulA u n * lb u n < mulA u n * (W + 2) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le n)
    linarith only [hsum, Nat.mul_le_mul_left (mulB u n) havg]
  have hlt2 : lb u n < W + 2 := lt_of_mul_lt_mul_left hstrict (Nat.zero_le _)
  obtain ⟨qW, hqW⟩ := hWev
  refine ⟨left.resolve_right ?_, by omega⟩
  intro ha
  simp [ha] at hstrict

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)

private def Avoid (k : ℕ) : Prop :=
  ∀ I ⊆ S, G.IsIndepSet (I : Set V) → I.card < k

private def deg (x : V) := (S.filter (G.Adj x)).card

private def total := ∑ x ∈ S, deg G S x

private def rest (x : V) := S.filter (fun y => y ≠ x ∧ ¬ G.Adj x y)

omit [DecidableEq V] in
private lemma deg_sum (x : V) :
    deg G S x = ∑ y ∈ S, if G.Adj x y then 1 else 0 := by
  simp only [deg, ← sum_filter, sum_const, smul_eq_mul, mul_one]

private lemma total_even : Even (total G S) := by
  classical
  have hcard : total G S = ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card := by
    simp only [total, deg_sum, card_filter, sum_product]
  rw [hcard]
  clear hcard
  suffices h : ∃ k, ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card = k + k from h
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨k, hk⟩ := ih
      let cross := s.filter (G.Adj a)
      have hsplit : ((insert a s ×ˢ insert a s).filter (fun p => G.Adj p.1 p.2)).card =
          ((s ×ˢ s).filter (fun p => G.Adj p.1 p.2)).card + cross.card + cross.card := by
        have h1 : (insert a s ×ˢ insert a s).filter (fun p => G.Adj p.1 p.2) =
            (s ×ˢ s).filter (fun p => G.Adj p.1 p.2) ∪
              (cross.image (fun b => (a, b)) ∪ cross.image (fun b => (b, a))) := by
          ext ⟨x, y⟩
          simp only [mem_filter, mem_product, mem_insert, mem_union, mem_image, cross, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨rfl | hx, rfl | hy⟩, hxy⟩
            · exact (G.loopless.irrefl _ hxy).elim
            · exact Or.inr (Or.inl ⟨y, ⟨hy, hxy⟩, rfl, rfl⟩)
            · exact Or.inr (Or.inr ⟨x, ⟨hx, hxy.symm⟩, rfl, rfl⟩)
            · exact Or.inl ⟨⟨hx, hy⟩, hxy⟩
          · rintro (⟨⟨hx, hy⟩, hxy⟩ | ⟨b, ⟨hb, hab⟩, rfl, rfl⟩ | ⟨b, ⟨hb, hab⟩, rfl, rfl⟩)
            · exact ⟨⟨Or.inr hx, Or.inr hy⟩, hxy⟩
            · exact ⟨⟨Or.inl rfl, Or.inr hb⟩, hab⟩
            · exact ⟨⟨Or.inr hb, Or.inl rfl⟩, hab.symm⟩
        have hd1 : Disjoint (cross.image (fun b => (a, b))) (cross.image (fun b => (b, a))) := by
          rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
          obtain ⟨b1, hb1, he1⟩ := mem_image.mp h1
          obtain ⟨b2, hb2, he2⟩ := mem_image.mp h2
          have : b2 = a := (Prod.mk.inj he2).1.trans (Prod.mk.inj he1).1.symm
          exact ha (this ▸ (mem_filter.mp hb2).1)
        have hd2 : Disjoint ((s ×ˢ s).filter (fun p => G.Adj p.1 p.2))
            (cross.image (fun b => (a, b)) ∪ cross.image (fun b => (b, a))) := by
          rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
          obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp h1).1
          rcases mem_union.mp h2 with h2 | h2
          · obtain ⟨b, _, he⟩ := mem_image.mp h2; exact ha ((Prod.mk.inj he).1 ▸ hx)
          · obtain ⟨b, _, he⟩ := mem_image.mp h2; exact ha ((Prod.mk.inj he).2 ▸ hy)
        rw [h1, card_union_of_disjoint hd2, card_union_of_disjoint hd1,
            card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
            card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
        omega
      refine ⟨k + cross.card, ?_⟩
      rw [hsplit, hk]; omega

omit [DecidableEq V] in
private lemma degree_lt {k : ℕ} (tri : G.CliqueFree 3) (avo : Avoid G S k) (x : V) :
    deg G S x < k := by
  apply avo _ (filter_subset _ _)
  exact (G.isIndepSet_neighborSet_of_triangleFree tri x).mono
    (fun _ h => (mem_filter.mp h).2)

private lemma rest_size (x : V) (hx : x ∈ S) :
    (rest G S x).card + deg G S x + 1 = S.card := by
  have h : rest G S x = (S.filter (fun y => ¬ G.Adj x y)).erase x := by
    ext y; simp [rest, and_left_comm]
  have hmem : x ∈ S.filter (fun y => ¬ G.Adj x y) := by simp [hx]
  have he := card_erase_add_one hmem
  have ht := card_filter_add_card_filter_not (s := S) (G.Adj x)
  rw [h, deg]; omega

private lemma rest_avoid {k : ℕ} (avo : Avoid G S (k + 1)) (x : V) (hx : x ∈ S) :
    Avoid G (rest G S x) k := by
  intro I hI hi
  have hmem (y : V) (hy : y ∈ I) : y ∈ S ∧ y ≠ x ∧ ¬ G.Adj x y := mem_filter.mp (hI hy)
  have hxI : x ∉ I := fun h => (hmem x h).2.1 rfl
  have hind : G.IsIndepSet ((insert x I : Finset V) : Set V) := by
    intro y hy z hz hne
    rcases mem_insert.mp hy with hyx | hyi <;> rcases mem_insert.mp hz with hzx | hzi
    · exact (hne (hyx.trans hzx.symm)).elim
    · rw [hyx]; exact (hmem _ hzi).2.2
    · rw [hzx]; exact fun h => (hmem _ hyi).2.2 h.symm
    · exact hi hyi hzi hne
  have h := avo (insert x I) (insert_subset hx (fun _ hy => (hmem _ hy).1)) hind
  rw [card_insert_of_notMem hxI] at h; omega

private lemma rest_total (tri : G.CliqueFree 3) (x : V) :
    total G (rest G S x) +
      2 * (∑ y ∈ S, if G.Adj x y then deg G S y else 0) = total G S := by
  let b := fun y z => if G.Adj y z then (1 : ℕ) else 0
  let p := fun y => y ≠ x ∧ ¬ G.Adj x y
  have bsym (z y : V) : b z y = b y z := by simp only [b, G.adj_comm z y]
  have point (y z : V) :
      (if p y then (if p z then b y z else 0) else 0) +
      (if G.Adj x y then b y z else 0) + (if G.Adj x z then b z y else 0) = b y z := by
    rw [bsym z y]
    by_cases h : G.Adj y z
    · have hind : ¬ (G.Adj x y ∧ G.Adj x z) := fun h' =>
        (G.isIndepSet_neighborSet_of_triangleFree tri x) h'.1 h'.2 h.ne h
      by_cases hxy : G.Adj x y
      · have hxz : ¬ G.Adj x z := fun hz => hind ⟨hxy, hz⟩
        simp [p, hxy, hxz]
      by_cases hxz : G.Adj x z
      · simp [p, hxy, hxz]
      have hx : y ≠ x := fun hy => hxz (hy ▸ h)
      have hx' : z ≠ x := fun hz => hxy (hz ▸ h.symm)
      simp [p, hx, hx', hxy, hxz]
    simp [b, h]
  have summed := sum_congr (s₁ := S) rfl fun y _ => sum_congr (s₁ := S) rfl fun z _ => point y z
  have swap : (∑ y ∈ S, ∑ z ∈ S, if G.Adj x z then b z y else 0) =
      (∑ y ∈ S, ∑ z ∈ S, if G.Adj x y then b y z else 0) := sum_comm
  simp only [sum_add_distrib, swap, sum_ite_irrel, sum_const_zero, add_assoc, ← two_mul] at summed
  simp only [total, rest, deg_sum, sum_filter]
  exact summed

private lemma sum_rest_total (tri : G.CliqueFree 3) :
    (∑ x ∈ S, (2 * deg G S x * deg G S x + total G (rest G S x))) = S.card * total G S := by
  have hs := sum_congr (s₁ := S) rfl fun x _ => rest_total G S tri x
  have hz : (∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then deg G S y else 0) =
      ∑ y ∈ S, deg G S y * deg G S y := by
    have hcond (x y : V) : (if G.Adj x y then deg G S y else 0) =
        (if G.Adj y x then 1 else 0) * deg G S y := by
      by_cases h : G.Adj x y <;> simp [G.adj_comm y x, h]
    rw [sum_comm]
    simp only [hcond, ← sum_mul, ← deg_sum]
  simp only [sum_add_distrib, ← mul_sum, hz, sum_const, smul_eq_mul] at hs
  rw [sum_add_distrib, add_comm]
  simp only [mul_assoc, ← mul_sum]
  exact hs

private def Valid (k r t : ℕ) : Prop :=
  ∀ S : Finset V, Avoid G S k → S.card < r ∧ lb t S.card ≤ total G S

private lemma base_case : Valid G 1 1 256 := by
  intro S h
  have he : S = ∅ := by
    by_contra hc
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hc
    have h0 := h {x} (singleton_subset_iff.mpr hx) (by
      intro y hy z hz ne
      simp only [SetLike.mem_coe, mem_singleton] at hy hz
      exact (ne (hy.trans hz.symm)).elim)
    simp at h0
  subst S
  exact ⟨by simp, by rw [card_empty]; exact Nat.zero_le _⟩

private lemma cert_next {k r t s u : ℕ} (tri : G.CliqueFree 3)
    (prev : Valid G k r t) (check : verify k r t s u = true) : Valid G (k + 1) s u := by
  intro S avo
  have ih (x : V) (hx : x ∈ S) := prev _ (rest_avoid G S avo x hx)
  refine verified_bound S (deg G S) k r t s u S.card (total G S) check rfl rfl (total_even G S) ?_ ?_
  · intro x hx
    have hs := rest_size G S x hx
    have hr := (ih x hx).1
    exact ⟨degree_lt G S tri avo x, by omega, by omega⟩
  · rw [← sum_rest_total G S tri]
    apply sum_le_sum
    intro x hx
    apply Nat.add_le_add_left
    rw [show S.card - deg G S x - 1 = (rest G S x).card by
      have hs := rest_size G S x hx; omega]
    exact (ih x hx).2

private def tab1 : ℕ := 256
private def tab2 : ℕ := 0x201000000010000000100
private def tab3 : ℕ := 0xa01000004010000020101000001000000010000000100
private def tab4 : ℕ := 0x100140102000c010100060101000401010002010100000100000001000000010000000100
private def tab5 : ℕ := 0x34010000280102001e020300140101000e0101000801010006010100040101000201010000010000000100000001000000010000000100
private def tab6 : ℕ := 0x1005a0102004c0102003e02030032030400260101001e02030016010100100101000a010100080101000601010004010100020101000001000000010000000100000001000000010000000100
private def tab7 : ℕ := 0x1000000010084020300720203006202030054030400460405003a02030030020300280506001e01010018010100120101000c0101000a01010008010100060101000401010002010100000100000001000000010000000100000001000000010000000100
private def tab8 : ℕ := 0x10000000100c2090e00ac0203009a0203008802030078030400680304005a02030050090b00440304003a0405003001010028040500200101001a010100140101000e0101000c0101000a0101000801010006010100040101000201010000010000000100000001000000010000000100000001000000010000000100
private def tab9 : ℕ := 0x100000001011802030100020300ea030400d6070a00c0020300ae0304009c0304008c0304007e02030072030400640304005a1013004e050600420101003a0506003207080028010100220101001c01010016010100100101000e0101000c0101000a010100080101000601010004010100020101000001000000010000000100000001000000010000000100000001000000010000000100
private def tab10 : ℕ := 0x100000001018c010201740203015a050701401d240128070a0110030400fc040500e8080b00d4030400c4070900b4050700a403040096060700880304007c0405006e04050062080900560405004c030400440506003a010100320506002a010100240101001e0101001801010012010100100101000e0101000c0101000a01010008010100060101000401010002010100000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab11 : ℕ := 0x100000001000000010208010201ec050701ce030401b20b0e01980507017e0304016603040150070901380304012403040112030400fe030400ec030400dc040500cc040500bc030400ae040500a0171a009004050082040500760607006a05060060040500560506004c010100440708003c0a0b00320101002c01010026010100200101001a0101001401010012010100100101000e0101000c0101000a0101000801010006010100040101000201010000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab12 : ℕ := 0x10000000100000001000000010288080b0268080b02480304022c222d0210050701f4030401d8040501be030401a6030401920d11017a040501640304014e0304013c0304012a0709011603040104030400f4040500e4040500d4060700c2040500b4080900a4040500980506008a04050080070800740506006a0708005e010100560506004e070800440101003c060700340101002e01010028010100220101001c010100160101001401010012010100100101000e0101000c0101000a010100080101000601010004010100020101000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab13 : ℕ := 0x1000000010000000100000001032c0304030a030402e8030402c8070902a80304028a080b026c030402540507023a0a0d021c03040204040501ea040501d2080b01bc030401a812170192161b017a0405016604050154040501400405012e0405011c0506010a090a00f8050600e8060700d6040500c8050600ba060700ac040500a0050600940506008a0809007e0c0d00720506006804050060070800560101004e0a0b00460c0d003c01010036010100300101002a010100240101001e01010018010100160101001401010012010100100101000e0101000c0101000a01010008010100060101000401010002010100000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab14 : ℕ := 0x100000001000000010000000103f8030403d4030403b00304038c0304036e05070350080b03300709030c030402f01a2302d2070902b2030402980b0e027c03040264080b024c0709023204050218050601fe040501e6030401d2040501bc050601a6040501920405017e0607016a0607015606070142050601300607011e0b0c010c050600fc050600ec050600de070800d0060700c2050600b6050600aa0506009e060700920a0b00860708007c05060072060700680101006007080058090a004e010100460708003e01010038010100320101002c01010026010100200101001a01010018010100160101001401010012010100100101000e0101000c0101000a0101000801010006010100040101000201010000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab15 : ℕ := 0x10000000100000001000000010000000104d6020304b0030404880405045e0304043e080b041a030403f6040503d2040503b20304039204050372030403560304033a0304031c040502fe040502e0040502c42e3702a60405028c030402740405025c040502420405022a04050214040501fe0b0d01e6040501d0050601ba050601a4050601900506017c05060168060701540506014407080132060701220607011205060102050600f4060700e6050600da070800cc060700c0070800b2060700a60809009a0607009007080086090a007a010100720607006a08090060010100580c0d00500f100046010100400101003a010100340101002e01010028010100220101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a010100080101000601010004010100020101000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab16 : ℕ := 0x10000000100000001000000010000000105dc010205b203040588040505600b0f053a0a0d05140a0d04ee070904ca080b04a80304048603040464040504420709041e040503fc040503dc0b0e03ba040503980405037a0405035e070903420405032604050308040502ee090b02d42a3502ba040502a0050602860506026c040502540506023c050602240708020c050601f6050601e0050601ca060701b6090a01a2050601900708017c0506016a0506015a080901480708013806070128060701180405010c060700fe090a00f0060700e2090a00d4070800c6060700ba060700b0090a00a40708009a1011008e060700840506007c080900720101006a090a00620c0d005801010050090a0048010100420101003c01010036010100300101002a010100240101001e0101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a01010008010100060101000401010002010100000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab17 : ℕ := 0x1000000010000000100000001000000010000000106ee020306c40304069c171f06720304064a03040622030405fa070905d2040505a804050582252e055c070905360405050e040504e8050604c4040504a20405048204050462040504420405042005060400040503e2040503c4040503a60405038a090b036c0506034e0506033206070316050602fc1d2302e0050602c6060702ac070802920506027a060702600506024a080902320506021c05060208050601f4070801de070801ca060701b8060701a60f1101920607018006070170090a015e0708014e05060140060701320708012206070114080901060c0d00f6090a00e8070800dc060700d0070800c4070800ba0a0b00ae0e0f00a2090a0098070800900b0c00840101007c070800740a0b006a010100620f10005a111200500101004a010100440101003e01010038010100320101002c01010026010100200101001e0101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a0101000801010006010100040101000201010000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab18 : ℕ := 0x10000000100000001000000010000000100000001000000010814070907e4040507b6171e07880405075c04050730040507040d1006d6040506aa0405068004050658040506320709060c040505e8040505c41318059e090b057813180552040505300405050e040504ec040504ca040504aa0405048805060466050604460506042605060406040503ea131703cc3e4903ac0506038e05060372050603560607033a0506032013160302050602ea050602d0060702b8060702a005060288050602740708025c07080246070802300506021c05060208060701f40a0b01e0080901cc050601ba070801a806070196050601860506017807080168090a01581619014807080138080901280809011a0c0d010c080900fe070800f2080900e4050600da080900ce080900c20c0d00b6080900ac070800a4151600960101008e070800860a0b007c010100740c0d006c0e0f00620101005a0a0b00520101004c01010046010100400101003a010100340101002e0101002801010022010100200101001e0101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a010100080101000601010004010100020101000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab19 : ℕ := 0x1000000010000000100000001000000010000000100000001095c0405092a191f08f80b0e08c8070908980304086c07090840040508160a0d07ec070907c2070907960405076c1115074004050714040506ee040506c6040506a004050678040506520405062e11150608090b05e20e1105ba0405059604050574242b05500506052c0405050c050604ea050604c8060704a606070486343f046605060446050604280607040a0b0d03ec070803ca040503b0050603940607037a1114035e050603440607032a050603140b0d02fa060702e20d0f02ca0d0f02b00506029c07080286070802700708025a070802440708022e0607021c07080208070801f4060701e2060701d20b0d01c2070801b0060701a0090a018e0708017e0a0b016c0809015c0708014c0708013e080901300b0c0122080901140a0b0106060700fc090a00ee080900e2080900d60a0b00cc0d0e00c2151700b6141500aa080900a208090098090a008e01010086090a007e0c0d00740101006c111200641415005a010100540101004e01010048010100420101003c01010036010100300101002a0101002401010022010100200101001e0101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a01010008010100060101000401010002010100000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private theorem row2 : verify 1 1 tab1 3 tab2 = true := by decide +kernel
private theorem row3 : verify 2 3 tab2 6 tab3 = true := by decide +kernel
private theorem row4 : verify 3 6 tab3 9 tab4 = true := by decide +kernel
private theorem row5 : verify 4 9 tab4 14 tab5 = true := by decide +kernel
private theorem row6 : verify 5 14 tab5 19 tab6 = true := by decide +kernel
private theorem row7 : verify 6 19 tab6 24 tab7 = true := by decide +kernel
private theorem row8 : verify 7 24 tab7 30 tab8 = true := by decide +kernel
private theorem row9 : verify 8 30 tab8 37 tab9 = true := by decide +kernel
private theorem row10 : verify 9 37 tab9 45 tab10 = true := by decide +kernel
private theorem row11 : verify 10 45 tab10 53 tab11 = true := by decide +kernel
private theorem row12 : verify 11 53 tab11 61 tab12 = true := by decide +kernel
private theorem row13 : verify 12 61 tab12 70 tab13 = true := by decide +kernel
private theorem row14 : verify 13 70 tab13 80 tab14 = true := by decide +kernel
private theorem row15 : verify 14 80 tab14 90 tab15 = true := by decide +kernel
private theorem row16 : verify 15 90 tab15 101 tab16 = true := by decide +kernel
private theorem row17 : verify 16 101 tab16 112 tab17 = true := by decide +kernel
private theorem row18 : verify 17 112 tab17 123 tab18 = true := by decide +kernel
private theorem row19 : verify 18 123 tab18 135 tab19 = true := by decide +kernel

private lemma valid_ge {k r t n : ℕ}
    (hv : ∀ G : SimpleGraph (Fin n), [DecidableRel G.Adj] → G.CliqueFree 3 → Valid G k r t)
    (hn : r ≤ n) : k ≤ Erdos151.H n := by
  apply le_csSup
  · refine ⟨n, ?_⟩
    intro m hm
    obtain ⟨I, hI⟩ := hm ⊥ (by simp)
    rw [← hI.card_eq]; exact le_trans (card_le_univ I) (by simp)
  · intro G tri
    classical
    by_contra h
    have havo : Avoid G univ k := fun I _ hi => by
      by_contra! hc
      obtain ⟨J, hj, hcard⟩ := exists_subset_card_eq hc
      exact h ⟨J, hi.mono (by simpa using hj), hcard⟩
    have hlt := (hv G tri univ havo).1
    simp at hlt; omega

private lemma terminal19 (tri : G.CliqueFree 3) : Valid G 19 135 tab19 :=
  cert_next G tri (cert_next G tri (cert_next G tri (cert_next G tri (cert_next G tri
  (cert_next G tri (cert_next G tri (cert_next G tri (cert_next G tri (cert_next G tri
  (cert_next G tri (cert_next G tri (cert_next G tri (cert_next G tri (cert_next G tri
  (cert_next G tri (cert_next G tri (cert_next G tri (base_case G) row2) row3) row4) row5)
  row6) row7) row8) row9) row10) row11) row12) row13) row14) row15) row16) row17) row18) row19

private theorem threshold19 {n : ℕ} (hn : 135 ≤ n) : 19 ≤ Erdos151.H n :=
  valid_ge (fun G _ tri => terminal19 G tri) hn

end RamseyWeight151Even


namespace LocalTriangleUniv

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ}

private def Free (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)

private def Fits (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (x : Fin n) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, G.Adj x a → G.Adj x b → ¬ G.Adj a b

private def Assign (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (x y : Fin n) : Prop :=
  Fits G (T.erase y) x

private def FirstCharge (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x y : Fin n) : Prop :=
  G.Adj x y ∧ Assign G S x y ∧
    ∀ a ∈ S.erase y, ∀ b ∈ S.erase y, G.Adj x a → G.Adj x b →
      ¬ G.Adj y a → ¬ G.Adj y b → a = b

private def SecondCharge (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x y : Fin n) : Prop :=
  FirstCharge G S x y ∧ ∀ z ∈ S.erase y, G.Adj x z → G.Adj y z

variable {G : SimpleGraph (Fin n)} {T S : Finset (Fin n)} {x y z : Fin n}

private lemma transpose_count {α β : Type} (A : Finset α) (B : Finset β) (R : α → β → Prop) :
    (∑ a ∈ A, (B.filter (R a)).card) = ∑ b ∈ B, (A.filter (fun a => R a b)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

private lemma transpose_edges (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    (∑ x ∈ A, (B.filter (G.Adj x)).card) = ∑ y ∈ B, (A.filter (G.Adj y)).card := by
  refine (transpose_count A B G.Adj).trans ?_
  exact Finset.sum_congr rfl fun y _ =>
    congrArg Finset.card (Finset.filter_congr fun x _ => G.adj_comm x y)

private lemma free_insert (h : Free G T) (hf : Fits G T x) : Free G (insert x T) := by
  intro a ha0 b hb0 c hc0 ⟨hab, hac, hbc⟩
  rcases mem_insert.mp ha0 with rfl | ha
  · exact hf b ((mem_insert.mp hb0).resolve_left hab.ne.symm)
      c ((mem_insert.mp hc0).resolve_left hac.ne.symm) hab hac hbc
  rcases mem_insert.mp hb0 with rfl | hb
  · exact hf a ha c ((mem_insert.mp hc0).resolve_left hbc.ne.symm) hab.symm hbc hac
  rcases mem_insert.mp hc0 with rfl | hc
  · exact hf a ha b hb hac.symm hbc.symm hab
  exact h a ha b hb c hc ⟨hab, hac, hbc⟩

private lemma free_neighbors (h4 : G.CliqueFree 4) (v : Fin n) :
    Free G (univ.filter (G.Adj v)) := by
  intro a ha b hb c hc htri
  have ht : G.IsNClique 3 {a, b, c} := is3Clique_triple_iff.mpr htri
  have hall : ∀ z ∈ ({a, b, c} : Finset (Fin n)), G.Adj v z := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact (mem_filter.mp ha).2
    · exact (mem_filter.mp hb).2
    · exact (mem_filter.mp hc).2
  exact (ht.insert hall).not_cliqueFree h4

private lemma free_union {K A : Finset (Fin n)} (hk : Free G K) (ha : Free G A)
    (hka : ∀ x ∈ K, Fits G A x) (hak : ∀ x ∈ A, Fits G K x) :
    Free G (K ∪ A) := by
  intro a ha0 b hb0 c hc0 ⟨hab, hac, hbc⟩
  rcases mem_union.mp ha0 with ha0 | ha0 <;>
    rcases mem_union.mp hb0 with hb0 | hb0 <;>
    rcases mem_union.mp hc0 with hc0 | hc0
  · exact hk a ha0 b hb0 c hc0 ⟨hab, hac, hbc⟩
  · exact hak c hc0 a ha0 b hb0 hac.symm hbc.symm hab
  · exact hak b hb0 a ha0 c hc0 hab.symm hbc hac
  · exact hka a ha0 b hb0 c hc0 hab hac hbc
  · exact hak a ha0 b hb0 c hc0 hab hac hbc
  · exact hka b hb0 a ha0 c hc0 hab.symm hbc hac
  · exact hka c hc0 a ha0 b hb0 hac.symm hbc.symm hab
  · exact ha a ha0 b hb0 c hc0 ⟨hab, hac, hbc⟩

private lemma hit {T : Finset (Fin n)} (hf : Free G T)
    (hc : ∀ a b, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) :
    cliqueTransversalNumber G ≤ n - T.card := by
  have ht : G.IsCliqueTransversal Tᶜ := by
    intro K hK
    obtain ⟨hm, hk⟩ := hK
    by_contra hn
    have sub : K ⊆ T := fun x hx => by
      by_contra he; exact hn ⟨x, hx, mem_compl.mpr he⟩
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hk
    have ab : G.Adj a b := hm.prop ha hb hab
    obtain ⟨z, hza, hzb⟩ := hc a b ab
    have hcl : G.IsClique (↑(insert z K) : Set (Fin n)) := by
      rw [coe_insert]
      apply IsClique.insert hm.prop
      intro x hx _
      by_cases hax : a = x
      · exact hax ▸ hza
      by_cases hbx : b = x
      · exact hbx ▸ hzb
      exact (hf a (sub ha) b (sub hb) x (sub hx)
        ⟨ab, hm.prop ha hx hax, hm.prop hb hx hbx⟩).elim
    have hz : z ∈ K := hm.le_of_ge hcl (subset_insert z K) (mem_insert_self z K)
    exact hf z (sub hz) a (sub ha) b (sub hb) ⟨hza, hzb, ab⟩
  refine Nat.sInf_le ⟨Tᶜ, ht, ?_⟩
  simp [card_compl]

-- Part A: Universal `4 * n ≤ h^2 + h + 2` (generalizing `@Brian-Otten`'s `induced_charge_bound`)
private lemma neighbor_edge (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card) (hx : x ∉ T) :
    ∃ a ∈ T, ∃ b ∈ T, G.Adj x a ∧ G.Adj x b ∧ G.Adj a b := by
  by_contra hn
  have hf : Fits G T x := fun a ha b hb hxa hxb hab => hn ⟨a, ha, b, hb, hxa, hxb, hab⟩
  have hc := hm _ (free_insert h hf)
  rw [card_insert_of_notMem hx] at hc
  exact Nat.not_succ_le_self _ hc

private lemma adj_of_assign (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card)
    (hx : x ∉ T) (hxy : Assign G T x y) : G.Adj x y := by
  obtain ⟨a, ha, b, hb, hxa, hxb, hab⟩ := neighbor_edge h hm hx
  by_contra hn
  exact hxy a (mem_erase.mpr ⟨fun e => hn (e ▸ hxa), ha⟩)
    b (mem_erase.mpr ⟨fun e => hn (e ▸ hxb), hb⟩) hxa hxb hab

private lemma assign_of_two (h2 : (T.filter (G.Adj x)).card ≤ 2) :
    T.filter (G.Adj x) ⊆ T.filter (Assign G T x) := by
  intro y hy
  refine mem_filter.mpr ⟨(mem_filter.mp hy).1, ?_⟩
  intro a ha b hb hxa hxb hab
  obtain ⟨hay, haT⟩ := mem_erase.mp ha
  obtain ⟨hby, hbT⟩ := mem_erase.mp hb
  exact (Nat.not_lt.mpr h2) (two_lt_card_iff.mpr
    ⟨y, a, b, hy, mem_filter.mpr ⟨haT, hxa⟩, mem_filter.mpr ⟨hbT, hxb⟩,
      hay.symm, hby.symm, hab.ne⟩)

private lemma assign_of_nonedge {p q : Fin n} (hpq : ¬ G.Adj p q)
    (hc : ∀ z ∈ T, G.Adj x z → z = y ∨ z = p ∨ z = q) : Assign G T x y := by
  intro a ha b hb hxa hxb hab
  obtain ⟨hay, haT⟩ := mem_erase.mp ha
  obtain ⟨hby, hbT⟩ := mem_erase.mp hb
  have ha' := (hc a haT hxa).resolve_left hay
  have hb' := (hc b hbT hxb).resolve_left hby
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · exact hab.ne rfl
  · exact hpq hab
  · exact hpq hab.symm
  · exact hab.ne rfl

private lemma assign_of_three (h : Free G T) (h3 : (T.filter (G.Adj x)).card = 3) :
    0 < (T.filter (Assign G T x)).card := by
  obtain ⟨a, b, c, _, _, _, he⟩ := card_eq_three.mp h3
  have hsub : ({a, b, c} : Finset (Fin n)) ⊆ T := he ▸ filter_subset (G.Adj x) T
  have ha := hsub (show a ∈ ({a, b, c} : Finset (Fin n)) by simp)
  have hb := hsub (show b ∈ ({a, b, c} : Finset (Fin n)) by simp)
  have hc := hsub (show c ∈ ({a, b, c} : Finset (Fin n)) by simp)
  have hs : ∀ z ∈ T, G.Adj x z → z = a ∨ z = b ∨ z = c := by
    intro z hz hxz
    have hmem : z ∈ T.filter (G.Adj x) := mem_filter.mpr ⟨hz, hxz⟩
    simpa only [he, mem_insert, mem_singleton] using hmem
  apply card_pos.mpr
  by_cases hbc : G.Adj b c
  · by_cases hac : G.Adj a c
    · have hab : ¬ G.Adj a b := fun e => h a ha b hb c hc ⟨e, hac, hbc⟩
      refine ⟨c, mem_filter.mpr ⟨hc, assign_of_nonedge hab ?_⟩⟩
      exact fun z hz hxz => or_comm.mp (or_assoc.mpr (hs z hz hxz))
    · refine ⟨b, mem_filter.mpr ⟨hb, assign_of_nonedge hac ?_⟩⟩
      exact fun z hz hxz => or_left_comm.mp (hs z hz hxz)
  · exact ⟨a, mem_filter.mpr ⟨ha, assign_of_nonedge hbc hs⟩⟩

private lemma four_le (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card) (hx : x ∉ T) :
    4 ≤ (T.filter (G.Adj x)).card + (T.filter (Assign G T x)).card := by
  obtain ⟨a, ha, b, hb, hxa, hxb, hab⟩ := neighbor_edge h hm hx
  have h2 : 1 < (T.filter (G.Adj x)).card :=
    one_lt_card.mpr ⟨a, mem_filter.mpr ⟨ha, hxa⟩, b, mem_filter.mpr ⟨hb, hxb⟩, hab.ne⟩
  by_cases hsmall : (T.filter (G.Adj x)).card ≤ 2
  · have := card_le_card (assign_of_two hsmall); omega
  by_cases hthree : (T.filter (G.Adj x)).card = 3
  · have := assign_of_three h hthree; omega
  omega

private lemma adj_of_same_assign (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card)
    (hy : y ∈ T) (hx : x ∉ T) (hz : z ∉ T)
    (hxy : Assign G T x y) (hzy : Assign G T z y) (hxz : x ≠ z) :
    G.Adj x z := by
  by_contra hn
  have he : Free G (T.erase y) := fun a ha b hb c hc =>
    h a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) c (mem_of_mem_erase hc)
  have hfit : Fits G (insert z (T.erase y)) x := by
    intro a ha b hb hxa hxb
    have hne {u : Fin n} (hu : G.Adj x u) : u ≠ z := fun e => hn (e ▸ hu)
    exact hxy a ((mem_insert.mp ha).resolve_left (hne hxa))
      b ((mem_insert.mp hb).resolve_left (hne hxb)) hxa hxb
  have hle := hm _ (free_insert (free_insert (x := z) he hzy) hfit)
  have hz' : z ∉ T.erase y := fun hz' => hz (mem_of_mem_erase hz')
  have hx' : x ∉ insert z (T.erase y) := fun hx' =>
    hx (mem_of_mem_erase ((mem_insert.mp hx').resolve_left hxz))
  rw [card_insert_of_notMem hx', card_insert_of_notMem hz', card_erase_of_mem hy] at hle
  omega

private lemma assigned_edge (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card)
    (hx : x ∉ T) (hxy : Assign G T x y) :
    ∃ z ∈ T.filter (G.Adj y), G.Adj x z := by
  by_contra hn
  have hf : Fits G T x := by
    intro a ha b hb hxa hxb hab
    by_cases hay : a = y
    · subst a; exact hn ⟨b, mem_filter.mpr ⟨hb, hab⟩, hxb⟩
    by_cases hby : b = y
    · subst b; exact hn ⟨a, mem_filter.mpr ⟨ha, hab.symm⟩, hxa⟩
    exact hxy a (mem_erase.mpr ⟨hay, ha⟩) b (mem_erase.mpr ⟨hby, hb⟩) hxa hxb hab
  have hle := hm _ (free_insert h hf)
  rw [card_insert_of_notMem hx] at hle
  omega

private lemma assigned_card_le_deg (h4 : G.CliqueFree 4) (h : Free G T)
    (hm : ∀ S, Free G S → S.card ≤ T.card) (hy : y ∈ T) :
    ((univ \ T).filter (fun x => Assign G T x y)).card ≤ (T.filter (G.Adj y)).card := by
  let A := (univ \ T).filter (fun x => Assign G T x y)
  have outside {u : Fin n} (hu : u ∈ A) : u ∉ T := (mem_sdiff.mp (mem_filter.mp hu).1).2
  have assigned {u : Fin n} (hu : u ∈ A) : Assign G T u y := (mem_filter.mp hu).2
  have neighbor {u : Fin n} (hu : u ∈ A) : u ∈ univ.filter (G.Adj y) :=
    mem_filter.mpr ⟨mem_univ _, (adj_of_assign h hm (outside hu) (assigned hu)).symm⟩
  have hex : ∀ u ∈ A, ∃ z ∈ T.filter (G.Adj y), G.Adj u z :=
    fun _ hu => assigned_edge h hm (outside hu) (assigned hu)
  let _ : Nonempty (Fin n) := ⟨y⟩
  choose! f hf huf using hex
  change A.card ≤ (T.filter (G.Adj y)).card
  refine Finset.card_le_card_of_injOn f (fun u hu => hf u hu) ?_
  intro u hu v hv heq
  by_contra hne
  have huv := adj_of_same_assign h hm hy (outside hu) (outside hv)
    (assigned hu) (assigned hv) hne
  have hz : f u ∈ univ.filter (G.Adj y) :=
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (hf u hu)).2⟩
  have hvz : G.Adj v (f u) := by rw [heq]; exact huf v hv
  exact free_neighbors h4 y u (neighbor hu) v (neighbor hv) (f u) hz ⟨huv, huf u hu, hvz⟩

private lemma induced_charge_gen {T U : Finset (Fin n)} {dmax : ℕ}
    (h4 : G.CliqueFree 4) (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card)
    (hTU : T ⊆ U) (hd : ∀ y ∈ T, (U.filter (G.Adj y)).card ≤ dmax) :
    4 * U.card ≤ (dmax + 4) * T.card := by
  let A := U \ T
  have hsub : A ⊆ univ \ T := sdiff_subset_sdiff_left T (subset_univ U)
  have hrow : ∀ x ∈ A, 4 ≤ (T.filter (G.Adj x)).card + (T.filter (Assign G T x)).card :=
    fun _ hx => four_le h hm (mem_sdiff.mp hx).2
  have hcol : ∀ y ∈ T, (A.filter (G.Adj y)).card +
      (A.filter (fun x => Assign G T x y)).card ≤ dmax := by
    intro y hy
    have ha : (A.filter (fun x => Assign G T x y)).card ≤ (T.filter (G.Adj y)).card :=
      (card_le_card (filter_subset_filter _ hsub)).trans (assigned_card_le_deg h4 h hm hy)
    have hs : A.filter (G.Adj y) ⊆ (U.filter (G.Adj y)) \ (T.filter (G.Adj y)) := by
      intro z hz
      obtain ⟨hzA, hyz⟩ := mem_filter.mp hz
      obtain ⟨hzU, hzT⟩ := mem_sdiff.mp hzA
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzU, hyz⟩, fun hzt => hzT (mem_filter.mp hzt).1⟩
    have hsum := Nat.add_le_add (card_le_card hs) ha
    rw [card_sdiff_add_card_eq_card (filter_subset_filter (G.Adj y) hTU)] at hsum
    exact hsum.trans (hd y hy)
  have hcount : 4 * A.card ≤ dmax * T.card := by
    calc 4 * A.card = ∑ _x ∈ A, 4 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ x ∈ A, ((T.filter (G.Adj x)).card + (T.filter (Assign G T x)).card) := sum_le_sum hrow
      _ = ∑ y ∈ T, ((A.filter (G.Adj y)).card + (A.filter (fun x => Assign G T x y)).card) := by
            rw [sum_add_distrib, sum_add_distrib, transpose_edges G A T, transpose_count A T (Assign G T)]
      _ ≤ ∑ _y ∈ T, dmax := sum_le_sum hcol
      _ = dmax * T.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  have hsize : A.card + T.card = U.card := card_sdiff_add_card_eq_card hTU
  nlinarith

private lemma induced_charge_universal {h : ℕ} (hh : 2 ≤ h) (h4 : G.CliqueFree 4)
    (hd : ∀ v, (univ.filter (G.Adj v)).card < h)
    (hcap : ∀ U, Free G U → U.card ≤ h - 1) :
    4 * n ≤ h * h + h + 2 := by
  by_cases high : ∃ v, (univ.filter (G.Adj v)).card = h - 1
  · obtain ⟨v, hv⟩ := high
    let T := univ.filter (G.Adj v)
    change T.card = h - 1 at hv
    have hf : Free G T := free_neighbors h4 v
    have hm : ∀ S, Free G S → S.card ≤ T.card := fun S hs => (hcap S hs).trans hv.ge
    have hsub : T ⊆ univ.erase v := fun y hy =>
      mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, mem_univ _⟩
    have hdeg : ∀ y ∈ T, ((univ.erase v).filter (G.Adj y)).card ≤ h - 2 := by
      intro y hy
      have hvy : v ∈ univ.filter (G.Adj y) :=
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.symm⟩
      rw [filter_erase, card_erase_of_mem hvy]
      have := hd y; omega
    have hb := induced_charge_gen h4 hf hm hsub hdeg
    rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin, hv] at hb
    have hpos : 1 ≤ n := by
      have := Fintype.card_pos_iff.mpr ⟨v⟩; simp only [Fintype.card_fin] at this; omega
    zify [hh, hpos, show 1 ≤ h by omega] at hb ⊢
    nlinarith
  · let A := (univ : Finset (Fin n)).powerset.filter (Free G)
    have ha : A.Nonempty := ⟨∅, by simp [A, Free]⟩
    obtain ⟨T, hT, hmax⟩ := exists_max_image A Finset.card ha
    have hf : Free G T := (mem_filter.mp hT).2
    have hm : ∀ S, Free G S → S.card ≤ T.card := fun S hs =>
      hmax S (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ S), hs⟩)
    have hdeg : ∀ y ∈ T, (univ.filter (G.Adj y)).card ≤ h - 2 := by
      intro y _
      have hne : (univ.filter (G.Adj y)).card ≠ h - 1 := fun he => high ⟨y, he⟩
      have := hd y; omega
    have hb := induced_charge_gen h4 hf hm (subset_univ T) hdeg
    rw [card_univ, Fintype.card_fin] at hb
    have hTc := hcap T hf
    zify [hh, show 1 ≤ h by omega] at hb hTc ⊢
    nlinarith

-- Part B: Universal `∀ v, 4 * n + deg(v) + T(v) ≤ h^2 + 3 * h` (generalizing `@Brian-Otten`'s `weighted_bound`)
private lemma blocking_edge (h : Free G S) (hm : ∀ x ∉ S, ¬ Free G (insert x S))
    (hx : x ∉ S) : ∃ a ∈ S, ∃ b ∈ S, G.Adj x a ∧ G.Adj x b ∧ G.Adj a b := by
  by_contra hn
  apply hm x hx
  exact free_insert h fun a ha b hb hxa hxb hab => hn ⟨a, ha, b, hb, hxa, hxb, hab⟩

private lemma second_of_center (h4 : G.CliqueFree 4) (hxy : G.Adj x y)
    (hall : ∀ z ∈ S.erase y, G.Adj x z → G.Adj y z) : SecondCharge G S x y := by
  refine ⟨⟨hxy, ?_, ?_⟩, hall⟩
  · intro a ha b hb hxa hxb hab
    exact free_neighbors h4 y x (mem_filter.mpr ⟨mem_univ _, hxy.symm⟩)
      a (mem_filter.mpr ⟨mem_univ _, hall a ha hxa⟩)
      b (mem_filter.mpr ⟨mem_univ _, hall b hb hxb⟩) ⟨hxa, hxb, hab⟩
  · intro a ha _ _ hxa _ hya _
    exact (hya (hall a ha hxa)).elim

private lemma first_of_pair {p q : Fin n} (hxy : G.Adj x y) (hyp : G.Adj y p)
    (hpq : ¬ G.Adj p q)
    (hc : ∀ z ∈ S, G.Adj x z → z = y ∨ z = p ∨ z = q) :
    FirstCharge G S x y := by
  have pair : ∀ z ∈ S.erase y, G.Adj x z → z = p ∨ z = q := fun z hz hxz =>
    (hc z (mem_of_mem_erase hz) hxz).resolve_left (mem_erase.mp hz).1
  refine ⟨hxy, ?_, ?_⟩
  · intro a ha b hb hxa hxb hab
    rcases pair a ha hxa with rfl | rfl <;> rcases pair b hb hxb with rfl | rfl
    · exact hab.ne rfl
    · exact hpq hab
    · exact hpq hab.symm
    · exact hab.ne rfl
  · intro a ha b hb hxa hxb hya hyb
    have haq := (pair a ha hxa).resolve_left (fun e => hya (e.symm ▸ hyp))
    have hbq := (pair b hb hxb).resolve_left (fun e => hyb (e.symm ▸ hyp))
    exact haq.trans hbq.symm

private lemma row_bound (h4 : G.CliqueFree 4) (h : Free G S)
    (hm : ∀ x ∉ S, ¬ Free G (insert x S)) (hx : x ∉ S) :
    8 ≤ 2 * (S.filter (G.Adj x)).card + (S.filter (FirstCharge G S x)).card +
      (S.filter (SecondCharge G S x)).card := by
  let N := S.filter (G.Adj x)
  let A := S.filter (FirstCharge G S x)
  let B := S.filter (SecondCharge G S x)
  change 8 ≤ 2 * N.card + A.card + B.card
  by_cases hlarge : 4 ≤ N.card
  · omega
  obtain ⟨a, ha, b, hb, hxa, hxb, hab⟩ := blocking_edge h hm hx
  have han : a ∈ N := mem_filter.mpr ⟨ha, hxa⟩
  have hbn : b ∈ N := mem_filter.mpr ⟨hb, hxb⟩
  have htwo : 1 < N.card := one_lt_card.mpr ⟨a, han, b, hbn, hab.ne⟩
  have two_units {u : Fin n} (hu : u ∈ S) (hg : SecondCharge G S x u) :
      2 ≤ A.card + B.card := by
    have h1 : 0 < A.card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hg.1⟩⟩
    have h2 : 0 < B.card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hg⟩⟩
    omega
  by_cases hsmall : N.card ≤ 2
  · have he : N = {a, b} := by
      symm
      apply eq_of_subset_of_card_le
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact han
        · exact (mem_singleton.mp hz).symm ▸ hbn
      · rwa [card_pair hab.ne]
    have hs : ∀ z ∈ S, G.Adj x z → z = a ∨ z = b := fun z hz hxz => by
      have hzn : z ∈ N := mem_filter.mpr ⟨hz, hxz⟩
      simpa only [he, mem_insert, mem_singleton] using hzn
    have hca : SecondCharge G S x a := second_of_center h4 hxa fun z hz hxz =>
      ((hs z (mem_of_mem_erase hz) hxz).resolve_left (mem_erase.mp hz).1).symm ▸ hab
    have hcb : SecondCharge G S x b := second_of_center h4 hxb fun z hz hxz =>
      ((hs z (mem_of_mem_erase hz) hxz).resolve_right (mem_erase.mp hz).1).symm ▸ hab.symm
    have h1 : 1 < A.card := one_lt_card.mpr
      ⟨a, mem_filter.mpr ⟨ha, hca.1⟩, b, mem_filter.mpr ⟨hb, hcb.1⟩, hab.ne⟩
    have h2 : 1 < B.card := one_lt_card.mpr
      ⟨a, mem_filter.mpr ⟨ha, hca⟩, b, mem_filter.mpr ⟨hb, hcb⟩, hab.ne⟩
    omega
  have hlt : ({a, b} : Finset (Fin n)).card < N.card := by rw [card_pair hab.ne]; omega
  obtain ⟨c, hcn, hne⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hac' : a ≠ c := fun e => hne (e ▸ mem_insert_self a {b})
  have hbc' : b ≠ c := fun e => hne (e ▸ mem_insert_of_mem (mem_singleton_self b))
  have he : N = {a, b, c} := by
    symm
    apply eq_of_subset_of_card_le
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · rw [card_triple_eq_three_iff.mpr ⟨hab.ne, hac', hbc'⟩]; omega
  have hs : ∀ z ∈ S, G.Adj x z → z = a ∨ z = b ∨ z = c := fun z hz hxz => by
    have hzn : z ∈ N := mem_filter.mpr ⟨hz, hxz⟩
    simpa only [he, mem_insert, mem_singleton] using hzn
  by_cases hac : G.Adj a c
  · have hca : SecondCharge G S x a := second_of_center h4 hxa fun z hz hxz => by
      rcases (hs z (mem_of_mem_erase hz) hxz).resolve_left (mem_erase.mp hz).1 with rfl | rfl
      · exact hab
      · exact hac
    have := two_units ha hca; omega
  by_cases hbc : G.Adj b c
  · have hcb : SecondCharge G S x b := second_of_center h4 hxb fun z hz hxz => by
      have hzb := or_left_comm.mp (hs z (mem_of_mem_erase hz) hxz)
      rcases hzb.resolve_left (mem_erase.mp hz).1 with rfl | rfl
      · exact hab.symm
      · exact hbc
    have := two_units hb hcb; omega
  have hca : FirstCharge G S x a := first_of_pair hxa hab hbc hs
  have hcb : FirstCharge G S x b :=
    first_of_pair hxb hab.symm hac (fun z hz hxz => or_left_comm.mp (hs z hz hxz))
  have h1 : 1 < A.card := one_lt_card.mpr
    ⟨a, mem_filter.mpr ⟨ha, hca⟩, b, mem_filter.mpr ⟨hb, hcb⟩, hab.ne⟩
  omega

private lemma column_bound_gen {h : ℕ} (hh : 1 ≤ h) (h4 : G.CliqueFree 4)
    (hcap : ∀ U, Free G U → U.card ≤ h - 1) (hs : Free G S) (hy : y ∈ S) :
    ((univ \ S).filter (fun x => FirstCharge G S x y)).card +
      ((univ \ S).filter (fun x => SecondCharge G S x y)).card + 2 * S.card ≤ 2 * h := by
  let A := (univ \ S).filter (fun x => FirstCharge G S x y)
  let B := (univ \ S).filter (fun x => SecondCharge G S x y)
  let R := (S.erase y).filter (fun z => ¬ G.Adj y z ∧ 2 ≤ (A.filter (G.Adj z)).card)
  let K := S.erase y \ R
  change A.card + B.card + 2 * S.card ≤ 2 * h
  have hfirst {x : Fin n} (hx : x ∈ A) : FirstCharge G S x y := (mem_filter.mp hx).2
  have hsecond {x : Fin n} (hx : x ∈ B) : SecondCharge G S x y := (mem_filter.mp hx).2
  have hBA : B ⊆ A := fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (hsecond hx).1⟩
  have hR : R ⊆ S.erase y := filter_subset _ _
  have hK : K ⊆ S.erase y := sdiff_subset
  have hnon {z : Fin n} (hz : z ∈ R) : ¬ G.Adj y z := (mem_filter.mp hz).2.1
  have hN : A ⊆ univ.filter (G.Adj y) :=
    fun _ hx => mem_filter.mpr ⟨mem_univ _, (hfirst hx).1.symm⟩
  have hka : ∀ z ∈ K, Fits G A z := by
    intro z hz a ha b hb hza hzb hab
    by_cases hyz : G.Adj y z
    · exact free_neighbors h4 y z (mem_filter.mpr ⟨mem_univ _, hyz⟩)
        a (hN ha) b (hN hb) ⟨hza, hzb, hab⟩
    have htwo : 1 < (A.filter (G.Adj z)).card := one_lt_card.mpr
      ⟨a, mem_filter.mpr ⟨ha, hza⟩, b, mem_filter.mpr ⟨hb, hzb⟩, hab.ne⟩
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hK hz, hyz, htwo⟩)
  have hak : ∀ x ∈ A, Fits G K x :=
    fun _ hx a ha b hb => (hfirst hx).2.1 a (hK ha) b (hK hb)
  have hk : Free G K := fun a ha b hb c hc =>
    hs a (mem_of_mem_erase (hK ha)) b (mem_of_mem_erase (hK hb)) c (mem_of_mem_erase (hK hc))
  have ha : Free G A := fun a ha b hb c hc =>
    free_neighbors h4 y a (hN ha) b (hN hb) c (hN hc)
  have hdis : Disjoint K A := Finset.disjoint_left.mpr fun x hx hxA =>
    (mem_sdiff.mp (mem_filter.mp hxA).1).2 (mem_of_mem_erase (hK hx))
  have hsize := hcap _ (free_union hk ha hka hak)
  rw [card_union_of_disjoint hdis] at hsize
  have htwo : ∀ z ∈ R, 2 ≤ ((A \ B).filter (G.Adj z)).card := fun z hz => by
    have hsub : A.filter (G.Adj z) ⊆ (A \ B).filter (G.Adj z) := fun x hx => by
      obtain ⟨hxA, hzx⟩ := mem_filter.mp hx
      have hxB : x ∉ B := fun hxb => hnon hz ((hsecond hxb).2 z (hR hz) hzx.symm)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxA, hxB⟩, hzx⟩
    exact (mem_filter.mp hz).2.2.trans (card_le_card hsub)
  have hone : ∀ x ∈ A \ B, (R.filter (G.Adj x)).card ≤ 1 := fun x hx =>
    card_le_one.mpr fun a ha b hb =>
      (hfirst (mem_sdiff.mp hx).1).2.2 a (hR (mem_filter.mp ha).1) b (hR (mem_filter.mp hb).1)
        (mem_filter.mp ha).2 (mem_filter.mp hb).2
        (hnon (mem_filter.mp ha).1) (hnon (mem_filter.mp hb).1)
  have hcharge : 2 * R.card ≤ (A \ B).card := by
    calc 2 * R.card = ∑ _ ∈ R, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ z ∈ R, ((A \ B).filter (G.Adj z)).card := sum_le_sum htwo
      _ = ∑ x ∈ A \ B, (R.filter (G.Adj x)).card := transpose_edges G R (A \ B)
      _ ≤ ∑ _ ∈ A \ B, 1 := sum_le_sum hone
      _ = (A \ B).card := (card_eq_sum_ones _).symm
  have hpartition : K.card + R.card = (S.erase y).card := card_sdiff_add_card_eq_card hR
  have hcharges := card_sdiff_add_card_eq_card hBA
  have herase := card_erase_add_one hy
  omega

private lemma weighted_bound_universal {h : ℕ} (hh : 2 ≤ h) (h4 : G.CliqueFree 4)
    (hd : ∀ u, (univ.filter (G.Adj u)).card < h)
    (hcap : ∀ U, Free G U → U.card ≤ h - 1) (v : Fin n) :
    4 * n + (univ.filter (G.Adj v)).card +
      (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤
      h * h + 3 * h := by
  let N := univ.filter (G.Adj v)
  by_cases hT0 : ∑ y ∈ N, (N.filter (G.Adj y)).card = 0
  · rw [show ∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card = 0 from hT0]
    have h4n := induced_charge_universal hh h4 hd hcap
    have hdv := hd v
    omega
  · let family := (univ : Finset (Finset (Fin n))).filter (fun S => N ⊆ S ∧ Free G S)
    have ex : family.Nonempty := ⟨N, mem_filter.mpr ⟨mem_univ _, Subset.rfl, free_neighbors h4 v⟩⟩
    obtain ⟨S, hS, hmax⟩ := exists_max_image family Finset.card ex
    obtain ⟨hvs, hs⟩ := (mem_filter.mp hS).2
    have hm : ∀ x ∉ S, ¬ Free G (insert x S) := fun x hx hi => by
      have hle := hmax (insert x S) (mem_filter.mpr ⟨mem_univ _, hvs.trans (subset_insert x S), hi⟩)
      rw [card_insert_of_notMem hx] at hle; omega
    have hv : v ∉ S := fun hvS => by
      have hzero : ∀ y ∈ N, (N.filter (G.Adj y)).card = 0 := fun y hy =>
        card_eq_zero.mpr (eq_empty_of_forall_notMem fun z hz => by
          obtain ⟨hzN, hyz⟩ := mem_filter.mp hz
          exact hs v hvS y (hvs hy) z (hvs hzN) ⟨(mem_filter.mp hy).2, (mem_filter.mp hzN).2, hyz⟩)
      exact hT0 (sum_eq_zero hzero)
    have hdg : (∑ x ∈ univ \ S, (S.filter (G.Adj x)).card) +
        (∑ y ∈ S, (S.filter (G.Adj y)).card) ≤ (h - 1) * S.card := by
      rw [transpose_edges, ← sum_add_distrib]
      have hcol : ∀ y ∈ S, ((univ \ S).filter (G.Adj y)).card + (S.filter (G.Adj y)).card ≤ h - 1 := by
        intro y _
        have hsub : (univ \ S).filter (G.Adj y) ⊆ (univ.filter (G.Adj y)) \ (S.filter (G.Adj y)) := by
          intro z hz
          obtain ⟨hzS, hyz⟩ := mem_filter.mp hz
          obtain ⟨hzu, hzs⟩ := mem_sdiff.mp hzS
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzu, hyz⟩, fun hzt => hzs (mem_filter.mp hzt).1⟩
        have hsum := Nat.add_le_add_right (card_le_card hsub) (S.filter (G.Adj y)).card
        rw [card_sdiff_add_card_eq_card (filter_subset_filter (G.Adj y) (subset_univ S))] at hsum
        have := hd y; omega
      calc _ ≤ ∑ _y ∈ S, (h - 1) := sum_le_sum hcol
        _ = (h - 1) * S.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    have hcol : (∑ x ∈ univ \ S, (S.filter (FirstCharge G S x)).card) +
        (∑ x ∈ univ \ S, (S.filter (SecondCharge G S x)).card) +
        S.card * (2 * S.card) ≤ S.card * (2 * h) := by
      rw [transpose_count (univ \ S) S (FirstCharge G S),
          transpose_count (univ \ S) S (SecondCharge G S)]
      have hc := sum_le_sum (s := S) (fun y hy => column_bound_gen (by omega) h4 hcap hs hy)
      rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, sum_const, smul_eq_mul] at hc
      exact hc
    have hrow : 8 * (univ \ S).card + 2 * N.card ≤
        2 * (∑ x ∈ univ \ S, (S.filter (G.Adj x)).card) +
        (∑ x ∈ univ \ S, (S.filter (FirstCharge G S x)).card) +
        (∑ x ∈ univ \ S, (S.filter (SecondCharge G S x)).card) + 8 := by
      let A := univ \ S
      let f (x : Fin n) := 2 * (S.filter (G.Adj x)).card +
        (S.filter (FirstCharge G S x)).card + (S.filter (SecondCharge G S x)).card
      have hvA : v ∈ A := mem_sdiff.mpr ⟨mem_univ _, hv⟩
      have hrest : 8 * (A.erase v).card ≤ ∑ x ∈ A.erase v, f x := by
        calc 8 * (A.erase v).card = ∑ _ ∈ A.erase v, 8 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
          _ ≤ ∑ x ∈ A.erase v, f x := sum_le_sum fun x hx =>
                row_bound h4 hs hm (mem_sdiff.mp (mem_of_mem_erase hx)).2
      have hsub : N ⊆ S.filter (G.Adj v) := fun _ hy => mem_filter.mpr ⟨hvs hy, (mem_filter.mp hy).2⟩
      have hcenter : 2 * N.card ≤ f v := by have := card_le_card hsub; dsimp only [f]; omega
      have htotal := Nat.add_le_add hrest hcenter
      rw [sum_erase_add A f hvA] at htotal
      have hsize := card_erase_add_one hvA
      dsimp only [A, f] at htotal hsize
      rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum] at htotal
      omega
    have hlink : (∑ y ∈ N, (N.filter (G.Adj y)).card) ≤ ∑ y ∈ S, (S.filter (G.Adj y)).card := by
      calc _ ≤ ∑ y ∈ N, (S.filter (G.Adj y)).card :=
            sum_le_sum fun y _ => card_le_card (filter_subset_filter (G.Adj y) hvs)
        _ ≤ ∑ y ∈ S, (S.filter (G.Adj y)).card :=
            sum_le_sum_of_subset_of_nonneg hvs (fun _ _ _ => Nat.zero_le _)
    have hsize := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ, Fintype.card_fin] at hsize
    have hScap := hcap S hs
    have hquad : (4 * h + 6) * S.card + 8 ≤ S.card * (2 * S.card) + (2 * h * h + 6 * h) := by
      have h1 : S.card ≤ h - 1 := hScap
      zify [hh, show 1 ≤ h by omega] at h1 ⊢
      nlinarith
    zify [hh, show 1 ≤ h by omega] at hdg hcol hrow hlink hsize hquad ⊢
    nlinarith

-- Part C: Triangle lower bound + Mantel degree lower bound -> clean contradiction helper!
private lemma six_mul_choose_three (m : ℕ) : 6 * m.choose 3 = m * (m - 1) * (m - 2) := by
  calc 6 * m.choose 3 = 2 * (m.choose (2 + 1) * (2 + 1)) := by ring
    _ = m.choose (1 + 1) * (1 + 1) * (m - 2) := by rw [Nat.choose_succ_right_eq]; ring
    _ = _ := by rw [Nat.choose_succ_right_eq, Nat.choose_one_right]

private lemma mantel_link {G : SimpleGraph (Fin n)} (h4 : G.CliqueFree 4) (v : Fin n) :
    2 * (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤
      (univ.filter (G.Adj v)).card * (univ.filter (G.Adj v)).card := by
  let N := univ.filter (G.Adj v)
  have hN := free_neighbors h4 v
  have hsum : ∑ y ∈ N, ∑ z ∈ N.filter (G.Adj y), ((N.filter (G.Adj y)).card + (N.filter (G.Adj z)).card) ≤
      ∑ y ∈ N, ∑ _z ∈ N.filter (G.Adj y), N.card := by
    refine sum_le_sum fun y hy => sum_le_sum fun z hz => ?_
    have hyz : G.Adj y z := (mem_filter.mp hz).2
    have hdisj : Disjoint (N.filter (G.Adj y)) (N.filter (G.Adj z)) := by
      rw [Finset.disjoint_left]
      intro w hwy hwz
      exact hN y hy z (mem_filter.mp hz).1 w (mem_filter.mp hwy).1
        ⟨hyz, (mem_filter.mp hwy).2, (mem_filter.mp hwz).2⟩
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hlhs : ∑ y ∈ N, ∑ z ∈ N.filter (G.Adj y), ((N.filter (G.Adj y)).card + (N.filter (G.Adj z)).card) =
      2 * ∑ y ∈ N, (N.filter (G.Adj y)).card * (N.filter (G.Adj y)).card := by
    simp_rw [sum_add_distrib, sum_const, smul_eq_mul]
    have hswap : ∑ y ∈ N, ∑ z ∈ N.filter (G.Adj y), (N.filter (G.Adj z)).card =
        ∑ z ∈ N, (N.filter (G.Adj z)).card * (N.filter (G.Adj z)).card := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      have : ∀ y ∈ N, (if G.Adj y z then (N.filter (G.Adj z)).card else 0) =
          if G.Adj z y then (N.filter (G.Adj z)).card else 0 := fun y _ => by rw [G.adj_comm]
      rw [sum_congr rfl this, ← sum_filter, sum_const, smul_eq_mul]
    rw [hswap, two_mul]
  have hrhs : ∑ y ∈ N, ∑ _z ∈ N.filter (G.Adj y), N.card =
      N.card * ∑ y ∈ N, (N.filter (G.Adj y)).card := by
    simp_rw [sum_const, smul_eq_mul, ← sum_mul, mul_comm]
  have hcs : (∑ y ∈ N, (N.filter (G.Adj y)).card) * (∑ y ∈ N, (N.filter (G.Adj y)).card) ≤
      N.card * ∑ y ∈ N, (N.filter (G.Adj y)).card * (N.filter (G.Adj y)).card := by
    let f : Fin n → ℤ := fun y => ((N.filter (G.Adj y)).card : ℤ)
    have hnn : (0 : ℤ) ≤ ∑ a ∈ N, ∑ b ∈ N, (f a - f b) ^ 2 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
    have hexp : ∑ a ∈ N, ∑ b ∈ N, (f a - f b) ^ 2 =
        2 * ((N.card : ℤ) * (∑ a ∈ N, f a * f a) - (∑ a ∈ N, f a) * (∑ a ∈ N, f a)) := by
      have hpt : ∀ a b, (f a - f b) ^ 2 = f a * f a + f b * f b - 2 * (f a * f b) := fun a b => by ring
      simp_rw [hpt, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul]
      ring
    have hint : (∑ a ∈ N, f a) * (∑ a ∈ N, f a) ≤ (N.card : ℤ) * (∑ a ∈ N, f a * f a) := by linarith
    have hcast : ((∑ a ∈ N, (N.filter (G.Adj a)).card : ℕ) : ℤ) *
        ((∑ a ∈ N, (N.filter (G.Adj a)).card : ℕ) : ℤ) ≤
        (N.card : ℤ) * ((∑ a ∈ N, (N.filter (G.Adj a)).card * (N.filter (G.Adj a)).card : ℕ) : ℤ) := by
      simpa [f] using hint
    exact_mod_cast hcast
  rw [hlhs, hrhs] at hsum
  by_cases h0 : ∑ y ∈ N, (N.filter (G.Adj y)).card = 0
  · rw [h0]; omega
  · have hpos : 0 < ∑ y ∈ N, (N.filter (G.Adj y)).card := Nat.pos_of_ne_zero h0
    have hmul : 2 * (∑ y ∈ N, (N.filter (G.Adj y)).card) * (∑ y ∈ N, (N.filter (G.Adj y)).card) ≤
        N.card * N.card * (∑ y ∈ N, (N.filter (G.Adj y)).card) := by nlinarith
    exact Nat.le_of_mul_le_mul_right hmul hpos

private lemma exists_vertex_link_ge {G : SimpleGraph (Fin n)} (tri_lb : ℕ)
    (hcount : tri_lb * n < 3 * (G.cliqueFinset 3).card) :
    ∃ v : Fin n, 2 * (tri_lb + 1) ≤
      ∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card := by
  have hex : ∃ v : Fin n, tri_lb + 1 ≤ ((G.cliqueFinset 3).filter (fun K => v ∈ K)).card := by
    by_contra! h
    have hsum : 3 * (G.cliqueFinset 3).card ≤ tri_lb * n := by
      calc 3 * (G.cliqueFinset 3).card
          = ∑ K ∈ G.cliqueFinset 3, (univ.filter (fun v => v ∈ K)).card := by
            have pt (K) (hK : K ∈ G.cliqueFinset 3) : (univ.filter (fun v => v ∈ K)).card = 3 := by
              have he : univ.filter (fun v => v ∈ K) = K := by ext; simp
              rw [he]; exact (mem_cliqueFinset_iff.mp hK).card_eq
            rw [sum_congr rfl pt]; simp [Nat.mul_comm]
        _ = ∑ v : Fin n, ((G.cliqueFinset 3).filter (fun K => v ∈ K)).card := by
            simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; exact Finset.sum_comm
        _ ≤ ∑ _v : Fin n, tri_lb := sum_le_sum fun v _ => Nat.le_of_lt_succ (h v)
        _ = tri_lb * n := by simp [Nat.mul_comm]
    omega
  obtain ⟨v, hv⟩ := hex
  refine ⟨v, ?_⟩
  let T := (G.cliqueFinset 3).filter (fun K => v ∈ K)
  let N := univ.filter (G.Adj v)
  have link (K) (hK : K ∈ T) : (N.filter (fun u => u ∈ K)).card = 2 := by
    obtain ⟨hc, hvK⟩ := mem_filter.mp hK
    have hk := mem_cliqueFinset_iff.mp hc
    have he : N.filter (fun u => u ∈ K) = K.erase v := by
      ext y; simp only [N, mem_filter, mem_univ, true_and, mem_erase]
      exact ⟨fun h => ⟨h.1.ne.symm, h.2⟩, fun h => ⟨hk.isClique hvK h.2 h.1.symm, h.2⟩⟩
    rw [he, card_erase_of_mem hvK, hk.card_eq]
  have upper (y) (hy : y ∈ N) : (T.filter (fun K => y ∈ K)).card ≤ (N.filter (G.Adj y)).card := by
    have hne := (mem_filter.mp hy).2.ne
    apply le_trans _ (card_image_le (s := N.filter (G.Adj y)) (f := fun z => ({v, y, z} : Finset (Fin n))))
    apply card_le_card
    intro K hK
    obtain ⟨ht, hyK⟩ := mem_filter.mp hK
    obtain ⟨hc, hvK⟩ := mem_filter.mp ht
    have hk := mem_cliqueFinset_iff.mp hc
    have hlt : ({v, y} : Finset (Fin n)).card < K.card := by rw [card_pair hne, hk.card_eq]; decide
    obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card hlt
    simp only [mem_insert, mem_singleton, not_or] at hz'
    refine mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      hk.isClique hvK hz (Ne.symm hz'.1)⟩, hk.isClique hyK hz (Ne.symm hz'.2)⟩, ?_⟩
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, hvK, hyK, hz]
    · rw [hk.card_eq, card_insert_of_notMem, card_pair (Ne.symm hz'.2)]
      simp [hne, Ne.symm hz'.1]
  calc 2 * (tri_lb + 1) ≤ 2 * T.card := Nat.mul_le_mul_left 2 hv
    _ = ∑ K ∈ T, (N.filter (fun y => y ∈ K)).card := by rw [sum_congr rfl link]; simp [Nat.mul_comm]
    _ = ∑ y ∈ N, (T.filter (fun K => y ∈ K)).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; exact Finset.sum_comm
    _ ≤ _ := sum_le_sum upper


private lemma transversal_of_free_subset {n : ℕ} {G : SimpleGraph (Fin n)} {T : Finset (Fin n)}
    (hf : Free G T)
    (hlone : ∀ a ∈ T, ∀ b ∈ T, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) :
    cliqueTransversalNumber G ≤ n - T.card := by
  have ht : G.IsCliqueTransversal Tᶜ := by
    intro K hK
    obtain ⟨hm, hk⟩ := hK
    by_contra hn
    have sub : K ⊆ T := fun x hx => by
      by_contra he; exact hn ⟨x, hx, mem_compl.mpr he⟩
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hk
    have ab : G.Adj a b := hm.prop ha hb hab
    obtain ⟨z, hza, hzb⟩ := hlone a (sub ha) b (sub hb) ab
    have hcl : G.IsClique (↑(insert z K) : Set (Fin n)) := by
      rw [coe_insert]
      apply IsClique.insert hm.prop
      intro x hx _
      by_cases hax : a = x
      · exact hax ▸ hza
      by_cases hbx : b = x
      · exact hbx ▸ hzb
      exact (hf a (sub ha) b (sub hb) x (sub hx)
        ⟨ab, hm.prop ha hx hax, hm.prop hb hx hbx⟩).elim
    have hz : z ∈ K := hm.le_of_ge hcl (subset_insert z K) (mem_insert_self z K)
    exact hf z (sub hz) a (sub ha) b (sub hb) ⟨hza, hzb, ab⟩
  refine Nat.sInf_le ⟨Tᶜ, ht, ?_⟩
  simp [card_compl]

/-- Transfer `weighted_bound_universal` + KNS `(35, 41)` + Mantel to `G[Cᶜ]` at `H = 18`:
any lone-edge vertex cover `C` of a counterexample must satisfy `n - 81 ≤ C.card`! -/
private lemma cover18_ge_sub_81 {n : ℕ} {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (hdeg : ∀ v, (univ.filter (G.Adj v)).card < 18)
    (hfail : ¬ cliqueTransversalNumber G ≤ n - 18)
    (C : Finset (Fin n))
    (hC : ∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C)
    (hkns : ∀ m0 t0, 3 ≤ m0 → m0 ≤ n - C.card →
      (∀ t, 20 * m0 ≤ 27 * 17 + 6 * t → t0 ≤ t) →
      t0 * (n - C.card).choose 3 ≤
        m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card) :
    n - 81 ≤ C.card := by
  by_contra! hlt
  let m := n - C.card
  have hm82 : 82 ≤ m := by omega
  have hcard_compl : Fintype.card {x : Fin n // x ∉ C} = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  let e : Fin m ≃ {x : Fin n // x ∉ C} := (Fintype.equivFinOfCardEq hcard_compl).symm
  let emb : Fin m ↪ Fin n := ⟨fun i => (e i).val, fun i j hij => e.injective (Subtype.ext hij)⟩
  let G' : SimpleGraph (Fin m) := G.comap emb
  have hG'_4 : G'.CliqueFree 4 := by
    intro s hs
    apply h4 (s.map emb)
    refine ⟨?_, by rw [card_map, hs.2]⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact hs.1 ha hb (fun h => hxy (congrArg emb h))
  have hG'_deg : ∀ v : Fin m, (univ.filter (G'.Adj v)).card < 18 := by
    intro v
    have hmap : (univ.filter (G'.Adj v)).map emb ⊆ univ.filter (G.Adj (emb v)) := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
    have hle := card_le_card hmap
    rw [card_map] at hle
    exact lt_of_le_of_lt hle (hdeg (emb v))
  have hG'_cap : ∀ U : Finset (Fin m), Free G' U → U.card ≤ 17 := by
    intro U hU
    have hfree : Free G (U.map emb) := by
      intro a ha b hb c hc ⟨hab, hac, hbc⟩
      obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
      obtain ⟨b', hb', rfl⟩ := mem_map.mp hb
      obtain ⟨c', hc', rfl⟩ := mem_map.mp hc
      exact hU a' ha' b' hb' c' hc' ⟨hab, hac, hbc⟩
    have hlone : ∀ a ∈ U.map emb, ∀ b ∈ U.map emb, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b := by
      intro a ha b hb hab
      obtain ⟨a', _, rfl⟩ := mem_map.mp ha
      obtain ⟨b', _, rfl⟩ := mem_map.mp hb
      by_contra hno
      rcases hC (emb a') (emb b') hab hno with haC | hbC
      · exact (e a').property haC
      · exact (e b').property hbC
    have htr := transversal_of_free_subset hfree hlone
    rw [card_map] at htr
    omega
  have htri_eq : (G'.cliqueFinset 3).card = ((G.cliqueFinset 3).filter fun T => Disjoint T C).card := by
    apply Finset.card_bij (fun T _ => T.map emb)
    · intro T hT
      rw [mem_cliqueFinset_iff] at hT
      rw [mem_filter, mem_cliqueFinset_iff]
      refine ⟨⟨?_, by rw [card_map, hT.2]⟩, ?_⟩
      · intro x hx y hy hxy
        obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
        obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
        exact hT.1 ha hb (fun h => hxy (congrArg emb h))
      · rw [Finset.disjoint_left]
        intro x hx hxC
        obtain ⟨a, _, rfl⟩ := mem_map.mp hx
        exact (e a).property hxC
    · intro T1 _ T2 _ hEq
      ext a
      have := congrArg (fun S => emb a ∈ S) hEq
      simpa [mem_map] using this
    · intro T hT
      obtain ⟨hTcl, hTdisj⟩ := mem_filter.mp hT
      rw [mem_cliqueFinset_iff] at hTcl
      have hnotC : ∀ x ∈ T, x ∉ C := fun x hx hxC => (Finset.disjoint_left.mp hTdisj) hx hxC
      let T' : Finset (Fin m) := univ.filter (fun i => emb i ∈ T)
      have hmap_eq : T'.map emb = T := by
        ext x
        simp only [T', mem_map, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx
          refine ⟨e.symm ⟨x, hnotC x hx⟩, ?_, ?_⟩
          · change (e (e.symm ⟨x, hnotC x hx⟩)).val ∈ T; simpa using hx
          · change (e (e.symm ⟨x, hnotC x hx⟩)).val = x; simp
      refine ⟨T', ?_, hmap_eq⟩
      rw [mem_cliqueFinset_iff]
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        exact hTcl.1 (mem_filter.mp ha).2 (mem_filter.mp hb).2 (fun h => hab (emb.injective h))
      · have := congrArg Finset.card hmap_eq
        rw [card_map, hTcl.2] at this
        exact this
  have hl := hkns 35 41 (by decide) (by omega) (fun t ht => by omega)
  have h35 : (35 : ℕ).choose 3 = 6545 := by decide
  rw [h35, ← htri_eq] at hl
  have hsix := six_mul_choose_three m
  have hlow : m * 81 * 80 ≤ 6 * m.choose 3 := by
    rw [hsix]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left m (by omega)) (by omega)
  have htri : 20 * m < 3 * (G'.cliqueFinset 3).card := by
    have : 41 * m.choose 3 ≤ 6545 * (G'.cliqueFinset 3).card := hl
    nlinarith
  obtain ⟨v, hv42⟩ := exists_vertex_link_ge 20 htri
  have hm := mantel_link hG'_4 v
  have hwb := weighted_bound_universal (h := 18) (by omega) hG'_4 hG'_deg hG'_cap v
  let d := (univ.filter (G'.Adj v)).card
  let T := ∑ y ∈ univ.filter (G'.Adj v), ((univ.filter (G'.Adj v)).filter (G'.Adj y)).card
  have hT42 : 42 ≤ T := by convert hv42
  have hm' : 2 * T ≤ d * d := by convert hm
  have hwb' : 4 * m + d + T ≤ 378 := by convert hwb
  have hd10 : 10 ≤ d := by
    by_contra! hlt'
    have h9 : d ≤ 9 := by omega
    have h99 : d * d ≤ 81 := Nat.mul_le_mul h9 h9
    omega
  omega

end LocalTriangleUniv


end

open Finset SimpleGraph
open scoped Classical

/-- Residual lone-edge `K_4`-free graphs at `Erdos151.H n = 18` on `99 ≤ n ≤ 133`, now carrying the
sharpened vertex-cover lower bound `n - 81 ≤ C.card` (+35 vertices stronger than `n - 116 ≤ C.card`). -/
def H1 : Prop :=
  ∀ (n : ℕ), Erdos151.H n = 18 → 99 ≤ n → n ≤ 133 → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < 18) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∃ u v, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v) →
    (∀ x y, G.Adj x y → ∀ S : Finset (Fin n),
      (∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u)) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) →
      S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < 18) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = 18 → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ C : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      n - 81 ≤ C.card ∧
      (∀ m0 t0, 3 ≤ m0 → m0 ≤ n - C.card →
        (∀ t, 20 * m0 ≤ 27 * 17 + 6 * t → t0 ≤ t) →
        t0 * (n - C.card).choose 3 ≤
          m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card)) →
    cliqueTransversalNumber G ≤ n - 18

/-- Top surviving order `n = 134` of lone-edge `K_4`-free `Erdos151.H n = 18` (`n = 135, 136`
eliminated via `R(3, 19) ≤ 135`), now carrying `53 ≤ C.card` (`134 - 81 ≤ C.card`). -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 134)),
    Erdos151.H 134 = 18 →
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < 18) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∃ u v, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v) →
    (∀ x y, G.Adj x y → ∀ S : Finset (Fin 134),
      (∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u)) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) →
      S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < 18) →
    (¬ ∃ R : SimpleGraph (Fin 134), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H 133 = 18 → ∀ v, ¬ ∃ R : SimpleGraph (Fin 134), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ C : Finset (Fin 134),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      53 ≤ C.card ∧
      (∀ m0 t0, 3 ≤ m0 → m0 ≤ 134 - C.card →
        (∀ t, 20 * m0 ≤ 27 * 17 + 6 * t → t0 ≤ t) →
        t0 * (134 - C.card).choose 3 ≤
          m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card)) →
    cliqueTransversalNumber G ≤ 134 - 18

theorem main :
    H1 → H2 →
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro hlo h134 n hH h99 h136 G h4 hdeg hcod hHasLone hbip hfolk htau2 hcov
  by_cases hge135 : 135 ≤ n
  · have h19 := RamseyWeight151Even.threshold19 hge135
    omega
  · by_contra hfail
    have hcov' : ∀ C : Finset (Fin n),
        (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
        n - 81 ≤ C.card ∧
        (∀ m0 t0, 3 ≤ m0 → m0 ≤ n - C.card →
          (∀ t, 20 * m0 ≤ 27 * 17 + 6 * t → t0 ≤ t) →
          t0 * (n - C.card).choose 3 ≤
            m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card) := fun C hC => by
      obtain ⟨_, hkns, _⟩ := hcov C hC
      exact ⟨LocalTriangleUniv.cover18_ge_sub_81 h4 hdeg hfail C hC hkns, hkns⟩
    by_cases hn134 : n = 134
    · subst hn134
      exact hfail (h134 G hH h4 hdeg hcod hHasLone hbip hfolk htau2 hcov')
    · exact hfail (hlo n hH h99 (by omega) G h4 hdeg hcod hHasLone hbip hfolk htau2 hcov')

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
