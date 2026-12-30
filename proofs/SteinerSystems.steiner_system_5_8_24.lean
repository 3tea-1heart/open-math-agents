import FormalConjectures.Wikipedia.SteinerSystem
-- Credit: @Deldor14
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a1fe9c76856fba078a5ccf127d92c40e9f48c59/proofs/SteinerSystems.steiner_system_5_8_24.lean (via LTS Wiki)
/-
The large Witt design, with a cyclic incidence certificate.

The 23-cycle on the finite points fixes point 23. Order the 759 octads in
23 rows of 33, where row k is row zero translated by k and the first eleven
columns of each row contain point 23. The bit mask for point zero then gives
all other finite points by rotation. Neither the symmetry nor the provenance
of the seed needs to be assumed. We check all block sizes and all 42504
five-fold intersections directly in the kernel.
-/
namespace OMA.Witt
open Finset

private def col (i : Nat) : Nat :=
  let m := 2^759 - 1
  if i = 23 then m / (2^33 - 1) * 2047 else
    (0x2662890631e211360a64c13043988b4c6f0098fc4d34e9884870f08640e01c98715962f10962d0ab4b1295c654a95514144b550a2a189990a2c03c2720d001f088198007c20380001f002000000000000000000000000000000001ffffffff <<< (33*i)) % m

private def block (j : Fin 759) : Finset (Fin 24) :=
  ((List.finRange 24).filter (fun i : Fin 24 => (col i).testBit j)).toFinset
private def B := univ.image block
private def meet (a b c d e : Nat) := col a &&& col b &&& col c &&& col d &&& col e
private def test (a b c d e : Nat) :=
  let x := meet a b c d e
  decide (x < 2^759 ∧ x.isPowerOfTwo)
private def check (a : Nat) := (List.range a).all fun b =>
  (List.range b).all fun c => (List.range c).all fun d => (List.range d).all (test a b c d)

-- Keep each kernel check small enough for a bounded-memory runner.
private lemma of_all {P : Nat → Bool} {l n a : Nat} (h : (List.range' l n).all P = true) (h1 : l ≤ a)
    (h2 : a < l + n) : P a = true := List.all_eq_true.mp h a (List.mem_range'_1.mpr ⟨h1, h2⟩)
private theorem c0 : (List.range' 0 18).all check = true := by decide +kernel
private theorem c1 : (List.range' 18 2).all check = true := by decide +kernel
private theorem c2 : (List.range' 20 2).all check = true := by decide +kernel
private theorem c3 : (List.range' 22 1).all check = true := by decide +kernel
private theorem c4 : (List.range' 23 1).all check = true := by decide +kernel
private theorem checked : ∀ a < 24, check a = true := fun a ha =>
  if h : a < 18 then of_all c0 (Nat.zero_le _) h else if h1 : a < 20 then of_all c1 (by omega) h1 else
  if h2 : a < 22 then of_all c2 (by omega) h2 else if h3 : a < 23 then of_all c3 (by omega) h3 else
  of_all c4 (by omega) (by omega)
private def cb (n : Nat) : Bool :=
  decide (((List.finRange 24).filter (fun i : Fin 24 => (col i).testBit n)).length = 8)

private theorem cards : (List.range 759).all cb = true := by decide +kernel

private lemma cardBlock (j : Fin 759) : (block j).card = 8 := by
  rw [block, List.toFinset_card_of_nodup ((List.nodup_finRange 24).filter _)]
  exact of_decide_eq_true (List.all_eq_true.mp cards j.val (List.mem_range.mpr j.isLt))

set_option maxRecDepth 4000 in
private lemma cover (R : Finset (Fin 24)) (hR : R.card = 5) : (B.filter (R ⊆ ·)).card = 1 := by
  let f := R.orderEmbOfFin hR
  have h₁ : (f 1).val < (f 2).val := f.strictMono (by decide : (1 : Fin 5) < 2)
  have h₂ : (f 2).val < (f 3).val := f.strictMono (by decide : (2 : Fin 5) < 3)
  have h₃ : (f 3).val < (f 4).val := f.strictMono (by decide : (3 : Fin 5) < 4)
  have h₀ : (f 0).val < (f 1).val := f.strictMono (by decide : (0 : Fin 5) < 1)
  have H := checked _ (f 4).isLt
  simp only [check,List.all_eq_true,List.mem_range] at H
  let w := meet (f 4) (f 3) (f 2) (f 1) (f 0)
  have he : w < 2^759 ∧ w.isPowerOfTwo := by
    apply of_decide_eq_true
    exact H _ h₃ _ h₂ _ h₁ _ h₀
  obtain ⟨hlt, l, hpow⟩ := he
  rw [hpow, Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at hlt
  let k : Fin 759 := ⟨l,hlt⟩
  have hb (j : Fin 759) : R ⊆ block j ↔ w.testBit j = true := by
    simp only [w,meet,Nat.testBit_and,Bool.and_eq_true]
    constructor
    · intro h
      have A (i : Fin 5) : (col (f i)).testBit j = true := by
        simpa [block] using h (R.orderEmbOfFin_mem hR i)
      exact ⟨⟨⟨⟨A 4,A 3⟩,A 2⟩,A 1⟩,A 0⟩
    · intro ⟨⟨⟨⟨e₄,e₃⟩,e₂⟩,e₁⟩,e₀⟩ t ht
      have ht' : t ∈ Set.range f := by simpa [f] using ht
      obtain ⟨i,rfl⟩ := ht'
      simp [block]
      fin_cases i <;> assumption
  apply Finset.card_eq_one.mpr
  refine ⟨block k,?_⟩
  ext T
  simp only [B,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_singleton]
  constructor
  · rintro ⟨⟨j,rfl⟩,hj⟩
    have hz := (hb j).mp hj
    rw [hpow,Nat.testBit_two_pow] at hz
    exact congrArg block (Fin.ext (of_decide_eq_true hz).symm)
  · rintro rfl
    refine ⟨⟨k,rfl⟩,(hb k).mpr ?_⟩
    rw [hpow,Nat.testBit_two_pow]
    exact decide_eq_true rfl
end OMA.Witt
theorem OMA.solution : type_of% @SteinerSystems.steiner_system_5_8_24 := by
  refine ⟨⟨OMA.Witt.B,?_,OMA.Witt.cover⟩⟩
  intro b hb
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
  exact OMA.Witt.cardBlock j
