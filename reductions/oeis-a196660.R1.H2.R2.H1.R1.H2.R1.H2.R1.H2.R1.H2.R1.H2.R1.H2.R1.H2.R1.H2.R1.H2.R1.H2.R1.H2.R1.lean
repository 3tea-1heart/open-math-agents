import OMAReductions.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a196660.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2821 (cases in [2672, 2821]). -/

namespace OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    haveI : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

private theorem exists_2672 (ho : Odd 2672) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2672) ∣ p + 1 ∧ p < 2672 * 2672 :=
  by exact absurd ho (by decide)
private theorem exists_2673 (ho : Odd 2673) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2673) ∣ p + 1 ∧ p < 2673 * 2673 :=
  ⟨10691, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2674 (ho : Odd 2674) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2674) ∣ p + 1 ∧ p < 2674 * 2674 :=
  by exact absurd ho (by decide)
private theorem exists_2675 (ho : Odd 2675) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2675) ∣ p + 1 ∧ p < 2675 * 2675 :=
  ⟨32099, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2676 (ho : Odd 2676) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2676) ∣ p + 1 ∧ p < 2676 * 2676 :=
  by exact absurd ho (by decide)
private theorem exists_2677 (ho : Odd 2677) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2677) ∣ p + 1 ∧ p < 2677 * 2677 :=
  ⟨16061, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2678 (ho : Odd 2678) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2678) ∣ p + 1 ∧ p < 2678 * 2678 :=
  by exact absurd ho (by decide)
private theorem exists_2679 (ho : Odd 2679) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2679) ∣ p + 1 ∧ p < 2679 * 2679 :=
  ⟨16073, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2680 (ho : Odd 2680) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2680) ∣ p + 1 ∧ p < 2680 * 2680 :=
  by exact absurd ho (by decide)
private theorem exists_2681 (ho : Odd 2681) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2681) ∣ p + 1 ∧ p < 2681 * 2681 :=
  ⟨10723, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2682 (ho : Odd 2682) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2682) ∣ p + 1 ∧ p < 2682 * 2682 :=
  by exact absurd ho (by decide)
private theorem exists_2683 (ho : Odd 2683) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2683) ∣ p + 1 ∧ p < 2683 * 2683 :=
  ⟨16097, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2684 (ho : Odd 2684) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2684) ∣ p + 1 ∧ p < 2684 * 2684 :=
  by exact absurd ho (by decide)
private theorem exists_2685 (ho : Odd 2685) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2685) ∣ p + 1 ∧ p < 2685 * 2685 :=
  ⟨10739, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2686 (ho : Odd 2686) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2686) ∣ p + 1 ∧ p < 2686 * 2686 :=
  by exact absurd ho (by decide)
private theorem exists_2687 (ho : Odd 2687) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2687) ∣ p + 1 ∧ p < 2687 * 2687 :=
  ⟨59113, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2688 (ho : Odd 2688) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2688) ∣ p + 1 ∧ p < 2688 * 2688 :=
  by exact absurd ho (by decide)
private theorem exists_2689 (ho : Odd 2689) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2689) ∣ p + 1 ∧ p < 2689 * 2689 :=
  ⟨80669, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2690 (ho : Odd 2690) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2690) ∣ p + 1 ∧ p < 2690 * 2690 :=
  by exact absurd ho (by decide)
private theorem exists_2691 (ho : Odd 2691) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2691) ∣ p + 1 ∧ p < 2691 * 2691 :=
  ⟨5381, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2692 (ho : Odd 2692) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2692) ∣ p + 1 ∧ p < 2692 * 2692 :=
  by exact absurd ho (by decide)
private theorem exists_2693 (ho : Odd 2693) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2693) ∣ p + 1 ∧ p < 2693 * 2693 :=
  ⟨10771, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2694 (ho : Odd 2694) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2694) ∣ p + 1 ∧ p < 2694 * 2694 :=
  by exact absurd ho (by decide)
private theorem exists_2695 (ho : Odd 2695) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2695) ∣ p + 1 ∧ p < 2695 * 2695 :=
  ⟨21559, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2696 (ho : Odd 2696) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2696) ∣ p + 1 ∧ p < 2696 * 2696 :=
  by exact absurd ho (by decide)
private theorem exists_2697 (ho : Odd 2697) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2697) ∣ p + 1 ∧ p < 2697 * 2697 :=
  ⟨5393, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2698 (ho : Odd 2698) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2698) ∣ p + 1 ∧ p < 2698 * 2698 :=
  by exact absurd ho (by decide)
private theorem exists_2699 (ho : Odd 2699) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2699) ∣ p + 1 ∧ p < 2699 * 2699 :=
  ⟨16193, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2700 (ho : Odd 2700) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2700) ∣ p + 1 ∧ p < 2700 * 2700 :=
  by exact absurd ho (by decide)
private theorem exists_2701 (ho : Odd 2701) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2701) ∣ p + 1 ∧ p < 2701 * 2701 :=
  ⟨32411, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2702 (ho : Odd 2702) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2702) ∣ p + 1 ∧ p < 2702 * 2702 :=
  by exact absurd ho (by decide)
private theorem exists_2703 (ho : Odd 2703) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2703) ∣ p + 1 ∧ p < 2703 * 2703 :=
  ⟨16217, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2704 (ho : Odd 2704) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2704) ∣ p + 1 ∧ p < 2704 * 2704 :=
  by exact absurd ho (by decide)
private theorem exists_2705 (ho : Odd 2705) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2705) ∣ p + 1 ∧ p < 2705 * 2705 :=
  ⟨16229, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2706 (ho : Odd 2706) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2706) ∣ p + 1 ∧ p < 2706 * 2706 :=
  by exact absurd ho (by decide)
private theorem exists_2707 (ho : Odd 2707) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2707) ∣ p + 1 ∧ p < 2707 * 2707 :=
  ⟨5413, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2708 (ho : Odd 2708) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2708) ∣ p + 1 ∧ p < 2708 * 2708 :=
  by exact absurd ho (by decide)
private theorem exists_2709 (ho : Odd 2709) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2709) ∣ p + 1 ∧ p < 2709 * 2709 :=
  ⟨5417, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2710 (ho : Odd 2710) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2710) ∣ p + 1 ∧ p < 2710 * 2710 :=
  by exact absurd ho (by decide)
private theorem exists_2711 (ho : Odd 2711) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2711) ∣ p + 1 ∧ p < 2711 * 2711 :=
  ⟨27109, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2712 (ho : Odd 2712) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2712) ∣ p + 1 ∧ p < 2712 * 2712 :=
  by exact absurd ho (by decide)
private theorem exists_2713 (ho : Odd 2713) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2713) ∣ p + 1 ∧ p < 2713 * 2713 :=
  ⟨65111, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2714 (ho : Odd 2714) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2714) ∣ p + 1 ∧ p < 2714 * 2714 :=
  by exact absurd ho (by decide)
private theorem exists_2715 (ho : Odd 2715) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2715) ∣ p + 1 ∧ p < 2715 * 2715 :=
  ⟨10859, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2716 (ho : Odd 2716) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2716) ∣ p + 1 ∧ p < 2716 * 2716 :=
  by exact absurd ho (by decide)
private theorem exists_2717 (ho : Odd 2717) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2717) ∣ p + 1 ∧ p < 2717 * 2717 :=
  ⟨10867, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2718 (ho : Odd 2718) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2718) ∣ p + 1 ∧ p < 2718 * 2718 :=
  by exact absurd ho (by decide)
private theorem exists_2719 (ho : Odd 2719) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2719) ∣ p + 1 ∧ p < 2719 * 2719 :=
  ⟨5437, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2720 (ho : Odd 2720) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2720) ∣ p + 1 ∧ p < 2720 * 2720 :=
  by exact absurd ho (by decide)
private theorem exists_2721 (ho : Odd 2721) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2721) ∣ p + 1 ∧ p < 2721 * 2721 :=
  ⟨5441, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2722 (ho : Odd 2722) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2722) ∣ p + 1 ∧ p < 2722 * 2722 :=
  by exact absurd ho (by decide)
private theorem exists_2723 (ho : Odd 2723) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2723) ∣ p + 1 ∧ p < 2723 * 2723 :=
  ⟨10891, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2724 (ho : Odd 2724) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2724) ∣ p + 1 ∧ p < 2724 * 2724 :=
  by exact absurd ho (by decide)
private theorem exists_2725 (ho : Odd 2725) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2725) ∣ p + 1 ∧ p < 2725 * 2725 :=
  ⟨5449, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2726 (ho : Odd 2726) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2726) ∣ p + 1 ∧ p < 2726 * 2726 :=
  by exact absurd ho (by decide)
private theorem exists_2727 (ho : Odd 2727) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2727) ∣ p + 1 ∧ p < 2727 * 2727 :=
  ⟨16361, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2728 (ho : Odd 2728) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2728) ∣ p + 1 ∧ p < 2728 * 2728 :=
  by exact absurd ho (by decide)
private theorem exists_2729 (ho : Odd 2729) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2729) ∣ p + 1 ∧ p < 2729 * 2729 :=
  ⟨49121, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2730 (ho : Odd 2730) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2730) ∣ p + 1 ∧ p < 2730 * 2730 :=
  by exact absurd ho (by decide)
private theorem exists_2731 (ho : Odd 2731) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2731) ∣ p + 1 ∧ p < 2731 * 2731 :=
  ⟨32771, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2732 (ho : Odd 2732) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2732) ∣ p + 1 ∧ p < 2732 * 2732 :=
  by exact absurd ho (by decide)
private theorem exists_2733 (ho : Odd 2733) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2733) ∣ p + 1 ∧ p < 2733 * 2733 :=
  ⟨21863, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2734 (ho : Odd 2734) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2734) ∣ p + 1 ∧ p < 2734 * 2734 :=
  by exact absurd ho (by decide)
private theorem exists_2735 (ho : Odd 2735) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2735) ∣ p + 1 ∧ p < 2735 * 2735 :=
  ⟨10939, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2736 (ho : Odd 2736) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2736) ∣ p + 1 ∧ p < 2736 * 2736 :=
  by exact absurd ho (by decide)
private theorem exists_2737 (ho : Odd 2737) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2737) ∣ p + 1 ∧ p < 2737 * 2737 :=
  ⟨16421, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2738 (ho : Odd 2738) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2738) ∣ p + 1 ∧ p < 2738 * 2738 :=
  by exact absurd ho (by decide)
private theorem exists_2739 (ho : Odd 2739) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2739) ∣ p + 1 ∧ p < 2739 * 2739 :=
  ⟨5477, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2740 (ho : Odd 2740) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2740) ∣ p + 1 ∧ p < 2740 * 2740 :=
  by exact absurd ho (by decide)
private theorem exists_2741 (ho : Odd 2741) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2741) ∣ p + 1 ∧ p < 2741 * 2741 :=
  ⟨27409, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2742 (ho : Odd 2742) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2742) ∣ p + 1 ∧ p < 2742 * 2742 :=
  by exact absurd ho (by decide)
private theorem exists_2743 (ho : Odd 2743) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2743) ∣ p + 1 ∧ p < 2743 * 2743 :=
  ⟨21943, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2744 (ho : Odd 2744) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2744) ∣ p + 1 ∧ p < 2744 * 2744 :=
  by exact absurd ho (by decide)
private theorem exists_2745 (ho : Odd 2745) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2745) ∣ p + 1 ∧ p < 2745 * 2745 :=
  ⟨10979, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2746 (ho : Odd 2746) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2746) ∣ p + 1 ∧ p < 2746 * 2746 :=
  by exact absurd ho (by decide)
private theorem exists_2747 (ho : Odd 2747) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2747) ∣ p + 1 ∧ p < 2747 * 2747 :=
  ⟨10987, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2748 (ho : Odd 2748) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2748) ∣ p + 1 ∧ p < 2748 * 2748 :=
  by exact absurd ho (by decide)
private theorem exists_2749 (ho : Odd 2749) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2749) ∣ p + 1 ∧ p < 2749 * 2749 :=
  ⟨16493, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2750 (ho : Odd 2750) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2750) ∣ p + 1 ∧ p < 2750 * 2750 :=
  by exact absurd ho (by decide)
private theorem exists_2751 (ho : Odd 2751) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2751) ∣ p + 1 ∧ p < 2751 * 2751 :=
  ⟨5501, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2752 (ho : Odd 2752) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2752) ∣ p + 1 ∧ p < 2752 * 2752 :=
  by exact absurd ho (by decide)
private theorem exists_2753 (ho : Odd 2753) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2753) ∣ p + 1 ∧ p < 2753 * 2753 :=
  ⟨27529, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2754 (ho : Odd 2754) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2754) ∣ p + 1 ∧ p < 2754 * 2754 :=
  by exact absurd ho (by decide)
private theorem exists_2755 (ho : Odd 2755) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2755) ∣ p + 1 ∧ p < 2755 * 2755 :=
  ⟨16529, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2756 (ho : Odd 2756) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2756) ∣ p + 1 ∧ p < 2756 * 2756 :=
  by exact absurd ho (by decide)
private theorem exists_2757 (ho : Odd 2757) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2757) ∣ p + 1 ∧ p < 2757 * 2757 :=
  ⟨11027, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2758 (ho : Odd 2758) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2758) ∣ p + 1 ∧ p < 2758 * 2758 :=
  by exact absurd ho (by decide)
private theorem exists_2759 (ho : Odd 2759) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2759) ∣ p + 1 ∧ p < 2759 * 2759 :=
  ⟨16553, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2760 (ho : Odd 2760) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2760) ∣ p + 1 ∧ p < 2760 * 2760 :=
  by exact absurd ho (by decide)
private theorem exists_2761 (ho : Odd 2761) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2761) ∣ p + 1 ∧ p < 2761 * 2761 :=
  ⟨5521, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2762 (ho : Odd 2762) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2762) ∣ p + 1 ∧ p < 2762 * 2762 :=
  by exact absurd ho (by decide)
private theorem exists_2763 (ho : Odd 2763) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2763) ∣ p + 1 ∧ p < 2763 * 2763 :=
  ⟨44207, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2764 (ho : Odd 2764) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2764) ∣ p + 1 ∧ p < 2764 * 2764 :=
  by exact absurd ho (by decide)
private theorem exists_2765 (ho : Odd 2765) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2765) ∣ p + 1 ∧ p < 2765 * 2765 :=
  ⟨11059, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2766 (ho : Odd 2766) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2766) ∣ p + 1 ∧ p < 2766 * 2766 :=
  by exact absurd ho (by decide)
private theorem exists_2767 (ho : Odd 2767) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2767) ∣ p + 1 ∧ p < 2767 * 2767 :=
  ⟨33203, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2768 (ho : Odd 2768) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2768) ∣ p + 1 ∧ p < 2768 * 2768 :=
  by exact absurd ho (by decide)
private theorem exists_2769 (ho : Odd 2769) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2769) ∣ p + 1 ∧ p < 2769 * 2769 :=
  ⟨27689, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2770 (ho : Odd 2770) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2770) ∣ p + 1 ∧ p < 2770 * 2770 :=
  by exact absurd ho (by decide)
private theorem exists_2771 (ho : Odd 2771) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2771) ∣ p + 1 ∧ p < 2771 * 2771 :=
  ⟨11083, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2772 (ho : Odd 2772) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2772) ∣ p + 1 ∧ p < 2772 * 2772 :=
  by exact absurd ho (by decide)
private theorem exists_2773 (ho : Odd 2773) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2773) ∣ p + 1 ∧ p < 2773 * 2773 :=
  ⟨38821, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2774 (ho : Odd 2774) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2774) ∣ p + 1 ∧ p < 2774 * 2774 :=
  by exact absurd ho (by decide)
private theorem exists_2775 (ho : Odd 2775) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2775) ∣ p + 1 ∧ p < 2775 * 2775 :=
  ⟨16649, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2776 (ho : Odd 2776) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2776) ∣ p + 1 ∧ p < 2776 * 2776 :=
  by exact absurd ho (by decide)
private theorem exists_2777 (ho : Odd 2777) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2777) ∣ p + 1 ∧ p < 2777 * 2777 :=
  ⟨16661, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2778 (ho : Odd 2778) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2778) ∣ p + 1 ∧ p < 2778 * 2778 :=
  by exact absurd ho (by decide)
private theorem exists_2779 (ho : Odd 2779) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2779) ∣ p + 1 ∧ p < 2779 * 2779 :=
  ⟨5557, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2780 (ho : Odd 2780) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2780) ∣ p + 1 ∧ p < 2780 * 2780 :=
  by exact absurd ho (by decide)
private theorem exists_2781 (ho : Odd 2781) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2781) ∣ p + 1 ∧ p < 2781 * 2781 :=
  ⟨22247, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2782 (ho : Odd 2782) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2782) ∣ p + 1 ∧ p < 2782 * 2782 :=
  by exact absurd ho (by decide)
private theorem exists_2783 (ho : Odd 2783) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2783) ∣ p + 1 ∧ p < 2783 * 2783 :=
  ⟨11131, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2784 (ho : Odd 2784) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2784) ∣ p + 1 ∧ p < 2784 * 2784 :=
  by exact absurd ho (by decide)
private theorem exists_2785 (ho : Odd 2785) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2785) ∣ p + 1 ∧ p < 2785 * 2785 :=
  ⟨5569, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2786 (ho : Odd 2786) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2786) ∣ p + 1 ∧ p < 2786 * 2786 :=
  by exact absurd ho (by decide)
private theorem exists_2787 (ho : Odd 2787) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2787) ∣ p + 1 ∧ p < 2787 * 2787 :=
  ⟨5573, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2788 (ho : Odd 2788) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2788) ∣ p + 1 ∧ p < 2788 * 2788 :=
  by exact absurd ho (by decide)
private theorem exists_2789 (ho : Odd 2789) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2789) ∣ p + 1 ∧ p < 2789 * 2789 :=
  ⟨44623, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2790 (ho : Odd 2790) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2790) ∣ p + 1 ∧ p < 2790 * 2790 :=
  by exact absurd ho (by decide)
private theorem exists_2791 (ho : Odd 2791) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2791) ∣ p + 1 ∧ p < 2791 * 2791 :=
  ⟨5581, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2792 (ho : Odd 2792) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2792) ∣ p + 1 ∧ p < 2792 * 2792 :=
  by exact absurd ho (by decide)
private theorem exists_2793 (ho : Odd 2793) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2793) ∣ p + 1 ∧ p < 2793 * 2793 :=
  ⟨11171, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2794 (ho : Odd 2794) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2794) ∣ p + 1 ∧ p < 2794 * 2794 :=
  by exact absurd ho (by decide)
private theorem exists_2795 (ho : Odd 2795) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2795) ∣ p + 1 ∧ p < 2795 * 2795 :=
  ⟨67079, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2796 (ho : Odd 2796) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2796) ∣ p + 1 ∧ p < 2796 * 2796 :=
  by exact absurd ho (by decide)
private theorem exists_2797 (ho : Odd 2797) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2797) ∣ p + 1 ∧ p < 2797 * 2797 :=
  ⟨33563, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2798 (ho : Odd 2798) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2798) ∣ p + 1 ∧ p < 2798 * 2798 :=
  by exact absurd ho (by decide)
private theorem exists_2799 (ho : Odd 2799) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2799) ∣ p + 1 ∧ p < 2799 * 2799 :=
  ⟨22391, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2800 (ho : Odd 2800) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2800) ∣ p + 1 ∧ p < 2800 * 2800 :=
  by exact absurd ho (by decide)
private theorem exists_2801 (ho : Odd 2801) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2801) ∣ p + 1 ∧ p < 2801 * 2801 :=
  ⟨50417, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2802 (ho : Odd 2802) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2802) ∣ p + 1 ∧ p < 2802 * 2802 :=
  by exact absurd ho (by decide)
private theorem exists_2803 (ho : Odd 2803) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2803) ∣ p + 1 ∧ p < 2803 * 2803 :=
  ⟨39241, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2804 (ho : Odd 2804) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2804) ∣ p + 1 ∧ p < 2804 * 2804 :=
  by exact absurd ho (by decide)
private theorem exists_2805 (ho : Odd 2805) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2805) ∣ p + 1 ∧ p < 2805 * 2805 :=
  ⟨16829, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2806 (ho : Odd 2806) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2806) ∣ p + 1 ∧ p < 2806 * 2806 :=
  by exact absurd ho (by decide)
private theorem exists_2807 (ho : Odd 2807) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2807) ∣ p + 1 ∧ p < 2807 * 2807 :=
  ⟨28069, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2808 (ho : Odd 2808) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2808) ∣ p + 1 ∧ p < 2808 * 2808 :=
  by exact absurd ho (by decide)
private theorem exists_2809 (ho : Odd 2809) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2809) ∣ p + 1 ∧ p < 2809 * 2809 :=
  ⟨56179, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2810 (ho : Odd 2810) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2810) ∣ p + 1 ∧ p < 2810 * 2810 :=
  by exact absurd ho (by decide)
private theorem exists_2811 (ho : Odd 2811) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2811) ∣ p + 1 ∧ p < 2811 * 2811 :=
  ⟨11243, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2812 (ho : Odd 2812) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2812) ∣ p + 1 ∧ p < 2812 * 2812 :=
  by exact absurd ho (by decide)
private theorem exists_2813 (ho : Odd 2813) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2813) ∣ p + 1 ∧ p < 2813 * 2813 :=
  ⟨11251, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2814 (ho : Odd 2814) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2814) ∣ p + 1 ∧ p < 2814 * 2814 :=
  by exact absurd ho (by decide)
private theorem exists_2815 (ho : Odd 2815) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2815) ∣ p + 1 ∧ p < 2815 * 2815 :=
  ⟨16889, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2816 (ho : Odd 2816) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2816) ∣ p + 1 ∧ p < 2816 * 2816 :=
  by exact absurd ho (by decide)
private theorem exists_2817 (ho : Odd 2817) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2817) ∣ p + 1 ∧ p < 2817 * 2817 :=
  ⟨16901, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2818 (ho : Odd 2818) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2818) ∣ p + 1 ∧ p < 2818 * 2818 :=
  by exact absurd ho (by decide)
private theorem exists_2819 (ho : Odd 2819) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2819) ∣ p + 1 ∧ p < 2819 * 2819 :=
  ⟨33827, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2820 (ho : Odd 2820) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2820) ∣ p + 1 ∧ p < 2820 * 2820 :=
  by exact absurd ho (by decide)
private theorem exists_2821 (ho : Odd 2821) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2821) ∣ p + 1 ∧ p < 2821 * 2821 :=
  ⟨5641, (by norm_num), by norm_num, by norm_num⟩

private theorem block_2672_2696 (n : ℕ) (hlo : 2672 ≤ n) (hhi : n ≤ 2696) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2672 h0
  · exact exists_2673 h0
  · exact exists_2674 h0
  · exact exists_2675 h0
  · exact exists_2676 h0
  · exact exists_2677 h0
  · exact exists_2678 h0
  · exact exists_2679 h0
  · exact exists_2680 h0
  · exact exists_2681 h0
  · exact exists_2682 h0
  · exact exists_2683 h0
  · exact exists_2684 h0
  · exact exists_2685 h0
  · exact exists_2686 h0
  · exact exists_2687 h0
  · exact exists_2688 h0
  · exact exists_2689 h0
  · exact exists_2690 h0
  · exact exists_2691 h0
  · exact exists_2692 h0
  · exact exists_2693 h0
  · exact exists_2694 h0
  · exact exists_2695 h0
  · exact exists_2696 h0
private theorem block_2697_2721 (n : ℕ) (hlo : 2697 ≤ n) (hhi : n ≤ 2721) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2697 h0
  · exact exists_2698 h0
  · exact exists_2699 h0
  · exact exists_2700 h0
  · exact exists_2701 h0
  · exact exists_2702 h0
  · exact exists_2703 h0
  · exact exists_2704 h0
  · exact exists_2705 h0
  · exact exists_2706 h0
  · exact exists_2707 h0
  · exact exists_2708 h0
  · exact exists_2709 h0
  · exact exists_2710 h0
  · exact exists_2711 h0
  · exact exists_2712 h0
  · exact exists_2713 h0
  · exact exists_2714 h0
  · exact exists_2715 h0
  · exact exists_2716 h0
  · exact exists_2717 h0
  · exact exists_2718 h0
  · exact exists_2719 h0
  · exact exists_2720 h0
  · exact exists_2721 h0
private theorem block_2722_2746 (n : ℕ) (hlo : 2722 ≤ n) (hhi : n ≤ 2746) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2722 h0
  · exact exists_2723 h0
  · exact exists_2724 h0
  · exact exists_2725 h0
  · exact exists_2726 h0
  · exact exists_2727 h0
  · exact exists_2728 h0
  · exact exists_2729 h0
  · exact exists_2730 h0
  · exact exists_2731 h0
  · exact exists_2732 h0
  · exact exists_2733 h0
  · exact exists_2734 h0
  · exact exists_2735 h0
  · exact exists_2736 h0
  · exact exists_2737 h0
  · exact exists_2738 h0
  · exact exists_2739 h0
  · exact exists_2740 h0
  · exact exists_2741 h0
  · exact exists_2742 h0
  · exact exists_2743 h0
  · exact exists_2744 h0
  · exact exists_2745 h0
  · exact exists_2746 h0
private theorem block_2747_2771 (n : ℕ) (hlo : 2747 ≤ n) (hhi : n ≤ 2771) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2747 h0
  · exact exists_2748 h0
  · exact exists_2749 h0
  · exact exists_2750 h0
  · exact exists_2751 h0
  · exact exists_2752 h0
  · exact exists_2753 h0
  · exact exists_2754 h0
  · exact exists_2755 h0
  · exact exists_2756 h0
  · exact exists_2757 h0
  · exact exists_2758 h0
  · exact exists_2759 h0
  · exact exists_2760 h0
  · exact exists_2761 h0
  · exact exists_2762 h0
  · exact exists_2763 h0
  · exact exists_2764 h0
  · exact exists_2765 h0
  · exact exists_2766 h0
  · exact exists_2767 h0
  · exact exists_2768 h0
  · exact exists_2769 h0
  · exact exists_2770 h0
  · exact exists_2771 h0
private theorem block_2772_2796 (n : ℕ) (hlo : 2772 ≤ n) (hhi : n ≤ 2796) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2772 h0
  · exact exists_2773 h0
  · exact exists_2774 h0
  · exact exists_2775 h0
  · exact exists_2776 h0
  · exact exists_2777 h0
  · exact exists_2778 h0
  · exact exists_2779 h0
  · exact exists_2780 h0
  · exact exists_2781 h0
  · exact exists_2782 h0
  · exact exists_2783 h0
  · exact exists_2784 h0
  · exact exists_2785 h0
  · exact exists_2786 h0
  · exact exists_2787 h0
  · exact exists_2788 h0
  · exact exists_2789 h0
  · exact exists_2790 h0
  · exact exists_2791 h0
  · exact exists_2792 h0
  · exact exists_2793 h0
  · exact exists_2794 h0
  · exact exists_2795 h0
  · exact exists_2796 h0
private theorem block_2797_2821 (n : ℕ) (hlo : 2797 ≤ n) (hhi : n ≤ 2821) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2797 h0
  · exact exists_2798 h0
  · exact exists_2799 h0
  · exact exists_2800 h0
  · exact exists_2801 h0
  · exact exists_2802 h0
  · exact exists_2803 h0
  · exact exists_2804 h0
  · exact exists_2805 h0
  · exact exists_2806 h0
  · exact exists_2807 h0
  · exact exists_2808 h0
  · exact exists_2809 h0
  · exact exists_2810 h0
  · exact exists_2811 h0
  · exact exists_2812 h0
  · exact exists_2813 h0
  · exact exists_2814 h0
  · exact exists_2815 h0
  · exact exists_2816 h0
  · exact exists_2817 h0
  · exact exists_2818 h0
  · exact exists_2819 h0
  · exact exists_2820 h0
  · exact exists_2821 h0

private theorem of_range (n : ℕ) (hlo : 2672 ≤ n) (hN : n ≤ 2821) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  rcases Nat.lt_or_ge n 2697 with h2697 | h2697
  · exact block_2672_2696 n hlo (Nat.lt_succ_iff.mp h2697) h0
  rcases Nat.lt_or_ge n 2722 with h2722 | h2722
  · exact block_2697_2721 n h2697 (Nat.lt_succ_iff.mp h2722) h0
  rcases Nat.lt_or_ge n 2747 with h2747 | h2747
  · exact block_2722_2746 n h2722 (Nat.lt_succ_iff.mp h2747) h0
  rcases Nat.lt_or_ge n 2772 with h2772 | h2772
  · exact block_2747_2771 n h2747 (Nat.lt_succ_iff.mp h2772) h0
  rcases Nat.lt_or_ge n 2797 with h2797 | h2797
  · exact block_2772_2796 n h2772 (Nat.lt_succ_iff.mp h2797) h0
  exact block_2797_2821 n h2797 hN h0

def H1 : Prop := ∀ n : ℕ, 2671 < n → n ≤ 2821 → Odd n → ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

def H2 : Prop := ∀ n : ℕ, 2821 < n → Odd n → ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 2672 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2821
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
