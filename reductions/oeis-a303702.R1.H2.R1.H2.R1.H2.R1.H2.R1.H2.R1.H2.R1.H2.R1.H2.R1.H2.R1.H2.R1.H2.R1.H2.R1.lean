import OMAReductions.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a303702.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2671 (cases in [2522, 2671]). -/

namespace OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2522 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2522 :=
  ⟨5039, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2523 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2523 :=
  ⟨4801, 1, 5, by norm_num, by norm_num⟩
private theorem exists_2524 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2524 :=
  ⟨4801, 2, 5, by norm_num, by norm_num⟩
private theorem exists_2525 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2525 :=
  ⟨5039, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2526 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2526 :=
  ⟨5023, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2527 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2527 :=
  ⟨5051, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2528 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2528 :=
  ⟨5051, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2529 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2529 :=
  ⟨4813, 1, 5, by norm_num, by norm_num⟩
private theorem exists_2530 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2530 :=
  ⟨4813, 2, 5, by norm_num, by norm_num⟩
private theorem exists_2531 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2531 :=
  ⟨5059, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2532 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2532 :=
  ⟨5059, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2533 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2533 :=
  ⟨5059, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2534 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2534 :=
  ⟨5039, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2535 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2535 :=
  ⟨5059, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2536 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2536 :=
  ⟨5059, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2537 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2537 :=
  ⟨5039, 3, 3, by norm_num, by norm_num⟩
private theorem exists_2538 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2538 :=
  ⟨4993, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2539 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2539 :=
  ⟨4993, 2, 4, by norm_num, by norm_num⟩
private theorem exists_2540 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2540 :=
  ⟨5077, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2541 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2541 :=
  ⟨5077, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2542 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2542 :=
  ⟨5081, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2543 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2543 :=
  ⟨5081, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2544 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2544 :=
  ⟨5077, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2545 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2545 :=
  ⟨5087, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2546 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2546 :=
  ⟨5087, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2547 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2547 :=
  ⟨5011, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2548 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2548 :=
  ⟨5011, 2, 4, by norm_num, by norm_num⟩
private theorem exists_2549 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2549 :=
  ⟨5087, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2550 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2550 :=
  ⟨5087, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2551 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2551 :=
  ⟨5099, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2552 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2552 :=
  ⟨5101, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2553 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2553 :=
  ⟨5101, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2554 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2554 :=
  ⟨5101, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2555 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2555 :=
  ⟨5107, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2556 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2556 :=
  ⟨5107, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2557 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2557 :=
  ⟨5107, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2558 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2558 :=
  ⟨5113, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2559 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2559 :=
  ⟨5113, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2560 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2560 :=
  ⟨5113, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2561 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2561 :=
  ⟨5119, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2562 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2562 :=
  ⟨5119, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2563 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2563 :=
  ⟨5119, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2564 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2564 :=
  ⟨5099, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2565 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2565 :=
  ⟨5119, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2566 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2566 :=
  ⟨5119, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2567 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2567 :=
  ⟨5051, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2568 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2568 :=
  ⟨5107, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2569 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2569 :=
  ⟨5107, 2, 3, by norm_num, by norm_num⟩
private theorem exists_2570 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2570 :=
  ⟨4409, 1, 6, by norm_num, by norm_num⟩
private theorem exists_2571 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2571 :=
  ⟨5113, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2572 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2572 :=
  ⟨5113, 2, 3, by norm_num, by norm_num⟩
private theorem exists_2573 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2573 :=
  ⟨2957, 1, 7, by norm_num, by norm_num⟩
private theorem exists_2574 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2574 :=
  ⟨5119, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2575 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2575 :=
  ⟨5147, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2576 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2576 :=
  ⟨5147, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2577 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2577 :=
  ⟨4909, 1, 5, by norm_num, by norm_num⟩
private theorem exists_2578 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2578 :=
  ⟨5153, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2579 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2579 :=
  ⟨5153, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2580 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2580 :=
  ⟨5077, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2581 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2581 :=
  ⟨5077, 2, 4, by norm_num, by norm_num⟩
private theorem exists_2582 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2582 :=
  ⟨5153, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2583 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2583 :=
  ⟨5153, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2584 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2584 :=
  ⟨4909, 4, 5, by norm_num, by norm_num⟩
private theorem exists_2585 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2585 :=
  ⟨5167, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2586 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2586 :=
  ⟨5167, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2587 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2587 :=
  ⟨5171, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2588 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2588 :=
  ⟨5171, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2589 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2589 :=
  ⟨5167, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2590 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2590 :=
  ⟨5167, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2591 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2591 :=
  ⟨5179, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2592 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2592 :=
  ⟨5179, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2593 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2593 :=
  ⟨5179, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2594 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2594 :=
  ⟨4943, 1, 5, by norm_num, by norm_num⟩
private theorem exists_2595 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2595 :=
  ⟨5179, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2596 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2596 :=
  ⟨5189, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2597 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2597 :=
  ⟨5189, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2598 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2598 :=
  ⟨5167, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2599 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2599 :=
  ⟨5167, 2, 3, by norm_num, by norm_num⟩
private theorem exists_2600 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2600 :=
  ⟨5197, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2601 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2601 :=
  ⟨5197, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2602 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2602 :=
  ⟨5197, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2603 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2603 :=
  ⟨5197, 3, 0, by norm_num, by norm_num⟩
private theorem exists_2604 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2604 :=
  ⟨5197, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2605 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2605 :=
  ⟨5197, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2606 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2606 :=
  ⟨5209, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2607 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2607 :=
  ⟨5209, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2608 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2608 :=
  ⟨5209, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2609 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2609 :=
  ⟨5189, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2610 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2610 :=
  ⟨5209, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2611 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2611 :=
  ⟨5209, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2612 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2612 :=
  ⟨4493, 1, 6, by norm_num, by norm_num⟩
private theorem exists_2613 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2613 :=
  ⟨5197, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2614 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2614 :=
  ⟨5197, 2, 3, by norm_num, by norm_num⟩
private theorem exists_2615 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2615 :=
  ⟨5227, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2616 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2616 :=
  ⟨5227, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2617 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2617 :=
  ⟨5231, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2618 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2618 :=
  ⟨5233, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2619 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2619 :=
  ⟨5233, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2620 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2620 :=
  ⟨5237, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2621 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2621 :=
  ⟨5237, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2622 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2622 :=
  ⟨5233, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2623 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2623 :=
  ⟨5233, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2624 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2624 :=
  ⟨5237, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2625 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2625 :=
  ⟨5167, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2626 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2626 :=
  ⟨5167, 2, 4, by norm_num, by norm_num⟩
private theorem exists_2627 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2627 :=
  ⟨5171, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2628 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2628 :=
  ⟨5227, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2629 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2629 :=
  ⟨5227, 2, 3, by norm_num, by norm_num⟩
private theorem exists_2630 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2630 :=
  ⟨5231, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2631 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2631 :=
  ⟨5233, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2632 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2632 :=
  ⟨5261, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2633 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2633 :=
  ⟨5261, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2634 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2634 :=
  ⟨5023, 1, 5, by norm_num, by norm_num⟩
private theorem exists_2635 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2635 :=
  ⟨5023, 2, 5, by norm_num, by norm_num⟩
private theorem exists_2636 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2636 :=
  ⟨5261, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2637 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2637 :=
  ⟨5261, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2638 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2638 :=
  ⟨5273, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2639 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2639 :=
  ⟨5273, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2640 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2640 :=
  ⟨5197, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2641 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2641 :=
  ⟨5279, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2642 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2642 :=
  ⟨5281, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2643 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2643 :=
  ⟨5281, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2644 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2644 :=
  ⟨5281, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2645 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2645 :=
  ⟨5279, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2646 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2646 :=
  ⟨5281, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2647 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2647 :=
  ⟨5281, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2648 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2648 :=
  ⟨5051, 1, 5, by norm_num, by norm_num⟩
private theorem exists_2649 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2649 :=
  ⟨4567, 1, 6, by norm_num, by norm_num⟩
private theorem exists_2650 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2650 :=
  ⟨5297, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2651 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2651 :=
  ⟨5297, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2652 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2652 :=
  ⟨5059, 1, 5, by norm_num, by norm_num⟩
private theorem exists_2653 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2653 :=
  ⟨5303, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2654 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2654 :=
  ⟨5303, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2655 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2655 :=
  ⟨5281, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2656 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2656 :=
  ⟨5309, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2657 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2657 :=
  ⟨5309, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2658 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2658 :=
  ⟨5233, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2659 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2659 :=
  ⟨5233, 2, 4, by norm_num, by norm_num⟩
private theorem exists_2660 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2660 :=
  ⟨5309, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2661 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2661 :=
  ⟨5077, 1, 5, by norm_num, by norm_num⟩
private theorem exists_2662 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2662 :=
  ⟨5077, 2, 5, by norm_num, by norm_num⟩
private theorem exists_2663 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2663 :=
  ⟨5323, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2664 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2664 :=
  ⟨5323, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2665 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2665 :=
  ⟨5323, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2666 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2666 :=
  ⟨5303, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2667 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2667 :=
  ⟨5323, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2668 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2668 :=
  ⟨5333, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2669 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2669 :=
  ⟨5333, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2670 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2670 :=
  ⟨5333, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2671 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2671 :=
  ⟨5333, 3, 0, by norm_num, by norm_num⟩

private theorem block_2522_2546 (n : ℕ) (hlo : 2522 ≤ n) (hhi : n ≤ 2546) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_2522
  · exact exists_2523
  · exact exists_2524
  · exact exists_2525
  · exact exists_2526
  · exact exists_2527
  · exact exists_2528
  · exact exists_2529
  · exact exists_2530
  · exact exists_2531
  · exact exists_2532
  · exact exists_2533
  · exact exists_2534
  · exact exists_2535
  · exact exists_2536
  · exact exists_2537
  · exact exists_2538
  · exact exists_2539
  · exact exists_2540
  · exact exists_2541
  · exact exists_2542
  · exact exists_2543
  · exact exists_2544
  · exact exists_2545
  · exact exists_2546
private theorem block_2547_2571 (n : ℕ) (hlo : 2547 ≤ n) (hhi : n ≤ 2571) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_2547
  · exact exists_2548
  · exact exists_2549
  · exact exists_2550
  · exact exists_2551
  · exact exists_2552
  · exact exists_2553
  · exact exists_2554
  · exact exists_2555
  · exact exists_2556
  · exact exists_2557
  · exact exists_2558
  · exact exists_2559
  · exact exists_2560
  · exact exists_2561
  · exact exists_2562
  · exact exists_2563
  · exact exists_2564
  · exact exists_2565
  · exact exists_2566
  · exact exists_2567
  · exact exists_2568
  · exact exists_2569
  · exact exists_2570
  · exact exists_2571
private theorem block_2572_2596 (n : ℕ) (hlo : 2572 ≤ n) (hhi : n ≤ 2596) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_2572
  · exact exists_2573
  · exact exists_2574
  · exact exists_2575
  · exact exists_2576
  · exact exists_2577
  · exact exists_2578
  · exact exists_2579
  · exact exists_2580
  · exact exists_2581
  · exact exists_2582
  · exact exists_2583
  · exact exists_2584
  · exact exists_2585
  · exact exists_2586
  · exact exists_2587
  · exact exists_2588
  · exact exists_2589
  · exact exists_2590
  · exact exists_2591
  · exact exists_2592
  · exact exists_2593
  · exact exists_2594
  · exact exists_2595
  · exact exists_2596
private theorem block_2597_2621 (n : ℕ) (hlo : 2597 ≤ n) (hhi : n ≤ 2621) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_2597
  · exact exists_2598
  · exact exists_2599
  · exact exists_2600
  · exact exists_2601
  · exact exists_2602
  · exact exists_2603
  · exact exists_2604
  · exact exists_2605
  · exact exists_2606
  · exact exists_2607
  · exact exists_2608
  · exact exists_2609
  · exact exists_2610
  · exact exists_2611
  · exact exists_2612
  · exact exists_2613
  · exact exists_2614
  · exact exists_2615
  · exact exists_2616
  · exact exists_2617
  · exact exists_2618
  · exact exists_2619
  · exact exists_2620
  · exact exists_2621
private theorem block_2622_2646 (n : ℕ) (hlo : 2622 ≤ n) (hhi : n ≤ 2646) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_2622
  · exact exists_2623
  · exact exists_2624
  · exact exists_2625
  · exact exists_2626
  · exact exists_2627
  · exact exists_2628
  · exact exists_2629
  · exact exists_2630
  · exact exists_2631
  · exact exists_2632
  · exact exists_2633
  · exact exists_2634
  · exact exists_2635
  · exact exists_2636
  · exact exists_2637
  · exact exists_2638
  · exact exists_2639
  · exact exists_2640
  · exact exists_2641
  · exact exists_2642
  · exact exists_2643
  · exact exists_2644
  · exact exists_2645
  · exact exists_2646
private theorem block_2647_2671 (n : ℕ) (hlo : 2647 ≤ n) (hhi : n ≤ 2671) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_2647
  · exact exists_2648
  · exact exists_2649
  · exact exists_2650
  · exact exists_2651
  · exact exists_2652
  · exact exists_2653
  · exact exists_2654
  · exact exists_2655
  · exact exists_2656
  · exact exists_2657
  · exact exists_2658
  · exact exists_2659
  · exact exists_2660
  · exact exists_2661
  · exact exists_2662
  · exact exists_2663
  · exact exists_2664
  · exact exists_2665
  · exact exists_2666
  · exact exists_2667
  · exact exists_2668
  · exact exists_2669
  · exact exists_2670
  · exact exists_2671

private theorem of_range (n : ℕ) (hlo : 2522 ≤ n) (hN : n ≤ 2671) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  rcases Nat.lt_or_ge n 2547 with h2547 | h2547
  · exact block_2522_2546 n hlo (Nat.lt_succ_iff.mp h2547) h0
  rcases Nat.lt_or_ge n 2572 with h2572 | h2572
  · exact block_2547_2571 n h2547 (Nat.lt_succ_iff.mp h2572) h0
  rcases Nat.lt_or_ge n 2597 with h2597 | h2597
  · exact block_2572_2596 n h2572 (Nat.lt_succ_iff.mp h2597) h0
  rcases Nat.lt_or_ge n 2622 with h2622 | h2622
  · exact block_2597_2621 n h2597 (Nat.lt_succ_iff.mp h2622) h0
  rcases Nat.lt_or_ge n 2647 with h2647 | h2647
  · exact block_2622_2646 n h2622 (Nat.lt_succ_iff.mp h2647) h0
  exact block_2647_2671 n h2647 hN h0

def H1 : Prop := ∀ n : ℕ, 2521 < n → n ≤ 2671 → 1 < n → ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n

def H2 : Prop := ∀ n : ℕ, 2671 < n → 1 < n → ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 2522 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2671
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
