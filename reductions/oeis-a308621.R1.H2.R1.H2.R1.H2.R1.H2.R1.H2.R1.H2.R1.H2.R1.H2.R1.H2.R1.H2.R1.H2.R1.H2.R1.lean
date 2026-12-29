import OMAReductions.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a308621.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2670 (cases in [2521, 2670]). -/

namespace OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2521 : ∃ a b c d : ℕ, 2521 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 69, 0, 0, by norm_num⟩
private theorem exists_2522 : ∃ a b c d : ℕ, 2522 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 70, 0, 0, by norm_num⟩
private theorem exists_2523 : ∃ a b c d : ℕ, 2523 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 70, 1, 0, by norm_num⟩
private theorem exists_2524 : ∃ a b c d : ℕ, 2524 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 65, 0, 0, by norm_num⟩
private theorem exists_2525 : ∃ a b c d : ℕ, 2525 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 65, 1, 0, by norm_num⟩
private theorem exists_2526 : ∃ a b c d : ℕ, 2526 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 67, 7, 0, by norm_num⟩
private theorem exists_2527 : ∃ a b c d : ℕ, 2527 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 65, 2, 0, by norm_num⟩
private theorem exists_2528 : ∃ a b c d : ℕ, 2528 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 69, 3, 0, by norm_num⟩
private theorem exists_2529 : ∃ a b c d : ℕ, 2529 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 70, 3, 0, by norm_num⟩
private theorem exists_2530 : ∃ a b c d : ℕ, 2530 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 62, 4, 0, by norm_num⟩
private theorem exists_2531 : ∃ a b c d : ℕ, 2531 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 70, 0, 0, by norm_num⟩
private theorem exists_2532 : ∃ a b c d : ℕ, 2532 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 67, 0, 0, by norm_num⟩
private theorem exists_2533 : ∃ a b c d : ℕ, 2533 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 67, 1, 0, by norm_num⟩
private theorem exists_2534 : ∃ a b c d : ℕ, 2534 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 60, 0, 0, by norm_num⟩
private theorem exists_2535 : ∃ a b c d : ℕ, 2535 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 60, 1, 0, by norm_num⟩
private theorem exists_2536 : ∃ a b c d : ℕ, 2536 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 69, 0, 0, by norm_num⟩
private theorem exists_2537 : ∃ a b c d : ℕ, 2537 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 68, 0, 0, by norm_num⟩
private theorem exists_2538 : ∃ a b c d : ℕ, 2538 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 68, 1, 0, by norm_num⟩
private theorem exists_2539 : ∃ a b c d : ℕ, 2539 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 69, 2, 0, by norm_num⟩
private theorem exists_2540 : ∃ a b c d : ℕ, 2540 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 68, 2, 0, by norm_num⟩
private theorem exists_2541 : ∃ a b c d : ℕ, 2541 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 70, 0, 0, by norm_num⟩
private theorem exists_2542 : ∃ a b c d : ℕ, 2542 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 70, 1, 0, by norm_num⟩
private theorem exists_2543 : ∃ a b c d : ℕ, 2543 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨43, 56, 0, 0, by norm_num⟩
private theorem exists_2544 : ∃ a b c d : ℕ, 2544 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨43, 56, 1, 0, by norm_num⟩
private theorem exists_2545 : ∃ a b c d : ℕ, 2545 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 63, 0, 0, by norm_num⟩
private theorem exists_2546 : ∃ a b c d : ℕ, 2546 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨30, 64, 0, 0, by norm_num⟩
private theorem exists_2547 : ∃ a b c d : ℕ, 2547 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨30, 64, 1, 0, by norm_num⟩
private theorem exists_2548 : ∃ a b c d : ℕ, 2548 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 63, 2, 0, by norm_num⟩
private theorem exists_2549 : ∃ a b c d : ℕ, 2549 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨34, 62, 0, 0, by norm_num⟩
private theorem exists_2550 : ∃ a b c d : ℕ, 2550 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨34, 62, 1, 0, by norm_num⟩
private theorem exists_2551 : ∃ a b c d : ℕ, 2551 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨39, 59, 0, 0, by norm_num⟩
private theorem exists_2552 : ∃ a b c d : ℕ, 2552 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 70, 0, 0, by norm_num⟩
private theorem exists_2553 : ∃ a b c d : ℕ, 2553 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 70, 1, 0, by norm_num⟩
private theorem exists_2554 : ∃ a b c d : ℕ, 2554 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨39, 59, 2, 0, by norm_num⟩
private theorem exists_2555 : ∃ a b c d : ℕ, 2555 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 67, 0, 0, by norm_num⟩
private theorem exists_2556 : ∃ a b c d : ℕ, 2556 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 67, 1, 0, by norm_num⟩
private theorem exists_2557 : ∃ a b c d : ℕ, 2557 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 71, 0, 0, by norm_num⟩
private theorem exists_2558 : ∃ a b c d : ℕ, 2558 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 71, 0, 0, by norm_num⟩
private theorem exists_2559 : ∃ a b c d : ℕ, 2559 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 71, 1, 0, by norm_num⟩
private theorem exists_2560 : ∃ a b c d : ℕ, 2560 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 71, 0, 0, by norm_num⟩
private theorem exists_2561 : ∃ a b c d : ℕ, 2561 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 71, 1, 0, by norm_num⟩
private theorem exists_2562 : ∃ a b c d : ℕ, 2562 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 67, 3, 0, by norm_num⟩
private theorem exists_2563 : ∃ a b c d : ℕ, 2563 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 71, 0, 0, by norm_num⟩
private theorem exists_2564 : ∃ a b c d : ℕ, 2564 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 70, 0, 0, by norm_num⟩
private theorem exists_2565 : ∃ a b c d : ℕ, 2565 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 70, 1, 0, by norm_num⟩
private theorem exists_2566 : ∃ a b c d : ℕ, 2566 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 71, 2, 0, by norm_num⟩
private theorem exists_2567 : ∃ a b c d : ℕ, 2567 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 71, 0, 0, by norm_num⟩
private theorem exists_2568 : ∃ a b c d : ℕ, 2568 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 71, 1, 0, by norm_num⟩
private theorem exists_2569 : ∃ a b c d : ℕ, 2569 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 69, 0, 0, by norm_num⟩
private theorem exists_2570 : ∃ a b c d : ℕ, 2570 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 69, 1, 0, by norm_num⟩
private theorem exists_2571 : ∃ a b c d : ℕ, 2571 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 70, 3, 0, by norm_num⟩
private theorem exists_2572 : ∃ a b c d : ℕ, 2572 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 71, 0, 0, by norm_num⟩
private theorem exists_2573 : ∃ a b c d : ℕ, 2573 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨41, 58, 0, 0, by norm_num⟩
private theorem exists_2574 : ∃ a b c d : ℕ, 2574 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨41, 58, 1, 0, by norm_num⟩
private theorem exists_2575 : ∃ a b c d : ℕ, 2575 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 71, 2, 0, by norm_num⟩
private theorem exists_2576 : ∃ a b c d : ℕ, 2576 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨45, 55, 0, 0, by norm_num⟩
private theorem exists_2577 : ∃ a b c d : ℕ, 2577 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 70, 0, 0, by norm_num⟩
private theorem exists_2578 : ∃ a b c d : ℕ, 2578 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 71, 0, 0, by norm_num⟩
private theorem exists_2579 : ∃ a b c d : ℕ, 2579 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 67, 0, 0, by norm_num⟩
private theorem exists_2580 : ∃ a b c d : ℕ, 2580 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 67, 1, 0, by norm_num⟩
private theorem exists_2581 : ∃ a b c d : ℕ, 2581 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 65, 0, 0, by norm_num⟩
private theorem exists_2582 : ∃ a b c d : ℕ, 2582 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 65, 1, 0, by norm_num⟩
private theorem exists_2583 : ∃ a b c d : ℕ, 2583 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨45, 55, 3, 0, by norm_num⟩
private theorem exists_2584 : ∃ a b c d : ℕ, 2584 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨35, 62, 0, 0, by norm_num⟩
private theorem exists_2585 : ∃ a b c d : ℕ, 2585 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 71, 0, 0, by norm_num⟩
private theorem exists_2586 : ∃ a b c d : ℕ, 2586 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 71, 1, 0, by norm_num⟩
private theorem exists_2587 : ∃ a b c d : ℕ, 2587 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 69, 0, 0, by norm_num⟩
private theorem exists_2588 : ∃ a b c d : ℕ, 2588 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 69, 1, 0, by norm_num⟩
private theorem exists_2589 : ∃ a b c d : ℕ, 2589 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 71, 5, 0, by norm_num⟩
private theorem exists_2590 : ∃ a b c d : ℕ, 2590 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 66, 0, 0, by norm_num⟩
private theorem exists_2591 : ∃ a b c d : ℕ, 2591 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 70, 0, 0, by norm_num⟩
private theorem exists_2592 : ∃ a b c d : ℕ, 2592 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 70, 1, 0, by norm_num⟩
private theorem exists_2593 : ∃ a b c d : ℕ, 2593 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 71, 0, 0, by norm_num⟩
private theorem exists_2594 : ∃ a b c d : ℕ, 2594 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 71, 1, 0, by norm_num⟩
private theorem exists_2595 : ∃ a b c d : ℕ, 2595 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 61, 0, 0, by norm_num⟩
private theorem exists_2596 : ∃ a b c d : ℕ, 2596 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 61, 1, 0, by norm_num⟩
private theorem exists_2597 : ∃ a b c d : ℕ, 2597 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 66, 3, 0, by norm_num⟩
private theorem exists_2598 : ∃ a b c d : ℕ, 2598 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 61, 2, 0, by norm_num⟩
private theorem exists_2599 : ∃ a b c d : ℕ, 2599 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨35, 62, 4, 0, by norm_num⟩
private theorem exists_2600 : ∃ a b c d : ℕ, 2600 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 68, 0, 0, by norm_num⟩
private theorem exists_2601 : ∃ a b c d : ℕ, 2601 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 68, 1, 0, by norm_num⟩
private theorem exists_2602 : ∃ a b c d : ℕ, 2602 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 71, 0, 0, by norm_num⟩
private theorem exists_2603 : ∃ a b c d : ℕ, 2603 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 71, 1, 0, by norm_num⟩
private theorem exists_2604 : ∃ a b c d : ℕ, 2604 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 67, 0, 0, by norm_num⟩
private theorem exists_2605 : ∃ a b c d : ℕ, 2605 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 67, 1, 0, by norm_num⟩
private theorem exists_2606 : ∃ a b c d : ℕ, 2606 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 70, 0, 0, by norm_num⟩
private theorem exists_2607 : ∃ a b c d : ℕ, 2607 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 70, 1, 0, by norm_num⟩
private theorem exists_2608 : ∃ a b c d : ℕ, 2608 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨48, 53, 0, 0, by norm_num⟩
private theorem exists_2609 : ∃ a b c d : ℕ, 2609 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 64, 0, 0, by norm_num⟩
private theorem exists_2610 : ∃ a b c d : ℕ, 2610 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 64, 1, 0, by norm_num⟩
private theorem exists_2611 : ∃ a b c d : ℕ, 2611 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨30, 65, 0, 0, by norm_num⟩
private theorem exists_2612 : ∃ a b c d : ℕ, 2612 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 71, 0, 0, by norm_num⟩
private theorem exists_2613 : ∃ a b c d : ℕ, 2613 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 71, 1, 0, by norm_num⟩
private theorem exists_2614 : ∃ a b c d : ℕ, 2614 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨47, 54, 0, 0, by norm_num⟩
private theorem exists_2615 : ∃ a b c d : ℕ, 2615 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨42, 58, 0, 0, by norm_num⟩
private theorem exists_2616 : ∃ a b c d : ℕ, 2616 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨42, 58, 1, 0, by norm_num⟩
private theorem exists_2617 : ∃ a b c d : ℕ, 2617 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨47, 54, 2, 0, by norm_num⟩
private theorem exists_2618 : ∃ a b c d : ℕ, 2618 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 66, 0, 0, by norm_num⟩
private theorem exists_2619 : ∃ a b c d : ℕ, 2619 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 66, 1, 0, by norm_num⟩
private theorem exists_2620 : ∃ a b c d : ℕ, 2620 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨36, 62, 0, 0, by norm_num⟩
private theorem exists_2621 : ∃ a b c d : ℕ, 2621 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨36, 62, 1, 0, by norm_num⟩
private theorem exists_2622 : ∃ a b c d : ℕ, 2622 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 70, 0, 0, by norm_num⟩
private theorem exists_2623 : ∃ a b c d : ℕ, 2623 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 71, 0, 0, by norm_num⟩
private theorem exists_2624 : ∃ a b c d : ℕ, 2624 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 71, 1, 0, by norm_num⟩
private theorem exists_2625 : ∃ a b c d : ℕ, 2625 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 70, 2, 0, by norm_num⟩
private theorem exists_2626 : ∃ a b c d : ℕ, 2626 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 69, 0, 0, by norm_num⟩
private theorem exists_2627 : ∃ a b c d : ℕ, 2627 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 69, 1, 0, by norm_num⟩
private theorem exists_2628 : ∃ a b c d : ℕ, 2628 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 70, 7, 0, by norm_num⟩
private theorem exists_2629 : ∃ a b c d : ℕ, 2629 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 72, 0, 0, by norm_num⟩
private theorem exists_2630 : ∃ a b c d : ℕ, 2630 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 72, 0, 0, by norm_num⟩
private theorem exists_2631 : ∃ a b c d : ℕ, 2631 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 72, 1, 0, by norm_num⟩
private theorem exists_2632 : ∃ a b c d : ℕ, 2632 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 72, 0, 0, by norm_num⟩
private theorem exists_2633 : ∃ a b c d : ℕ, 2633 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨38, 61, 0, 0, by norm_num⟩
private theorem exists_2634 : ∃ a b c d : ℕ, 2634 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨38, 61, 1, 0, by norm_num⟩
private theorem exists_2635 : ∃ a b c d : ℕ, 2635 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 72, 0, 0, by norm_num⟩
private theorem exists_2636 : ∃ a b c d : ℕ, 2636 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 72, 1, 0, by norm_num⟩
private theorem exists_2637 : ∃ a b c d : ℕ, 2637 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 72, 3, 0, by norm_num⟩
private theorem exists_2638 : ∃ a b c d : ℕ, 2638 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 72, 2, 0, by norm_num⟩
private theorem exists_2639 : ∃ a b c d : ℕ, 2639 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 72, 0, 0, by norm_num⟩
private theorem exists_2640 : ∃ a b c d : ℕ, 2640 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 72, 1, 0, by norm_num⟩
private theorem exists_2641 : ∃ a b c d : ℕ, 2641 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 69, 4, 0, by norm_num⟩
private theorem exists_2642 : ∃ a b c d : ℕ, 2642 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 65, 0, 0, by norm_num⟩
private theorem exists_2643 : ∃ a b c d : ℕ, 2643 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 65, 1, 0, by norm_num⟩
private theorem exists_2644 : ∃ a b c d : ℕ, 2644 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 72, 0, 0, by norm_num⟩
private theorem exists_2645 : ∃ a b c d : ℕ, 2645 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 72, 1, 0, by norm_num⟩
private theorem exists_2646 : ∃ a b c d : ℕ, 2646 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 72, 3, 0, by norm_num⟩
private theorem exists_2647 : ∃ a b c d : ℕ, 2647 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 69, 0, 0, by norm_num⟩
private theorem exists_2648 : ∃ a b c d : ℕ, 2648 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 71, 0, 0, by norm_num⟩
private theorem exists_2649 : ∃ a b c d : ℕ, 2649 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 71, 1, 0, by norm_num⟩
private theorem exists_2650 : ∃ a b c d : ℕ, 2650 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 72, 0, 0, by norm_num⟩
private theorem exists_2651 : ∃ a b c d : ℕ, 2651 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨40, 60, 0, 0, by norm_num⟩
private theorem exists_2652 : ∃ a b c d : ℕ, 2652 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨40, 60, 1, 0, by norm_num⟩
private theorem exists_2653 : ∃ a b c d : ℕ, 2653 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨51, 51, 0, 0, by norm_num⟩
private theorem exists_2654 : ∃ a b c d : ℕ, 2654 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨50, 52, 0, 0, by norm_num⟩
private theorem exists_2655 : ∃ a b c d : ℕ, 2655 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨50, 52, 1, 0, by norm_num⟩
private theorem exists_2656 : ∃ a b c d : ℕ, 2656 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨51, 51, 2, 0, by norm_num⟩
private theorem exists_2657 : ∃ a b c d : ℕ, 2657 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 72, 0, 0, by norm_num⟩
private theorem exists_2658 : ∃ a b c d : ℕ, 2658 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨43, 58, 0, 0, by norm_num⟩
private theorem exists_2659 : ∃ a b c d : ℕ, 2659 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨43, 58, 1, 0, by norm_num⟩
private theorem exists_2660 : ∃ a b c d : ℕ, 2660 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 72, 2, 0, by norm_num⟩
private theorem exists_2661 : ∃ a b c d : ℕ, 2661 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨43, 58, 2, 0, by norm_num⟩
private theorem exists_2662 : ∃ a b c d : ℕ, 2662 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 71, 0, 0, by norm_num⟩
private theorem exists_2663 : ∃ a b c d : ℕ, 2663 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 71, 1, 0, by norm_num⟩
private theorem exists_2664 : ∃ a b c d : ℕ, 2664 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 72, 3, 0, by norm_num⟩
private theorem exists_2665 : ∃ a b c d : ℕ, 2665 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 72, 0, 0, by norm_num⟩
private theorem exists_2666 : ∃ a b c d : ℕ, 2666 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 72, 1, 0, by norm_num⟩
private theorem exists_2667 : ∃ a b c d : ℕ, 2667 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 67, 6, 0, by norm_num⟩
private theorem exists_2668 : ∃ a b c d : ℕ, 2668 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 72, 2, 0, by norm_num⟩
private theorem exists_2669 : ∃ a b c d : ℕ, 2669 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 69, 0, 0, by norm_num⟩
private theorem exists_2670 : ∃ a b c d : ℕ, 2670 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 69, 1, 0, by norm_num⟩

private theorem block_2521_2545 (n : ℕ) (hlo : 2521 ≤ n) (hhi : n ≤ 2545) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_2521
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
private theorem block_2546_2570 (n : ℕ) (hlo : 2546 ≤ n) (hhi : n ≤ 2570) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_2546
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
private theorem block_2571_2595 (n : ℕ) (hlo : 2571 ≤ n) (hhi : n ≤ 2595) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_2571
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
private theorem block_2596_2620 (n : ℕ) (hlo : 2596 ≤ n) (hhi : n ≤ 2620) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_2596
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
private theorem block_2621_2645 (n : ℕ) (hlo : 2621 ≤ n) (hhi : n ≤ 2645) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_2621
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
private theorem block_2646_2670 (n : ℕ) (hlo : 2646 ≤ n) (hhi : n ≤ 2670) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_2646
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

private theorem of_range (n : ℕ) (hlo : 2521 ≤ n) (hN : n ≤ 2670) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  rcases Nat.lt_or_ge n 2546 with h2546 | h2546
  · exact block_2521_2545 n hlo (Nat.lt_succ_iff.mp h2546)
  rcases Nat.lt_or_ge n 2571 with h2571 | h2571
  · exact block_2546_2570 n h2546 (Nat.lt_succ_iff.mp h2571)
  rcases Nat.lt_or_ge n 2596 with h2596 | h2596
  · exact block_2571_2595 n h2571 (Nat.lt_succ_iff.mp h2596)
  rcases Nat.lt_or_ge n 2621 with h2621 | h2621
  · exact block_2596_2620 n h2596 (Nat.lt_succ_iff.mp h2621)
  rcases Nat.lt_or_ge n 2646 with h2646 | h2646
  · exact block_2621_2645 n h2621 (Nat.lt_succ_iff.mp h2646)
  exact block_2646_2670 n h2646 hN

def H1 : Prop := ∀ n : ℕ, 2520 < n → n ≤ 2670 → ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d)

def H2 : Prop := ∀ n : ℕ, 2670 < n → ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 2521 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2670
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
