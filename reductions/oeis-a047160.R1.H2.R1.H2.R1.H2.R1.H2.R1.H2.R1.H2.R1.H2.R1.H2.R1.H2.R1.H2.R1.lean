import OMAReductions.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a047160.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 4700 (cases in [4551, 4700]). -/

namespace OMA.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_4551 : ∃ m : ℕ, m ≤ 4551 ∧ (4551 - m).Prime ∧ (4551 + m).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4552 : ∃ m : ℕ, m ≤ 4552 ∧ (4552 - m).Prime ∧ (4552 + m).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4553 : ∃ m : ℕ, m ≤ 4553 ∧ (4553 - m).Prime ∧ (4553 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4554 : ∃ m : ℕ, m ≤ 4554 ∧ (4554 - m).Prime ∧ (4554 + m).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4555 : ∃ m : ℕ, m ≤ 4555 ∧ (4555 - m).Prime ∧ (4555 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4556 : ∃ m : ℕ, m ≤ 4556 ∧ (4556 - m).Prime ∧ (4556 + m).Prime :=
  ⟨93, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4557 : ∃ m : ℕ, m ≤ 4557 ∧ (4557 - m).Prime ∧ (4557 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4558 : ∃ m : ℕ, m ≤ 4558 ∧ (4558 - m).Prime ∧ (4558 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4559 : ∃ m : ℕ, m ≤ 4559 ∧ (4559 - m).Prime ∧ (4559 + m).Prime :=
  ⟨78, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4560 : ∃ m : ℕ, m ≤ 4560 ∧ (4560 - m).Prime ∧ (4560 + m).Prime :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4561 : ∃ m : ℕ, m ≤ 4561 ∧ (4561 - m).Prime ∧ (4561 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4562 : ∃ m : ℕ, m ≤ 4562 ∧ (4562 - m).Prime ∧ (4562 + m).Prime :=
  ⟨81, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4563 : ∃ m : ℕ, m ≤ 4563 ∧ (4563 - m).Prime ∧ (4563 + m).Prime :=
  ⟨40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4564 : ∃ m : ℕ, m ≤ 4564 ∧ (4564 - m).Prime ∧ (4564 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4565 : ∃ m : ℕ, m ≤ 4565 ∧ (4565 - m).Prime ∧ (4565 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4566 : ∃ m : ℕ, m ≤ 4566 ∧ (4566 - m).Prime ∧ (4566 + m).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4567 : ∃ m : ℕ, m ≤ 4567 ∧ (4567 - m).Prime ∧ (4567 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4568 : ∃ m : ℕ, m ≤ 4568 ∧ (4568 - m).Prime ∧ (4568 + m).Prime :=
  ⟨75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4569 : ∃ m : ℕ, m ≤ 4569 ∧ (4569 - m).Prime ∧ (4569 + m).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4570 : ∃ m : ℕ, m ≤ 4570 ∧ (4570 - m).Prime ∧ (4570 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4571 : ∃ m : ℕ, m ≤ 4571 ∧ (4571 - m).Prime ∧ (4571 + m).Prime :=
  ⟨78, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4572 : ∃ m : ℕ, m ≤ 4572 ∧ (4572 - m).Prime ∧ (4572 + m).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4573 : ∃ m : ℕ, m ≤ 4573 ∧ (4573 - m).Prime ∧ (4573 + m).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4574 : ∃ m : ℕ, m ≤ 4574 ∧ (4574 - m).Prime ∧ (4574 + m).Prime :=
  ⟨117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4575 : ∃ m : ℕ, m ≤ 4575 ∧ (4575 - m).Prime ∧ (4575 + m).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4576 : ∃ m : ℕ, m ≤ 4576 ∧ (4576 - m).Prime ∧ (4576 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4577 : ∃ m : ℕ, m ≤ 4577 ∧ (4577 - m).Prime ∧ (4577 + m).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4578 : ∃ m : ℕ, m ≤ 4578 ∧ (4578 - m).Prime ∧ (4578 + m).Prime :=
  ⟨59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4579 : ∃ m : ℕ, m ≤ 4579 ∧ (4579 - m).Prime ∧ (4579 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4580 : ∃ m : ℕ, m ≤ 4580 ∧ (4580 - m).Prime ∧ (4580 + m).Prime :=
  ⟨57, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4581 : ∃ m : ℕ, m ≤ 4581 ∧ (4581 - m).Prime ∧ (4581 + m).Prime :=
  ⟨58, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4582 : ∃ m : ℕ, m ≤ 4582 ∧ (4582 - m).Prime ∧ (4582 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4583 : ∃ m : ℕ, m ≤ 4583 ∧ (4583 - m).Prime ∧ (4583 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4584 : ∃ m : ℕ, m ≤ 4584 ∧ (4584 - m).Prime ∧ (4584 + m).Prime :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4585 : ∃ m : ℕ, m ≤ 4585 ∧ (4585 - m).Prime ∧ (4585 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4586 : ∃ m : ℕ, m ≤ 4586 ∧ (4586 - m).Prime ∧ (4586 + m).Prime :=
  ⟨63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4587 : ∃ m : ℕ, m ≤ 4587 ∧ (4587 - m).Prime ∧ (4587 + m).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4588 : ∃ m : ℕ, m ≤ 4588 ∧ (4588 - m).Prime ∧ (4588 + m).Prime :=
  ⟨69, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4589 : ∃ m : ℕ, m ≤ 4589 ∧ (4589 - m).Prime ∧ (4589 + m).Prime :=
  ⟨132, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4590 : ∃ m : ℕ, m ≤ 4590 ∧ (4590 - m).Prime ∧ (4590 + m).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4591 : ∃ m : ℕ, m ≤ 4591 ∧ (4591 - m).Prime ∧ (4591 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4592 : ∃ m : ℕ, m ≤ 4592 ∧ (4592 - m).Prime ∧ (4592 + m).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4593 : ∃ m : ℕ, m ≤ 4593 ∧ (4593 - m).Prime ∧ (4593 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4594 : ∃ m : ℕ, m ≤ 4594 ∧ (4594 - m).Prime ∧ (4594 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4595 : ∃ m : ℕ, m ≤ 4595 ∧ (4595 - m).Prime ∧ (4595 + m).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4596 : ∃ m : ℕ, m ≤ 4596 ∧ (4596 - m).Prime ∧ (4596 + m).Prime :=
  ⟨47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4597 : ∃ m : ℕ, m ≤ 4597 ∧ (4597 - m).Prime ∧ (4597 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4598 : ∃ m : ℕ, m ≤ 4598 ∧ (4598 - m).Prime ∧ (4598 + m).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4599 : ∃ m : ℕ, m ≤ 4599 ∧ (4599 - m).Prime ∧ (4599 + m).Prime :=
  ⟨38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4600 : ∃ m : ℕ, m ≤ 4600 ∧ (4600 - m).Prime ∧ (4600 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4601 : ∃ m : ℕ, m ≤ 4601 ∧ (4601 - m).Prime ∧ (4601 + m).Prime :=
  ⟨78, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4602 : ∃ m : ℕ, m ≤ 4602 ∧ (4602 - m).Prime ∧ (4602 + m).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4603 : ∃ m : ℕ, m ≤ 4603 ∧ (4603 - m).Prime ∧ (4603 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4604 : ∃ m : ℕ, m ≤ 4604 ∧ (4604 - m).Prime ∧ (4604 + m).Prime :=
  ⟨87, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4605 : ∃ m : ℕ, m ≤ 4605 ∧ (4605 - m).Prime ∧ (4605 + m).Prime :=
  ⟨38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4606 : ∃ m : ℕ, m ≤ 4606 ∧ (4606 - m).Prime ∧ (4606 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4607 : ∃ m : ℕ, m ≤ 4607 ∧ (4607 - m).Prime ∧ (4607 + m).Prime :=
  ⟨84, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4608 : ∃ m : ℕ, m ≤ 4608 ∧ (4608 - m).Prime ∧ (4608 + m).Prime :=
  ⟨41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4609 : ∃ m : ℕ, m ≤ 4609 ∧ (4609 - m).Prime ∧ (4609 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4610 : ∃ m : ℕ, m ≤ 4610 ∧ (4610 - m).Prime ∧ (4610 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4611 : ∃ m : ℕ, m ≤ 4611 ∧ (4611 - m).Prime ∧ (4611 + m).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4612 : ∃ m : ℕ, m ≤ 4612 ∧ (4612 - m).Prime ∧ (4612 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4613 : ∃ m : ℕ, m ≤ 4613 ∧ (4613 - m).Prime ∧ (4613 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4614 : ∃ m : ℕ, m ≤ 4614 ∧ (4614 - m).Prime ∧ (4614 + m).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4615 : ∃ m : ℕ, m ≤ 4615 ∧ (4615 - m).Prime ∧ (4615 + m).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4616 : ∃ m : ℕ, m ≤ 4616 ∧ (4616 - m).Prime ∧ (4616 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4617 : ∃ m : ℕ, m ≤ 4617 ∧ (4617 - m).Prime ∧ (4617 + m).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4618 : ∃ m : ℕ, m ≤ 4618 ∧ (4618 - m).Prime ∧ (4618 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4619 : ∃ m : ℕ, m ≤ 4619 ∧ (4619 - m).Prime ∧ (4619 + m).Prime :=
  ⟨72, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4620 : ∃ m : ℕ, m ≤ 4620 ∧ (4620 - m).Prime ∧ (4620 + m).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4621 : ∃ m : ℕ, m ≤ 4621 ∧ (4621 - m).Prime ∧ (4621 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4622 : ∃ m : ℕ, m ≤ 4622 ∧ (4622 - m).Prime ∧ (4622 + m).Prime :=
  ⟨99, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4623 : ∃ m : ℕ, m ≤ 4623 ∧ (4623 - m).Prime ∧ (4623 + m).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4624 : ∃ m : ℕ, m ≤ 4624 ∧ (4624 - m).Prime ∧ (4624 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4625 : ∃ m : ℕ, m ≤ 4625 ∧ (4625 - m).Prime ∧ (4625 + m).Prime :=
  ⟨78, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4626 : ∃ m : ℕ, m ≤ 4626 ∧ (4626 - m).Prime ∧ (4626 + m).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4627 : ∃ m : ℕ, m ≤ 4627 ∧ (4627 - m).Prime ∧ (4627 + m).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4628 : ∃ m : ℕ, m ≤ 4628 ∧ (4628 - m).Prime ∧ (4628 + m).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4629 : ∃ m : ℕ, m ≤ 4629 ∧ (4629 - m).Prime ∧ (4629 + m).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4630 : ∃ m : ℕ, m ≤ 4630 ∧ (4630 - m).Prime ∧ (4630 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4631 : ∃ m : ℕ, m ≤ 4631 ∧ (4631 - m).Prime ∧ (4631 + m).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4632 : ∃ m : ℕ, m ≤ 4632 ∧ (4632 - m).Prime ∧ (4632 + m).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4633 : ∃ m : ℕ, m ≤ 4633 ∧ (4633 - m).Prime ∧ (4633 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4634 : ∃ m : ℕ, m ≤ 4634 ∧ (4634 - m).Prime ∧ (4634 + m).Prime :=
  ⟨87, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4635 : ∃ m : ℕ, m ≤ 4635 ∧ (4635 - m).Prime ∧ (4635 + m).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4636 : ∃ m : ℕ, m ≤ 4636 ∧ (4636 - m).Prime ∧ (4636 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4637 : ∃ m : ℕ, m ≤ 4637 ∧ (4637 - m).Prime ∧ (4637 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4638 : ∃ m : ℕ, m ≤ 4638 ∧ (4638 - m).Prime ∧ (4638 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4639 : ∃ m : ℕ, m ≤ 4639 ∧ (4639 - m).Prime ∧ (4639 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4640 : ∃ m : ℕ, m ≤ 4640 ∧ (4640 - m).Prime ∧ (4640 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4641 : ∃ m : ℕ, m ≤ 4641 ∧ (4641 - m).Prime ∧ (4641 + m).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4642 : ∃ m : ℕ, m ≤ 4642 ∧ (4642 - m).Prime ∧ (4642 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4643 : ∃ m : ℕ, m ≤ 4643 ∧ (4643 - m).Prime ∧ (4643 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4644 : ∃ m : ℕ, m ≤ 4644 ∧ (4644 - m).Prime ∧ (4644 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4645 : ∃ m : ℕ, m ≤ 4645 ∧ (4645 - m).Prime ∧ (4645 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4646 : ∃ m : ℕ, m ≤ 4646 ∧ (4646 - m).Prime ∧ (4646 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4647 : ∃ m : ℕ, m ≤ 4647 ∧ (4647 - m).Prime ∧ (4647 + m).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4648 : ∃ m : ℕ, m ≤ 4648 ∧ (4648 - m).Prime ∧ (4648 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4649 : ∃ m : ℕ, m ≤ 4649 ∧ (4649 - m).Prime ∧ (4649 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4650 : ∃ m : ℕ, m ≤ 4650 ∧ (4650 - m).Prime ∧ (4650 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4651 : ∃ m : ℕ, m ≤ 4651 ∧ (4651 - m).Prime ∧ (4651 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4652 : ∃ m : ℕ, m ≤ 4652 ∧ (4652 - m).Prime ∧ (4652 + m).Prime :=
  ⟨69, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4653 : ∃ m : ℕ, m ≤ 4653 ∧ (4653 - m).Prime ∧ (4653 + m).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4654 : ∃ m : ℕ, m ≤ 4654 ∧ (4654 - m).Prime ∧ (4654 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4655 : ∃ m : ℕ, m ≤ 4655 ∧ (4655 - m).Prime ∧ (4655 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4656 : ∃ m : ℕ, m ≤ 4656 ∧ (4656 - m).Prime ∧ (4656 + m).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4657 : ∃ m : ℕ, m ≤ 4657 ∧ (4657 - m).Prime ∧ (4657 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4658 : ∃ m : ℕ, m ≤ 4658 ∧ (4658 - m).Prime ∧ (4658 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4659 : ∃ m : ℕ, m ≤ 4659 ∧ (4659 - m).Prime ∧ (4659 + m).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4660 : ∃ m : ℕ, m ≤ 4660 ∧ (4660 - m).Prime ∧ (4660 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4661 : ∃ m : ℕ, m ≤ 4661 ∧ (4661 - m).Prime ∧ (4661 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4662 : ∃ m : ℕ, m ≤ 4662 ∧ (4662 - m).Prime ∧ (4662 + m).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4663 : ∃ m : ℕ, m ≤ 4663 ∧ (4663 - m).Prime ∧ (4663 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4664 : ∃ m : ℕ, m ≤ 4664 ∧ (4664 - m).Prime ∧ (4664 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4665 : ∃ m : ℕ, m ≤ 4665 ∧ (4665 - m).Prime ∧ (4665 + m).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4666 : ∃ m : ℕ, m ≤ 4666 ∧ (4666 - m).Prime ∧ (4666 + m).Prime :=
  ⟨63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4667 : ∃ m : ℕ, m ≤ 4667 ∧ (4667 - m).Prime ∧ (4667 + m).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4668 : ∃ m : ℕ, m ≤ 4668 ∧ (4668 - m).Prime ∧ (4668 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4669 : ∃ m : ℕ, m ≤ 4669 ∧ (4669 - m).Prime ∧ (4669 + m).Prime :=
  ⟨120, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4670 : ∃ m : ℕ, m ≤ 4670 ∧ (4670 - m).Prime ∧ (4670 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4671 : ∃ m : ℕ, m ≤ 4671 ∧ (4671 - m).Prime ∧ (4671 + m).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4672 : ∃ m : ℕ, m ≤ 4672 ∧ (4672 - m).Prime ∧ (4672 + m).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4673 : ∃ m : ℕ, m ≤ 4673 ∧ (4673 - m).Prime ∧ (4673 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4674 : ∃ m : ℕ, m ≤ 4674 ∧ (4674 - m).Prime ∧ (4674 + m).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4675 : ∃ m : ℕ, m ≤ 4675 ∧ (4675 - m).Prime ∧ (4675 + m).Prime :=
  ⟨54, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4676 : ∃ m : ℕ, m ≤ 4676 ∧ (4676 - m).Prime ∧ (4676 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4677 : ∃ m : ℕ, m ≤ 4677 ∧ (4677 - m).Prime ∧ (4677 + m).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4678 : ∃ m : ℕ, m ≤ 4678 ∧ (4678 - m).Prime ∧ (4678 + m).Prime :=
  ⟨81, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4679 : ∃ m : ℕ, m ≤ 4679 ∧ (4679 - m).Prime ∧ (4679 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4680 : ∃ m : ℕ, m ≤ 4680 ∧ (4680 - m).Prime ∧ (4680 + m).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4681 : ∃ m : ℕ, m ≤ 4681 ∧ (4681 - m).Prime ∧ (4681 + m).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4682 : ∃ m : ℕ, m ≤ 4682 ∧ (4682 - m).Prime ∧ (4682 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4683 : ∃ m : ℕ, m ≤ 4683 ∧ (4683 - m).Prime ∧ (4683 + m).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4684 : ∃ m : ℕ, m ≤ 4684 ∧ (4684 - m).Prime ∧ (4684 + m).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4685 : ∃ m : ℕ, m ≤ 4685 ∧ (4685 - m).Prime ∧ (4685 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4686 : ∃ m : ℕ, m ≤ 4686 ∧ (4686 - m).Prime ∧ (4686 + m).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4687 : ∃ m : ℕ, m ≤ 4687 ∧ (4687 - m).Prime ∧ (4687 + m).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4688 : ∃ m : ℕ, m ≤ 4688 ∧ (4688 - m).Prime ∧ (4688 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4689 : ∃ m : ℕ, m ≤ 4689 ∧ (4689 - m).Prime ∧ (4689 + m).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4690 : ∃ m : ℕ, m ≤ 4690 ∧ (4690 - m).Prime ∧ (4690 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4691 : ∃ m : ℕ, m ≤ 4691 ∧ (4691 - m).Prime ∧ (4691 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4692 : ∃ m : ℕ, m ≤ 4692 ∧ (4692 - m).Prime ∧ (4692 + m).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4693 : ∃ m : ℕ, m ≤ 4693 ∧ (4693 - m).Prime ∧ (4693 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4694 : ∃ m : ℕ, m ≤ 4694 ∧ (4694 - m).Prime ∧ (4694 + m).Prime :=
  ⟨57, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4695 : ∃ m : ℕ, m ≤ 4695 ∧ (4695 - m).Prime ∧ (4695 + m).Prime :=
  ⟨38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4696 : ∃ m : ℕ, m ≤ 4696 ∧ (4696 - m).Prime ∧ (4696 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4697 : ∃ m : ℕ, m ≤ 4697 ∧ (4697 - m).Prime ∧ (4697 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4698 : ∃ m : ℕ, m ≤ 4698 ∧ (4698 - m).Prime ∧ (4698 + m).Prime :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4699 : ∃ m : ℕ, m ≤ 4699 ∧ (4699 - m).Prime ∧ (4699 + m).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4700 : ∃ m : ℕ, m ≤ 4700 ∧ (4700 - m).Prime ∧ (4700 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩

private theorem block_4551_4575 (n : ℕ) (hlo : 4551 ≤ n) (hhi : n ≤ 4575) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_4551
  · exact exists_4552
  · exact exists_4553
  · exact exists_4554
  · exact exists_4555
  · exact exists_4556
  · exact exists_4557
  · exact exists_4558
  · exact exists_4559
  · exact exists_4560
  · exact exists_4561
  · exact exists_4562
  · exact exists_4563
  · exact exists_4564
  · exact exists_4565
  · exact exists_4566
  · exact exists_4567
  · exact exists_4568
  · exact exists_4569
  · exact exists_4570
  · exact exists_4571
  · exact exists_4572
  · exact exists_4573
  · exact exists_4574
  · exact exists_4575
private theorem block_4576_4600 (n : ℕ) (hlo : 4576 ≤ n) (hhi : n ≤ 4600) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_4576
  · exact exists_4577
  · exact exists_4578
  · exact exists_4579
  · exact exists_4580
  · exact exists_4581
  · exact exists_4582
  · exact exists_4583
  · exact exists_4584
  · exact exists_4585
  · exact exists_4586
  · exact exists_4587
  · exact exists_4588
  · exact exists_4589
  · exact exists_4590
  · exact exists_4591
  · exact exists_4592
  · exact exists_4593
  · exact exists_4594
  · exact exists_4595
  · exact exists_4596
  · exact exists_4597
  · exact exists_4598
  · exact exists_4599
  · exact exists_4600
private theorem block_4601_4625 (n : ℕ) (hlo : 4601 ≤ n) (hhi : n ≤ 4625) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_4601
  · exact exists_4602
  · exact exists_4603
  · exact exists_4604
  · exact exists_4605
  · exact exists_4606
  · exact exists_4607
  · exact exists_4608
  · exact exists_4609
  · exact exists_4610
  · exact exists_4611
  · exact exists_4612
  · exact exists_4613
  · exact exists_4614
  · exact exists_4615
  · exact exists_4616
  · exact exists_4617
  · exact exists_4618
  · exact exists_4619
  · exact exists_4620
  · exact exists_4621
  · exact exists_4622
  · exact exists_4623
  · exact exists_4624
  · exact exists_4625
private theorem block_4626_4650 (n : ℕ) (hlo : 4626 ≤ n) (hhi : n ≤ 4650) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_4626
  · exact exists_4627
  · exact exists_4628
  · exact exists_4629
  · exact exists_4630
  · exact exists_4631
  · exact exists_4632
  · exact exists_4633
  · exact exists_4634
  · exact exists_4635
  · exact exists_4636
  · exact exists_4637
  · exact exists_4638
  · exact exists_4639
  · exact exists_4640
  · exact exists_4641
  · exact exists_4642
  · exact exists_4643
  · exact exists_4644
  · exact exists_4645
  · exact exists_4646
  · exact exists_4647
  · exact exists_4648
  · exact exists_4649
  · exact exists_4650
private theorem block_4651_4675 (n : ℕ) (hlo : 4651 ≤ n) (hhi : n ≤ 4675) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_4651
  · exact exists_4652
  · exact exists_4653
  · exact exists_4654
  · exact exists_4655
  · exact exists_4656
  · exact exists_4657
  · exact exists_4658
  · exact exists_4659
  · exact exists_4660
  · exact exists_4661
  · exact exists_4662
  · exact exists_4663
  · exact exists_4664
  · exact exists_4665
  · exact exists_4666
  · exact exists_4667
  · exact exists_4668
  · exact exists_4669
  · exact exists_4670
  · exact exists_4671
  · exact exists_4672
  · exact exists_4673
  · exact exists_4674
  · exact exists_4675
private theorem block_4676_4700 (n : ℕ) (hlo : 4676 ≤ n) (hhi : n ≤ 4700) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_4676
  · exact exists_4677
  · exact exists_4678
  · exact exists_4679
  · exact exists_4680
  · exact exists_4681
  · exact exists_4682
  · exact exists_4683
  · exact exists_4684
  · exact exists_4685
  · exact exists_4686
  · exact exists_4687
  · exact exists_4688
  · exact exists_4689
  · exact exists_4690
  · exact exists_4691
  · exact exists_4692
  · exact exists_4693
  · exact exists_4694
  · exact exists_4695
  · exact exists_4696
  · exact exists_4697
  · exact exists_4698
  · exact exists_4699
  · exact exists_4700

private theorem of_range (n : ℕ) (hlo : 4551 ≤ n) (hN : n ≤ 4700) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  rcases Nat.lt_or_ge n 4576 with h4576 | h4576
  · exact block_4551_4575 n hlo (Nat.lt_succ_iff.mp h4576)
  rcases Nat.lt_or_ge n 4601 with h4601 | h4601
  · exact block_4576_4600 n h4576 (Nat.lt_succ_iff.mp h4601)
  rcases Nat.lt_or_ge n 4626 with h4626 | h4626
  · exact block_4601_4625 n h4601 (Nat.lt_succ_iff.mp h4626)
  rcases Nat.lt_or_ge n 4651 with h4651 | h4651
  · exact block_4626_4650 n h4626 (Nat.lt_succ_iff.mp h4651)
  rcases Nat.lt_or_ge n 4676 with h4676 | h4676
  · exact block_4651_4675 n h4651 (Nat.lt_succ_iff.mp h4676)
  exact block_4676_4700 n h4676 hN

def H1 : Prop := ∀ n : ℕ, 4550 < n → n ≤ 4700 → ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime

def H2 : Prop := ∀ n : ℕ, 4700 < n → ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 4551 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 4700
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
