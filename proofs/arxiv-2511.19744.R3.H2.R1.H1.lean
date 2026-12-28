import OMAReductions.R_arxiv_2511_19744_R3_H2_R1

-- Step arxiv-2511.19744.R3.H2.R1.H1: hypothesis H1 of reduction arxiv-2511.19744.R3.H2.R1
-- Credit: @Aranduil
-- McKean, Toda primes, arXiv:2511.19744, Definition 1.1 and Conjecture 1.3.
-- The cutoff can be taken to be a multiple of the modulus. Even counting all
-- multiples, without the Toda-prime filter, suffices whenever C is smaller.

theorem OMA.solution : OMA.R_arxiv_2511_19744_R3_H2_R1.H1 := by
  intro C X₀ hC
  let M : ℕ := 727991791087211312789015422315817550099873243266027612335569076022700465396313397062968553441064420384550501786313799276749783642052155382564799589974762986727067048308401778077891667102171615651997294402329200758044312600305395169911642471746361873642717947
  have hM : C < M := lt_of_le_of_lt hC (by decide)
  have hpos : 0 < M := lt_of_le_of_lt (Nat.zero_le C) hM
  refine ⟨M * (X₀ + 1), (Nat.le_succ X₀).trans (Nat.le_mul_of_pos_left _ hpos), ?_⟩
  apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right hM (Nat.succ_pos X₀))
  apply Nat.mul_le_mul_left
  have count : ((Finset.Ioc 0 (M * (X₀ + 1))).filter fun m => M ∣ m).card = X₀ + 1 :=
    (Nat.Ioc_filter_dvd_card_eq_div _ M).trans (Nat.mul_div_cancel_left _ hpos)
  refine le_trans (Finset.card_le_card ?_) count.le
  intro m hm
  obtain ⟨bounds, dvd, _⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr (Finset.mem_Icc.mp bounds), dvd⟩
