import OMAReductions.R_Andrica_andrica_conjecture_R1_H2_R3_H1_R1

-- Step Andrica.andrica_conjecture.R1.H2.R3.H1.R1.H1: hypothesis H1 of reduction Andrica.andrica_conjecture.R1.H2.R3.H1.R1
-- Credit: @SultanovIlnur
-- Finite check over even x in [34, 334]: take the smallest prime p in the required interval.
-- A prime p has no prime factor q < p, and every q allowed here is at most x < p.

private theorem no_small_factor (x p : ℕ) (hp : p.Prime) (hx : x < p) :
    ∀ q : ℕ, q.Prime → 5 ≤ q → q < x → ¬ q ∣ p := by
  intro q _ h5 hqx hd
  rcases hp.eq_one_or_self_of_dvd q hd with h | h <;> omega

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R1_H2_R3_H1_R1.H1 := by
  intro x h1 h2 h3
  interval_cases x
  · exact ⟨1163, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨1297, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨1447, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨1601, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨1777, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨1949, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨2129, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨2309, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨2503, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨2707, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨2917, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨3137, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨3371, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨3607, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨3847, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨4099, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨4357, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨4637, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨4903, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨5189, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨5477, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨5779, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨6089, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨6421, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨6733, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨7057, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨7411, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨7753, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨8101, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨8467, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨8837, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨9221, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨9613, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨10007, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨10427, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨10831, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨11239, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨11677, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨12101, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨12547, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨13001, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨13457, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨13931, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨14401, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨14887, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨15377, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨15877, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨16411, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨16901, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨17431, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨17957, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨18503, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨19051, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨19603, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨20173, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨20743, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨21317, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨21911, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨22501, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨23117, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨23719, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨24337, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨24967, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨25601, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨26249, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨26903, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨27581, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨28229, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨28901, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨29587, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨30293, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨30977, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨31687, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨32401, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨33149, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨33857, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨34603, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨35353, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨36107, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨36871, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨37643, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨38431, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨39209, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨40009, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨40813, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨41617, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨42437, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨43271, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨44101, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨44953, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨45817, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨46663, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨47527, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨48407, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨49297, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨50177, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨51109, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨51991, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨52901, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨53831, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨54767, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨55697, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨56659, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨57601, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨58567, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨59539, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨60521, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨61507, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨62501, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨63521, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨64553, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨65537, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨66569, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨67601, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨68659, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨69697, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨70769, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨71837, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨72901, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨73999, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨75079, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨76207, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨77291, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨78401, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨79531, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨80657, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨81799, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨82963, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨84121, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨85297, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨86441, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨87623, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨88807, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨90001, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨91229, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨92419, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨93637, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨94873, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨96137, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨97367, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨98597, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨99859, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨101141, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨102407, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨103687, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨104987, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨106277, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨107599, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨108907, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨110233, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨111577, Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
