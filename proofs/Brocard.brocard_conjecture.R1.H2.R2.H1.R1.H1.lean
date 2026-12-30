import OMAReductions.R_Brocard_brocard_conjecture_R1_H2_R2_H1_R1

-- Step Brocard.brocard_conjecture.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction Brocard.brocard_conjecture.R1.H2.R2.H1.R1
-- Credit: @SultanovIlnur
-- Finite check over even x in [34, 334]: take the smallest prime p in the required interval.
-- A prime p has no prime factor q < p, and every q allowed here is at most x < p.

private theorem no_small_factor (x p : ℕ) (hp : p.Prime) (hx : x < p) :
    ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ x → ¬ q ∣ p := by
  intro q _ h5 hqx hd
  rcases hp.eq_one_or_self_of_dvd q hd with h | h <;> omega

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_R1_H2_R2_H1_R1.H1 := by
  intro x h1 h2 h3
  interval_cases x
  · exact ⟨1193, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨1361, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨1483, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨1657, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨1811, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨1987, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨2179, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨2357, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨2551, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨2767, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨2971, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨3203, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨3433, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨3671, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨3907, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨4177, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨4423, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨4703, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨4973, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨5261, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨5557, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨5857, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨6163, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨6481, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨6823, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨7151, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨7487, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨7841, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨8191, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨8563, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨8933, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨9319, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨9719, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨10103, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨10513, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨10937, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨11351, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨11777, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨12211, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨12659, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨13121, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨13577, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨14051, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨14533, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨15013, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨15511, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨16007, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨16519, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨17033, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨17569, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨18097, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨18637, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨19183, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨19751, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨20323, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨20887, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨21467, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨22063, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨22651, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨23269, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨23873, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨24499, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨25127, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨25763, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨26407, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨27061, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨27733, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨28393, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨29077, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨29759, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨30467, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨31153, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨31873, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨32587, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨33311, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨34057, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨34807, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨35533, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨36293, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨37057, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨37831, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨38629, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨39409, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨40213, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨41011, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨41843, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨42643, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨43481, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨44351, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨45161, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨46021, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨46877, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨47743, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨48623, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨49523, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨50411, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨51307, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨52223, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨53147, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨54059, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨55001, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨55933, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨56891, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨57847, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨58831, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨59791, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨60763, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨61757, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨62753, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨63761, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨64781, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨65809, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨66841, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨67867, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨68909, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨69991, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨71023, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨72101, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨73181, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨74257, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨75353, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨76463, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨77563, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨78691, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨79811, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨80953, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨82129, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨83233, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨84391, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨85571, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨86743, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨87917, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨89107, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨90313, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨91513, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨92723, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨93949, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨95177, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨96419, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨97673, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨98911, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨100183, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨101449, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨102761, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨104009, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨105319, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨106619, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨107923, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨109253, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨110557, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
  · omega
  · exact ⟨111893, by norm_num, by norm_num, by norm_num, no_small_factor _ _ (by norm_num) (by norm_num)⟩
