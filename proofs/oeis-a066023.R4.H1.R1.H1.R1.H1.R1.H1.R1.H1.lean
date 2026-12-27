import OMAReductions.R_oeis_a066023_R4_H1_R1_H1_R1_H1_R1_H1_R1

-- Credit: @ErwinTxp
-- Source: OEIS A066023, the branch n ≤ 300 and 3 ≤ A-L ≤ 32.
-- Dividing out n+1 before testing the remaining factor is essential:
-- divisibility by A*n^2+L alone would leave nine candidates.

namespace SeventhPowerGap

-- If x = A*n^2+L is a factor of n^7+1 and its cofactor is divisible
-- by n+1, then x divides this quotient. Write x = A*(n^2+1)-(A-L).
private def row (n : ℕ) : Bool :=
  let z := (n^7+1)/(n+1)
  let h := n^2+1
  (List.range' 4 (n-4)).all fun A =>
    (List.range' 3 30).all fun d => z % (A*h-d) != 0

private def Clean (a b : ℕ) : Prop := ∀ n : ℕ, a ≤ n → n < b → row n = true

private theorem checked {a b : ℕ} (h : (List.range' a (b-a)).all row = true) : Clean a b := by
  intro n hl hu
  exact List.all_eq_true.mp h n (List.mem_range'_1.mpr ⟨hl, by omega⟩)

private theorem combine {a b c : ℕ} (u : Clean a b) (v : Clean b c) : Clean a c := by
  intro n hl hu
  rcases lt_or_ge n b with hn | hn
  · exact u n hl hn
  · exact v n hn hu

-- Separate intervals keep the kernel's working set small.
set_option maxHeartbeats 2000000 in
private theorem block5 : Clean 5 61 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block61 : Clean 61 84 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block84 : Clean 84 102 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block102 : Clean 102 117 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block117 : Clean 117 130 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block130 : Clean 130 142 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block142 : Clean 142 153 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block153 : Clean 153 163 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block163 : Clean 163 172 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block172 : Clean 172 181 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block181 : Clean 181 190 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block190 : Clean 190 198 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block198 : Clean 198 206 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block206 : Clean 206 213 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block213 : Clean 213 220 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block220 : Clean 220 227 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block227 : Clean 227 234 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block234 : Clean 234 241 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block241 : Clean 241 247 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block247 : Clean 247 253 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block253 : Clean 253 259 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block259 : Clean 259 265 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block265 : Clean 265 271 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block271 : Clean 271 277 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block277 : Clean 277 282 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block282 : Clean 282 287 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block287 : Clean 287 292 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block292 : Clean 292 297 := checked (by decide +kernel)
set_option maxHeartbeats 2000000 in
private theorem block297 : Clean 297 301 := checked (by decide +kernel)

private theorem table : Clean 5 301 :=
  (combine (combine (combine (combine block5 (combine block61 block84))
    (combine (combine block102 block117)
    (combine block130 block142)))
    (combine (combine block153 (combine block163 block172))
    (combine (combine block181 block190)
    (combine block198 block206))))
    (combine (combine (combine block213 (combine block220 block227))
    (combine (combine block234 block241)
    (combine block247 block253)))
    (combine (combine (combine block259 block265)
    (combine block271 block277))
    (combine (combine block282 block287)
    (combine block292 block297)))))

private theorem exclude {n A L D : ℕ} (hb : n ≤ 300) (hl : 0 < L) (han : A < n)
    (hlo : L+3 ≤ A) (hhi : A ≤ L+32) (hd : n+1 ∣ D)
    (he : n^7+1 = D*(A*n^2+L)) : False := by
  have hr := table n (by omega) (by omega)
  unfold row at hr
  have ha : A ∈ List.range' 4 (n-4) := List.mem_range'_1.mpr (by omega)
  have hk : A-L ∈ List.range' 3 30 := List.mem_range'_1.mpr (by omega)
  have hn := List.all_eq_true.mp (List.all_eq_true.mp hr A ha) (A-L) hk
  have hx : A*(n^2+1)-(A-L) = A*n^2+L := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hz : (A*n^2+L) ∣ (n^7+1)/(n+1) := by
    obtain ⟨c,hc⟩ := hd
    rw [he, hc, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.succ_pos n)]
    exact dvd_mul_left _ _
  rw [hx, Nat.mod_eq_zero_of_dvd hz] at hn
  exact (by decide : ¬ ((0 : ℕ) != 0) = true) hn

end SeventhPowerGap

theorem OMA.solution : OMA.R_oeis_a066023_R4_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n A L D k hb _ hl _ _ han _ _ _ _ hd he _ _ _ _ _ _ hlo _ _ hhi
  exact (SeventhPowerGap.exclude hb hl han hlo hhi hd he).elim
