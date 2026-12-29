import OMAReductions.R_CarmichaelTotient_carchimaelTotient_bound_R1_H1_R1

namespace CTB

def pm : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | f + 1, b, e, m, acc =>
    if acc + e = acc then acc
    else pm f (b * b % m) (e / 2) m (if e % 2 = 1 then acc * b % m else acc)

theorem pm_spec (f : ℕ) : ∀ b e m acc : ℕ, e < 2 ^ f →
    pm f b e m acc % m = acc * b ^ e % m := by
  induction f with
  | zero =>
    intro b e m acc he
    have h0 : e = 0 := by simpa using he
    subst h0
    simp [pm]
  | succ f ih =>
    intro b e m acc he
    rw [pm]
    have he' : e < 2 ^ f * 2 := by rwa [pow_succ] at he
    split_ifs with h0 h1
    · have h0' : e = 0 := by omega
      subst h0'
      simp
    · have he2 : e / 2 < 2 ^ f := by omega
      rw [ih _ _ _ _ he2]
      obtain ⟨k, hk⟩ : ∃ k, e = 2 * k + 1 := ⟨e / 2, by omega⟩
      have hk2 : e / 2 = k := by omega
      rw [hk2]
      subst hk
      have h2 : (b * b % m) ^ k ≡ (b * b) ^ k [MOD m] := (Nat.mod_modEq _ _).pow _
      have h3 : acc * b % m ≡ acc * b [MOD m] := Nat.mod_modEq _ _
      have h4 := h3.mul h2
      have h5 : acc * b * (b * b) ^ k = acc * b ^ (2 * k + 1) := by
        rw [pow_succ, pow_mul, pow_two]; ring
      rw [h5] at h4
      exact h4
    · have he2 : e / 2 < 2 ^ f := by omega
      rw [ih _ _ _ _ he2]
      obtain ⟨k, hk⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
      have hk2 : e / 2 = k := by omega
      rw [hk2]
      subst hk
      have h2 : (b * b % m) ^ k ≡ (b * b) ^ k [MOD m] := (Nat.mod_modEq _ _).pow _
      have h4 := (Nat.ModEq.refl acc (n := m)).mul h2
      have h5 : acc * (b * b) ^ k = acc * b ^ (2 * k) := by
        rw [pow_mul, pow_two]
      rw [h5] at h4
      exact h4

theorem lucasN (p a : ℕ) (hp : 1 < p) (h1 : a ^ (p - 1) % p = 1)
    (hq : ∀ q : ℕ, q.Prime → q ∣ p - 1 → a ^ ((p - 1) / q) % p ≠ 1) : p.Prime := by
  have key : ∀ n : ℕ, ((a : ZMod p)) ^ n = 1 ↔ a ^ n % p = 1 := by
    intro n
    have h : ((a ^ n : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) ↔ a ^ n % p = 1 := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]
    simpa using h
  exact lucas_primality p (a : ZMod p) ((key _).2 h1)
    (fun q hqp hqd h => hq q hqp hqd ((key _).1 h))

def lucasB (p a : ℕ) (qs : List ℕ) : Bool :=
  (pm p a (p - 1) p 1 % p == 1) &&
    qs.all (fun q => pm p a ((p - 1) / q) p 1 % p != 1)

theorem lucasB_sound (p a : ℕ) (qs : List ℕ) (hp : 1 < p) (h : lucasB p a qs = true)
    (hqs : ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∈ qs) : p.Prime := by
  simp only [lucasB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne] at h
  obtain ⟨h1, h2⟩ := h
  have hlt : ∀ e, e ≤ p - 1 → e < 2 ^ p := fun e he =>
    lt_of_le_of_lt (le_trans he (Nat.sub_le _ _)) Nat.lt_two_pow_self
  apply lucasN p a hp
  · rw [pm_spec p _ _ _ _ (hlt _ le_rfl)] at h1
    simpa using h1
  · intro q hqp hqd
    have h3 := h2 q (hqs q hqp hqd)
    rw [pm_spec p _ _ _ _ (hlt _ (Nat.div_le_self _ _))] at h3
    simpa using h3

def distinctB : List ℕ → Bool
  | [] => true
  | q :: qs => !(qs.contains q) && distinctB qs

theorem distinctB_nodup : ∀ l : List ℕ, distinctB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | q :: qs, h => by
    simp only [distinctB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.2 ⟨h.1, distinctB_nodup qs h.2⟩

def chk (L : List ℕ) (c a : ℕ) (qs : List ℕ) : Bool :=
  (c == 6 || c == 12) && distinctB qs && qs.all (fun q => L.contains q) &&
    lucasB (c * qs.prod + 1) a (2 :: 3 :: qs)

abbrev Cl (c : ℕ) (S : Set ℕ) : Prop :=
  ∀ T : Finset ℕ, (∀ q ∈ T, q ∈ S) → (c * ∏ q ∈ T, q + 1).Prime → c * ∏ q ∈ T, q + 1 ∈ S

def Good (S : Set ℕ) (L : List ℕ) : Prop := ∀ q ∈ L, q ∈ S ∧ q.Prime

theorem good_nil (S : Set ℕ) : Good S [] := fun _ h => absurd h List.not_mem_nil

theorem stp (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S)
    (L : List ℕ) (hL : Good S L) (c a : ℕ) (qs : List ℕ) (h : chk L c a qs = true) :
    Good S ((c * qs.prod + 1) :: L) := by
  simp only [chk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc, hd⟩, hqsL⟩, hl⟩ := h
  have hnd := distinctB_nodup qs hd
  have hprod : ∏ q ∈ qs.toFinset, q = qs.prod := by
    rw [List.prod_toFinset _ hnd]; simp
  have hpos : 0 < qs.prod := List.prod_pos (fun q hq => (hL q (hqsL q hq)).2.pos)
  have hc6 : 6 ≤ c := by rcases hc with rfl | rfl <;> norm_num
  have hprime : (c * qs.prod + 1).Prime := by
    apply lucasB_sound _ a (2 :: 3 :: qs) _ hl
    · intro r hr hrd
      rw [Nat.add_sub_cancel] at hrd
      rcases (Nat.Prime.dvd_mul hr).1 hrd with h | h
      · have h12' : r ∣ 2 ^ 2 * 3 := by
          rcases hc with rfl | rfl
          · exact h.trans (by norm_num)
          · exact h
        rcases (Nat.Prime.dvd_mul hr).1 h12' with h' | h'
        · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h')
          simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 h'
          simp [this]
      · obtain ⟨q, hq, hrq⟩ := (Prime.dvd_prod_iff hr.prime).1 h
        have := (Nat.prime_dvd_prime_iff_eq hr (hL q (hqsL q hq)).2).1 hrq
        subst this
        simp [hq]
    · nlinarith
  intro q hq
  rcases List.mem_cons.1 hq with rfl | hq
  · refine ⟨?_, hprime⟩
    rcases hc with rfl | rfl
    · have := h6 qs.toFinset (fun q hq => (hL q (hqsL q (List.mem_toFinset.1 hq))).1)
        (by rw [hprod]; exact hprime)
      rwa [hprod] at this
    · have := h12 qs.toFinset (fun q hq => (hL q (hqsL q (List.mem_toFinset.1 hq))).1)
        (by rw [hprod]; exact hprime)
      rwa [hprod] at this
  · exact hL q hq

theorem finish (S : Set ℕ) (N : ℕ) (L : List ℕ) (hL : Good S L)
    (h : (distinctB L && Nat.ble N L.prod) = true) :
    ∃ F : Finset ℕ, (∀ p ∈ F, p ∈ S) ∧ N ≤ ∏ p ∈ F, p := by
  rw [Bool.and_eq_true] at h
  refine ⟨L.toFinset, fun p hp => (hL p (List.mem_toFinset.1 hp)).1, ?_⟩
  rw [List.prod_toFinset _ (distinctB_nodup L h.1)]
  simpa using Nat.le_of_ble_eq_true h.2

-- Each entry carries the proof for the whole list ending at that entry.
structure Chain where
  vals : List ℕ
  ok : ∀ S, Cl 6 S → Cl 12 S → Good S vals

def Chain.p (s : Chain) := s.vals.headD 0

def Chain.add (s : Chain) (c a : ℕ) (qs : List ℕ)
    (h : chk s.vals c a qs = true := by decide +kernel) : Chain :=
  ⟨(c * qs.prod + 1) :: s.vals, fun S u v ↦ stp S u v s.vals (s.ok S u v) c a qs h⟩

def empty : Chain := ⟨[], fun S _ _ ↦ good_nil S⟩
def r0 := empty.add 6 3 []
def r1 := r0.add 12 2 []
def r2 := r1.add 6 3 [r0.p]
def r3 := r2.add 6 3 [r1.p]
def r4 := r3.add 12 5 [r1.p]
def r5 := r4.add 6 2 [r0.p, r1.p]
def r6 := r5.add 12 5 [r0.p, r1.p]
def r7 := r6.add 12 2 [r0.p, r2.p]
def r8 := r7.add 6 6 [r0.p, r3.p]
def r9 := r8.add 12 2 [r0.p, r3.p]
def r10 := r9.add 12 2 [r0.p, r5.p]
def r11 := r10.add 12 2 [r0.p, r6.p]
def r12 := r11.add 12 2 [r1.p, r2.p]
def r13 := r12.add 6 3 [r1.p, r3.p]
def r14 := r13.add 6 7 [r1.p, r5.p]
def r15 := r14.add 12 5 [r1.p, r5.p]
def r16 := r15.add 6 2 [r2.p, r4.p]
def r17 := r16.add 12 6 [r2.p, r4.p]
def r18 := r17.add 6 2 [r3.p, r4.p]
def r19 := r18.add 12 5 [r0.p, r1.p, r2.p]
def r20 := r19.add 12 6 [r0.p, r1.p, r3.p]
def r21 := r20.add 12 6 [r8.p]
def r22 := r21.add 6 3 [r13.p]
def r23 := r22.add 12 5 [r13.p, r15.p, r16.p]
def r24 := r23.add 12 2 [r2.p, r12.p, r14.p]
def r25 := r24.add 12 6 [r2.p, r10.p, r13.p]
def r26 := r25.add 12 2 [r4.p, r6.p, r18.p]
def r27 := r26.add 12 6 [r4.p, r18.p, r25.p]
def r28 := r27.add 12 2 [r2.p, r6.p, r8.p]
def r29 := r28.add 12 2 [r25.p]
def r30 := r29.add 12 2 [r15.p, r18.p, r21.p]
def r31 := r30.add 6 5 [r18.p, r22.p]
def r32 := r31.add 6 2 [r19.p, r21.p, r31.p]
def r33 := r32.add 6 6 [r1.p, r23.p]
def r34 := r33.add 12 5 [r3.p, r17.p, r24.p]
def r35 := r34.add 12 2 [r1.p, r5.p, r17.p]
def r36 := r35.add 12 2 [r5.p, r9.p, r22.p]
def r37 := r36.add 6 3 [r28.p]
def r38 := r37.add 6 3 [r36.p]
def r39 := r38.add 6 3 [r23.p, r30.p, r36.p]
def r40 := r39.add 6 5 [r38.p, r39.p]
def r41 := r40.add 12 5 [r5.p, r27.p, r33.p]
def r42 := r41.add 12 10 [r19.p, r27.p, r28.p]
def r43 := r42.add 12 2 [r12.p, r33.p, r34.p]
def r44 := r43.add 12 2 [r1.p, r26.p, r39.p]
def r45 := r44.add 6 2 [r8.p, r27.p, r28.p]
def r46 := r45.add 12 2 [r14.p, r41.p]
def r47 := r46.add 6 7 [r6.p, r26.p, r45.p]
def r48 := r47.add 12 2 [r3.p, r22.p, r43.p]
def r49 := r48.add 12 6 [r7.p, r16.p, r47.p]
def r50 := r49.add 6 5 [r35.p, r38.p, r45.p]
def r51 := r50.add 12 2 [r20.p, r29.p, r30.p]
def r52 := r51.add 12 2 [r29.p, r32.p]
def r53 := r52.add 6 3 [r10.p, r13.p, r47.p]
def r54 := r53.add 12 2 [r10.p, r11.p, r45.p]
def r55 := r54.add 6 2 [r10.p, r43.p, r53.p]
def r56 := r55.add 12 6 [r23.p, r49.p, r50.p]
def r57 := r56.add 12 5 [r8.p, r55.p]
def r58 := r57.add 6 2 [r42.p, r45.p, r51.p]
def r59 := r58.add 6 2 [r26.p, r58.p]
def r60 := r59.add 6 3 [r27.p, r41.p, r46.p]
def r61 := r60.add 6 3 [r3.p, r59.p]
def r62 := r61.add 12 2 [r38.p, r55.p]
def r63 := r62.add 6 2 [r46.p, r58.p]
def r64 := r63.add 6 3 [r1.p, r34.p, r60.p]
def r65 := r64.add 6 5 [r2.p, r15.p, r55.p]
def r66 := r65.add 12 2 [r22.p, r59.p]
def r67 := r66.add 12 2 [r17.p, r24.p, r63.p]
def r68 := r67.add 6 2 [r0.p, r5.p, r59.p]
def r69 := r68.add 6 2 [r16.p, r33.p, r59.p]
def r70 := r69.add 12 2 [r32.p, r40.p, r52.p]
def r71 := r70.add 6 3 [r32.p, r62.p]
def r72 := r71.add 6 3 [r9.p, r56.p]
def r73 := r72.add 6 3 [r26.p, r37.p, r63.p]
def r74 := r73.add 12 2 [r14.p, r52.p, r65.p]
def r75 := r74.add 12 5 [r3.p, r73.p, r74.p]
def r76 := r75.add 6 3 [r11.p, r75.p]
def r77 := r76.add 12 2 [r25.p, r51.p, r76.p]
def r78 := r77.add 6 2 [r33.p, r64.p, r76.p]
def r79 := r78.add 6 3 [r16.p, r66.p, r75.p]
def r80 := r79.add 12 2 [r55.p, r59.p, r66.p]
def r81 := r80.add 6 2 [r48.p, r79.p]
def r82 := r81.add 12 2 [r1.p, r51.p, r77.p]
def r83 := r82.add 6 3 [r63.p, r65.p, r74.p]
def r84 := r83.add 12 2 [r53.p, r83.p]
def r85 := r84.add 6 3 [r1.p, r4.p, r77.p]
def r86 := r85.add 12 2 [r21.p, r25.p, r76.p]
def r87 := r86.add 12 6 [r29.p, r49.p, r85.p]
def r88 := r87.add 6 2 [r2.p, r86.p]
def r89 := r88.add 6 3 [r37.p, r66.p, r76.p]
def r90 := r89.add 6 2 [r10.p, r88.p]
def r91 := r90.add 12 2 [r26.p, r31.p, r82.p]
def r92 := r91.add 6 3 [r35.p, r49.p, r77.p]
def r93 := r92.add 12 2 [r17.p, r35.p, r90.p]
def r94 := r93.add 6 7 [r38.p, r46.p, r87.p]
def r95 := r94.add 6 2 [r0.p, r36.p, r77.p]
def r96 := r95.add 12 2 [r1.p, r76.p]
def r97 := r96.add 6 3 [r3.p, r14.p, r75.p]
def r98 := r97.add 12 2 [r35.p, r56.p, r76.p]
def r99 := r98.add 12 2 [r43.p, r61.p, r90.p]
def r100 := r99.add 6 3 [r40.p, r97.p]
def r101 := r100.add 6 5 [r28.p, r39.p, r80.p]
def r102 := r101.add 12 2 [r0.p, r39.p, r85.p]
def r103 := r102.add 6 2 [r3.p, r45.p, r101.p]
def r104 := r103.add 6 3 [r21.p, r86.p]
def r105 := r104.add 6 7 [r63.p, r100.p]
def r106 := r105.add 12 2 [r71.p, r87.p]
def r107 := r106.add 6 3 [r31.p, r65.p, r98.p]
def r108 := r107.add 12 6 [r63.p, r96.p]
def r109 := r108.add 6 2 [r40.p, r51.p, r108.p]
def r110 := r109.add 12 6 [r0.p, r46.p, r84.p]
def r111 := r110.add 12 2 [r38.p, r57.p, r89.p]
def r112 := r111.add 6 2 [r22.p, r32.p, r89.p]
def r113 := r112.add 6 6 [r43.p, r65.p, r78.p]
def r114 := r113.add 12 2 [r4.p, r52.p, r84.p]
def r115 := r114.add 6 2 [r31.p, r57.p, r96.p]
def r116 := r115.add 6 2 [r33.p, r43.p, r106.p]
def r117 := r116.add 12 5 [r14.p, r114.p]
def r118 := r117.add 12 2 [r25.p, r60.p, r83.p]
def r119 := r118.add 6 3 [r6.p, r39.p, r83.p]
def r120 := r119.add 6 5 [r88.p, r104.p]
def r121 := r120.add 6 3 [r22.p, r62.p, r78.p]
def r122 := r121.add 12 2 [r14.p, r119.p]
def r123 := r122.add 12 2 [r7.p, r62.p, r115.p]
def r124 := r123.add 6 3 [r9.p, r66.p, r108.p]
def r125 := r124.add 6 5 [r1.p, r43.p, r108.p]
def r126 := r125.add 6 2 [r46.p, r121.p]
def r127 := r126.add 12 2 [r44.p, r106.p]
def r128 := r127.add 6 11 [r13.p, r115.p]
def r129 := r128.add 6 2 [r6.p, r10.p, r78.p]
def r130 := r129.add 12 2 [r39.p, r40.p, r106.p]
def r131 := r130.add 12 2 [r5.p, r54.p, r118.p]
def r132 := r131.add 6 5 [r43.p, r69.p, r85.p]
def r133 := r132.add 6 2 [r29.p, r46.p, r107.p]
def r134 := r133.add 12 2 [r29.p, r61.p, r97.p]
def r135 := r134.add 6 3 [r0.p, r71.p, r76.p]
def r136 := r135.add 12 5 [r31.p, r60.p, r100.p]
def r137 := r136.add 6 3 [r36.p, r51.p, r115.p]
def r138 := r137.add 12 5 [r17.p, r47.p, r116.p]
def r139 := r138.add 12 7 [r7.p, r50.p, r129.p]
def r140 := r139.add 12 2 [r28.p, r55.p, r82.p]
def r141 := r140.add 6 3 [r44.p, r65.p, r134.p]
def r142 := r141.add 12 6 [r38.p, r49.p, r78.p]
def r143 := r142.add 6 13 [r20.p, r60.p, r105.p]
def r144 := r143.add 12 5 [r29.p, r47.p, r112.p]
def r145 := r144.add 12 6 [r5.p, r44.p, r103.p]
def r146 := r145.add 12 2 [r54.p, r67.p, r90.p]
def r147 := r146.add 6 5 [r7.p, r10.p, r127.p]
def r148 := r147.add 6 3 [r16.p, r69.p, r103.p]
def r149 := r148.add 12 5 [r33.p, r144.p]
def r150 := r149.add 6 3 [r1.p, r49.p, r114.p]
def r151 := r150.add 12 7 [r2.p, r24.p, r143.p]
def r152 := r151.add 12 2 [r36.p, r52.p, r121.p]
def r153 := r152.add 12 2 [r14.p, r63.p, r91.p]
def r154 := r153.add 12 2 [r41.p, r51.p, r94.p]
def r155 := r154.add 12 2 [r29.p, r41.p, r123.p]
def r156 := r155.add 6 3 [r55.p, r137.p]
def r157 := r156.add 12 2 [r0.p, r32.p, r109.p]
def r158 := r157.add 12 6 [r36.p, r146.p]
def r159 := r158.add 6 2 [r19.p, r58.p, r139.p]
def r160 := r159.add 6 2 [r33.p, r64.p, r100.p]
def r161 := r160.add 12 2 [r45.p, r145.p]
def r162 := r161.add 12 2 [r17.p, r57.p, r89.p]
def r163 := r162.add 12 2 [r31.p, r57.p, r148.p]
def r164 := r163.add 12 5 [r52.p, r73.p, r96.p]
def r165 := r164.add 6 3 [r22.p, r67.p, r94.p]
def r166 := r165.add 6 3 [r40.p, r54.p, r107.p]
def r167 := r166.add 12 2 [r13.p, r64.p, r103.p]
def r168 := r167.add 6 3 [r7.p, r48.p, r157.p]
def r169 := r168.add 6 3 [r36.p, r70.p, r144.p]
def r170 := r169.add 12 2 [r30.p, r160.p]
def r171 := r170.add 12 2 [r15.p, r62.p, r79.p]
def r172 := r171.add 12 6 [r52.p, r54.p, r117.p]
def r173 := r172.add 12 2 [r26.p, r45.p, r83.p]
def r174 := r173.add 12 2 [r11.p, r159.p]
def r175 := r174.add 6 2 [r12.p, r169.p]
def r176 := r175.add 12 11 [r6.p, r21.p, r158.p]
def r177 := r176.add 6 2 [r24.p, r33.p, r145.p]
def r178 := r177.add 12 2 [r4.p, r51.p, r108.p]
def r179 := r178.add 12 2 [r28.p, r33.p, r127.p]
def r180 := r179.add 6 2 [r8.p, r48.p, r139.p]
def r181 := r180.add 6 3 [r19.p, r172.p]
def r182 := r181.add 12 2 [r4.p, r180.p]
def r183 := r182.add 12 5 [r11.p, r30.p, r84.p]
def r184 := r183.add 12 2 [r19.p, r56.p, r105.p]
def r185 := r184.add 6 2 [r30.p, r51.p, r160.p]
def r186 := r185.add 6 2 [r0.p, r154.p]
def r187 := r186.add 12 6 [r39.p, r73.p, r82.p]
def r188 := r187.add 6 2 [r6.p, r40.p, r144.p]
def r189 := r188.add 6 7 [r24.p, r26.p, r154.p]
def r190 := r189.add 12 7 [r31.p, r55.p, r91.p]
def r191 := r190.add 6 11 [r28.p, r48.p, r131.p]
def r192 := r191.add 6 13 [r29.p, r178.p]
def r193 := r192.add 6 3 [r14.p, r39.p, r154.p]
def r194 := r193.add 6 3 [r30.p, r43.p, r132.p]
def r195 := r194.add 6 3 [r22.p, r39.p, r91.p]
def r196 := r195.add 6 2 [r15.p, r29.p, r194.p]
def r197 := r196.add 6 2 [r60.p, r66.p, r87.p]
def r198 := r197.add 12 2 [r41.p, r181.p]
def r199 := r198.add 12 5 [r23.p, r32.p, r159.p]
def r200 := r199.add 12 6 [r22.p, r162.p]
def r201 := r200.add 12 5 [r2.p, r35.p, r149.p]
def r202 := r201.add 6 3 [r8.p, r49.p, r101.p]
def r203 := r202.add 6 3 [r33.p, r60.p, r136.p]
def r204 := r203.add 6 3 [r4.p, r61.p, r129.p]
def r205 := r204.add 6 2 [r50.p, r60.p, r76.p]
def r206 := r205.add 12 2 [r16.p, r54.p, r122.p]
def r207 := r206.add 6 3 [r4.p, r68.p, r103.p]
def r208 := r207.add 6 2 [r28.p, r65.p, r91.p]
def r209 := r208.add 12 2 [r7.p, r52.p, r142.p]
def r210 := r209.add 12 2 [r41.p, r44.p, r183.p]
def r211 := r210.add 12 2 [r9.p, r58.p, r177.p]
def r212 := r211.add 12 2 [r22.p, r197.p]
def r213 := r212.add 12 5 [r3.p, r70.p, r95.p]
def r214 := r213.add 12 2 [r32.p, r51.p, r172.p]
def r215 := r214.add 12 2 [r37.p, r202.p]
def r216 := r215.add 6 22 [r52.p, r61.p, r117.p]
def r217 := r216.add 6 3 [r2.p, r4.p, r207.p]
def r218 := r217.add 6 2 [r35.p, r45.p, r145.p]
def r219 := r218.add 6 3 [r31.p, r53.p, r182.p]
def r220 := r219.add 12 2 [r16.p, r54.p, r186.p]
def r221 := r220.add 6 3 [r21.p, r67.p, r91.p]
def r222 := r221.add 6 3 [r28.p, r50.p, r125.p]
def r223 := r222.add 12 2 [r6.p, r213.p]
def r224 := r223.add 6 10 [r31.p, r64.p, r177.p]
def r225 := r224.add 6 5 [r24.p, r33.p, r102.p]
def r226 := r225.add 6 5 [r12.p, r35.p, r112.p]
def r227 := r226.add 6 3 [r31.p, r192.p]
def r228 := r227.add 6 5 [r0.p, r25.p, r181.p]
def r229 := r228.add 12 5 [r3.p, r195.p]
def r230 := r229.add 6 3 [r24.p, r217.p]
def r231 := r230.add 6 3 [r3.p, r13.p, r108.p]
def r232 := r231.add 6 3 [r11.p, r178.p]
def r233 := r232.add 6 3 [r27.p, r42.p, r168.p]
def r234 := r233.add 12 2 [r24.p, r39.p, r183.p]
def r235 := r234.add 6 3 [r8.p, r11.p, r231.p]
def r236 := r235.add 6 2 [r41.p, r231.p]
def r237 := r236.add 6 6 [r7.p, r11.p, r146.p]
def r238 := r237.add 12 5 [r0.p, r52.p, r229.p]
def r239 := r238.add 12 2 [r23.p, r68.p, r134.p]
def r240 := r239.add 12 2 [r35.p, r70.p, r78.p]
def r241 := r240.add 12 2 [r13.p, r22.p, r235.p]
def r242 := r241.add 6 3 [r7.p, r60.p, r119.p]
def r243 := r242.add 6 5 [r43.p, r224.p]
def r244 := r243.add 12 5 [r0.p, r232.p]
def r245 := r244.add 6 3 [r9.p, r45.p, r230.p]
def r246 := r245.add 6 3 [r41.p, r59.p, r137.p]
def r247 := r246.add 6 7 [r10.p, r37.p, r99.p]
def r248 := r247.add 12 6 [r20.p, r44.p, r204.p]
def r249 := r248.add 12 10 [r20.p, r59.p, r88.p]
def r250 := r249.add 12 6 [r16.p, r39.p, r94.p]
def r251 := r250.add 6 2 [r42.p, r236.p]
def r252 := r251.add 6 2 [r24.p, r32.p, r122.p]

end CTB

theorem OMA.solution : OMA.R_CarmichaelTotient_carchimaelTotient_bound_R1_H1_R1.H1 := by
  intro S h6 h12
  refine CTB.finish S _ CTB.r252.vals (CTB.r252.ok S h6 h12) ?_
  decide +kernel
