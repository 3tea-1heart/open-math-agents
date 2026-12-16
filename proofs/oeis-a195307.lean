import OMAStatements.S_oeis_a195307

open OMA.S_oeis_a195307
namespace Obl

def ds : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => let l := ds ps; l ++ ((l.map (p * ·)).filter fun d => ps.prod % d != 0)

lemma ds_cover (ps : List ℕ) (hf : ∀ p ∈ ps, Nat.Prime p) {d : ℕ} (hd : d ∣ ps.prod) : d ∈ ds ps := by
  induction ps generalizing d with
  | nil => simpa [ds] using Nat.eq_one_of_dvd_one hd
  | cons p ps ih =>
    have hh {x : ℕ} := @ih (fun q hq => hf q (List.mem_cons_of_mem _ hq)) x
    simp only [ds, List.mem_append, List.mem_filter, List.mem_map, bne_iff_ne]
    by_cases h : d ∣ ps.prod
    · exact Or.inl (hh h)
    · obtain ⟨a,b,ha,hb,hab⟩ := Nat.dvd_mul.mp hd
      rcases ((Nat.dvd_prime (hf p (by simp))).mp ha) with rfl | rfl
      · rw [one_mul] at hab
        exact (h (hab ▸ hb)).elim
      · exact Or.inr ⟨⟨b,hh hb,hab⟩, fun hz => h (Nat.dvd_of_mod_eq_zero hz)⟩

abbrev D (m : ℕ) := ds m.primeFactorsList
lemma cover {m d : ℕ} (hm : 0 < m) (h : d ∣ m) : d ∈ D m := by
  apply ds_cover _ (fun _ hq => Nat.prime_of_mem_primeFactorsList hq)
  simpa [Nat.prod_primeFactorsList hm.ne'] using h

abbrev M := 3983546286720
abbrev ob (t : ℕ) := t * (t+1)
def cand (m : ℕ) := D m ++ (((D m).map (· - 1)).filter fun t => m % t != 0)
lemma cand_cover {m p t : ℕ} (hm : 0 < m) (hp : Nat.Prime p) (ht : ob t ∣ p*m) : t ∈ cand m := by
  rcases em (t ∣ m) with h | h
  · exact List.mem_append_left _ (cover hm h)
  have hpt : p ∣ t := by
    by_contra hn
    exact h ((hp.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left ((dvd_mul_right t _).trans ht))
  have hpn : ¬p ∣ t+1 := fun h' => hp.not_dvd_one ((Nat.dvd_add_iff_right hpt).mpr h')
  have hn := (hp.coprime_iff_not_dvd.mpr hpn).symm.dvd_of_dvd_mul_left ((dvd_mul_left (t+1) t).trans ht)
  apply List.mem_append_right
  simp only [List.mem_filter, List.mem_map, bne_iff_ne]
  exact ⟨⟨t+1,cover hm hn,by omega⟩,fun hz => h (Nat.dvd_of_mod_eq_zero hz)⟩

def key (m t : ℕ) := ob t / (ob t).gcd m
lemma key_dvd {m t q : ℕ} (hm : 0 < m) : key m t ∣ q ↔ ob t ∣ q*m := by
  have hg := Nat.gcd_pos_of_pos_right (ob t) hm
  rw [Nat.mul_comm q, ← Nat.dvd_gcd_mul_iff_dvd_mul]
  unfold key
  conv_rhs => lhs; rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left (ob t) m)]
  exact (Nat.mul_dvd_mul_iff_left hg).symm

def pool (m : ℕ) := (cand m).filter fun t => t != 0 && ob t ≤ M
def keys (m : ℕ) := ((pool m).map (key m)).filter (fun q => q*m ≤ M)
lemma lengths (m p : ℕ) (hp : Nat.Prime p) (hm : m ≤ M) (hk : p*m ≤ M) (l : List ℕ) :
    (l.filter fun t => key m t == 1 || key m t == p).length =
    (((l.map (key m)).filter fun q => q*m ≤ M).count 1) + (((l.map (key m)).filter fun q => q*m ≤ M).count p) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    by_cases h : key m t = 1
    · simp [h,Ne.symm hp.ne_one,hm,ih,Nat.add_right_comm]
    · by_cases h' : key m t = p
      · simp [h',hp.ne_one,hk,ih,Nat.add_assoc]
      · by_cases h'' : key m t * m ≤ M <;> simp [h,h',h'',ih]

lemma upper {m p : ℕ} (hm : 0 < m) (hp : Nat.Prime p) (hk : p*m ≤ M) :
    oblongCount (p*m) ≤ (keys m).count 1 + (keys m).count p := by
  have hpm := Nat.mul_pos hp.pos hm
  have hmM : m ≤ M := le_trans (Nat.le_mul_of_pos_left _ hp.pos) hk
  rw [keys, ← lengths m p hp hmM hk]
  let L := (pool m).filter fun t => key m t == 1 || key m t == p
  refine le_trans (Finset.card_le_card (t := L.toFinset) ?_) (List.toFinset_card_le _)
  intro t ht
  obtain ⟨hr,hd⟩ := Finset.mem_filter.mp ht
  have htpos := (Finset.mem_Icc.mp hr).1
  have hot := Nat.le_of_dvd hpm hd
  have hkp := (key_dvd hm).mpr hd
  simpa only [L,List.mem_toFinset,List.mem_filter,pool,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] using
    And.intro (And.intro (cand_cover hm hp hd) (And.intro (by omega : t ≠ 0) (le_trans hot hk))) ((Nat.dvd_prime hp).mp hkp)

def low (n : ℕ) := (((D n).filter fun t => t != 0 && n % (ob t) == 0).toFinset).card
lemma low_le {n : ℕ} (hn : 0 < n) : low n ≤ oblongCount n := by
  apply Finset.card_le_card
  intro t h
  simp only [List.mem_toFinset,List.mem_filter,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  have hdiv := Nat.dvd_of_mod_eq_zero h.2.2
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.le_of_dvd hn ((dvd_mul_right t _).trans hdiv)⟩,hdiv⟩

def tbl : List (ℕ × ℕ) := [(1,0),(2,1),(6,2),(12,3),(60,5),(180,6),(360,7),(420,8),(840,9),(1260,10),(2520,12),(5040,13),(13860,14),(27720,17),(55440,18),(83160,19),(166320,20),(277200,21),(360360,24),(720720,26),(1081080,27),(2162160,29),(2827440,30),(4324320,32),(6126120,34),(12252240,39),(24504480,40),(36756720,44),(73513440,47),(147026880,49),(183783600,50),(232792560,52),(367567200,54),(465585120,55),(698377680,58),(1163962800,62),(1396755360,63),(2327925600,66),(3491888400,69),(5354228880,72),(6983776800,75),(10708457760,76),(13967553600,78),(16062686640,80),(26771144400,84),(32125373280,86),(53542288800,89),(64250746560,90),(80313433200,93),(107084577600,94),(160626866400,100),(321253732800,106),(481880599200,107),(642507465600,109),(931635825120,112),(963761198400,113),(1552726375200,116),(1863271650240,117),(2248776129600,119),(2329089562800,121),(3105452750400,122)]

def walk (g : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _ => false
  | d+1, lo, hi, l => l.isEmpty || g lo l.length || if hi ≤ lo+1 then !decide lo.Prime else
    let mid := (lo+hi)/2
    walk g d lo mid (l.filter (· < mid)) && walk g d mid hi (l.filter (mid ≤ ·))
lemma cnt_filt (f : ℕ → Bool) (p : ℕ) (h : f p) (l : List ℕ) : (l.filter f).count p = l.count p := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases hx : f x <;> by_cases he : x = p <;> simp_all
lemma walk_spec (g : ℕ → ℕ → Bool) {p : ℕ} (hp : p.Prime) (d lo hi : ℕ) (l : List ℕ)
    (h : walk g d lo hi l = true) (hl : p ∈ l) (hlo : lo ≤ p) (hhi : p < hi) :
    ∃ a v, a ≤ p ∧ l.count p ≤ v ∧ g a v = true := by
  induction d generalizing lo hi l with
  | zero => simp [walk] at h
  | succ d ih =>
    simp only [walk,Bool.or_eq_true,List.isEmpty_iff] at h
    rcases h with (he | hg) | h
    · subst l; simp at hl
    · exact ⟨lo,l.length,hlo,List.count_le_length,hg⟩
    split at h
    · obtain rfl : lo = p := by omega
      simp [hp] at h
    · let mid := (lo+hi)/2
      obtain ⟨hlw,hrw⟩ := Bool.and_eq_true_iff.mp h
      by_cases hh : p < mid
      · have := ih lo mid (l.filter (· < mid)) hlw (by simp [hl,hh]) hlo hh
        rwa [cnt_filt _ _ (by simpa using hh)] at this
      · have hh' : mid ≤ p := by omega
        have := ih mid hi (l.filter (mid ≤ ·)) hrw (by simp [hl,hh']) hh' hhi
        rwa [cnt_filt _ _ (by simpa using hh')] at this

def pass (m s a v : ℕ) := tbl.any fun z => z.1 ≤ a*m && s+v ≤ z.2
def row (m s : ℕ) := let ks := keys m
  decide (ks.count 1 ≤ s) && walk (pass m s) 45 2 (M/m+1) (ks.filter (· != 1))
def ok (z : ℕ × ℕ) := decide (0 < z.1 ∧ z.2 < 123 ∧ z.2 ≤ low z.1) && row z.1 z.2
lemma cons_ok {a : ℕ × ℕ} {l : List (ℕ × ℕ)} (h : ok a = true) (hh : l.all ok = true) : (a::l).all ok = true := by simp [h,hh]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma table_ok : tbl.all ok = true := by
  iterate 61 (refine cons_ok ?_ ?_; rotate_left)
  · rfl
  all_goals decide +kernel

lemma closure (H : ∀ k : ℕ, 1 < k → IsRecord k → ∃ p m, Nat.Prime p ∧ k = p*m ∧ IsRecord m) (k : ℕ) :
    k ≤ M → IsRecord k → ∃ s, (k,s) ∈ tbl ∧ oblongCount k ≤ s := by
  have facts {a s : ℕ} (h : (a,s) ∈ tbl) := List.all_eq_true.mp table_ok _ h
  simp only [ok,row,Bool.and_eq_true,decide_eq_true_eq] at facts
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hr
    rcases le_or_gt k 1 with hl | hl
    · have := hr.1
      obtain rfl : k = 1 := by omega
      exact ⟨0,by decide,by decide⟩
    obtain ⟨p,m,hp,rfl,hm⟩ := H k hl hr
    have hlt : m < p*m := lt_mul_of_one_lt_left hm.1 hp.one_lt
    obtain ⟨s,hs,_⟩ := ih m hlt (le_trans hlt.le hk) hm
    obtain ⟨⟨_,_,hlo⟩,hb,hall⟩ := facts hs
    have hu := upper hm.1 hp hk
    have hpMem : p ∈ keys m := by
      by_contra hn
      have h0 := List.count_eq_zero_of_not_mem hn
      have hlt' := hr.2 m hm.1 hlt
      have hmn := low_le hm.1
      omega
    have hhi : p < M/m+1 := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hm.1).mpr hk)
    obtain ⟨a,v,ha,hv,hpass⟩ := walk_spec (pass m s) hp 45 2 _ _ hall (by simp [hpMem,hp.ne_one]) hp.two_le hhi
    rw [cnt_filt _ p (by simpa using hp.ne_one)] at hv
    simp only [pass,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hpass
    obtain ⟨⟨b,c⟩,hy,hb',hc⟩ := hpass
    have hbk : b ≤ p*m := le_trans hb' (Nat.mul_le_mul_right _ ha)
    have hkc : oblongCount (p*m) ≤ c := hu.trans ((Nat.add_le_add hb hv).trans hc)
    rcases hbk.eq_or_lt with he | hlt'
    · exact ⟨c,he ▸ hy,hkc⟩
    · obtain ⟨⟨hpos,_,hca⟩,_⟩ := facts hy
      have hbad := hr.2 b hpos hlt'
      exact (not_lt_of_ge (hkc.trans (hca.trans (low_le hpos))) hbad).elim

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma witness : 123 ≤ low M := by decide +kernel
end Obl
open Obl

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a195307.main) := by
  intro H
  have H' : ∀ k : ℕ, 1 < k → IsRecord k → ∃ p m, Nat.Prime p ∧ k = p*m ∧ IsRecord m := by
    intro k hk hr
    obtain ⟨p,hp,hd,hrec⟩ := H k hk hr
    exact ⟨p,k/p,hp,by rw [Nat.mul_comm p, Nat.div_mul_cancel hd],hrec⟩
  classical
  have ex : ∃ k, 0 < k ∧ 123 ≤ oblongCount k := ⟨M,by decide,witness.trans (low_le (by decide))⟩
  have spec := Nat.find_spec ex
  have hn : Nat.find ex ≤ M := Nat.find_min' ex ⟨by decide,witness.trans (low_le (by decide))⟩
  have hr : IsRecord (Nat.find ex) := by
    refine ⟨spec.1,fun i hi hlt => ?_⟩
    have nh := Nat.find_min ex hlt
    have hne : ¬ 123 ≤ oblongCount i := fun h => nh ⟨hi,h⟩
    exact lt_of_lt_of_le (Nat.lt_of_not_ge hne) spec.2
  obtain ⟨s,hs,hu⟩ := closure H' _ hn hr
  have hf := List.all_eq_true.mp table_ok _ hs
  have hlt : s < 123 := (of_decide_eq_true (Bool.and_eq_true_iff.mp hf).1).2.1
  exact (not_lt_of_ge (spec.2.trans hu)) hlt