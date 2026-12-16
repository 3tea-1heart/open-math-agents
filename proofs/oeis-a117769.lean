import OMAStatements.S_oeis_a117769
import Mathlib.Tactic.Eval

namespace LT
open OMA.S_oeis_a117769

def Q := 458723083203
def M := Q*100000
def good : List ℕ := [1,2,3,5,8,21,144]
def v5 (x : ℕ) := x%10*(x/10%10)*(x/100%10)*(x/1000%10)*(x/10000%10)
def row (x g : ℕ) := (g / v5 x, (9*(x/100000)+1)*100000%Q)
def rows (x : ℕ) := (good.filter fun g => g % v5 x == 0).map (row x)
def collect : ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, _, l => l
  | n+1, x,y,l => collect n y ((x+y)%M) ((rows x).foldl (fun acc t => acc.insert t) l)
def tab : List (ℕ × ℕ) := eval% collect 150000 2 1 []
def ok (x : ℕ) := let v := v5 x; if v == 0 || v > 144 then true else (rows x).all tab.contains
def adv : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,a,b => (a,b)
  | n+1,a,b => adv n b ((a+b)%M)
def starts : List (ℕ × ℕ) := eval% ((List.range 300).foldl (fun l _ => (adv 500 l.head!.1 l.head!.2)::l) [(2,1)]).tail
def scan : ℕ → ℕ → ℕ → Bool
  | 0,a,b => starts.contains (a,b)
  | n+1,a,b => ok a && scan n b ((a+b)%M)
lemma allCons {α : Type} {P : α → Bool} {x : α} {xs : List α} (h : P x = true) (hs : xs.all P = true) : (x::xs).all P = true := by simp [h,hs]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma scanAll : starts.all (fun (a,b) => scan 500 a b) = true := by
  unfold starts
  repeat' refine allCons (by decide +kernel) ?_
  rfl

def powers : List ℕ := eval% (List.range 30).map (fun k => 10^k%Q)
def digs : List ℕ := [2,3,4,5,6,7,8,9]
def pats : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | f+1, g, lo => if g == 1 then [[1]] else (digs.filter (fun d => g % d == 0 && lo ≤ d)).flatMap fun d => (pats f (g/d) d).map ((9*(d-1)) :: ·)
def sums : List ℕ → ℕ → List ℕ
  | [], r => [r]
  | w::ws, r => powers.flatMap (fun p => sums ws ((r+w*p)%Q))
def allS (P : ℕ → Bool) : List ℕ → ℕ → Bool
  | [], r => P r
  | w::ws, r => powers.all fun p => allS P ws ((r+w*p)%Q)
def pack (ws : List ℕ) (m : ℕ) := (sums ws 0).foldl (fun a x => a ||| (1 <<< (x%m))) 0
def keys : List (List ℕ) := eval% ((tab.flatMap fun t => (pats 8 t.1 2).map (fun ws => ws.take ((ws.length+1)/2)))).eraseDups
def ms : List ℕ := [65521,65519,65497,65479,65449,65447,65437,65423,65419,65413]
def forest : List (List ℕ × List (ℕ × ℕ)) := eval% keys.map (fun ws => (ws,ms.map fun m => (m, pack ws m)))
def mem (ws : List ℕ) (v : ℕ) := ((forest.lookup ws).getD []).all (fun (m,b) => b.testBit (v%m))
def chk (ws : List ℕ) (r : ℕ) := let k := (ws.length+1)/2; keys.contains (ws.take k) && allS (fun t => !mem (ws.take k) ((Q+r-t)%Q)) (ws.drop k) 0
def rowOK (t : ℕ × ℕ) := (pats 8 t.1 2).all (fun ws => chk ws t.2)
def chunks : List (List (ℕ × ℕ)) := eval% tab.toChunks 20
set_option maxHeartbeats 0 in
set_option maxRecDepth 3000 in
lemma rightAll : chunks.all (fun l => l.all rowOK) = true := by
  unfold chunks
  repeat' refine allCons (by decide +kernel) ?_
  rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 3000 in
lemma leftAll : keys.all (fun ws => allS (mem ws) ws 0) = true := by
  unfold keys
  repeat' refine allCons (by decide +kernel) ?_
  rfl

lemma copProd {p : ℕ} (ds : List ℕ) (h : ∀ d ∈ ds, p.Coprime d) : p.Coprime ds.prod := by
  induction ds with
  | nil => simp
  | cons a l ih => simpa [List.prod_cons, Nat.coprime_mul_iff_right] using And.intro (h a (by simp)) (ih (fun d hd => h d (by simp [hd])))
lemma badDiv {ds : List ℕ} (h : ∀ d ∈ ds, 0 < d ∧ d < 10) {p : ℕ} (hc : p.Coprime 2520) (hp : p ∣ ds.prod) : p = 1 := by
  have h1 : ∀ d ∈ ds, p.Coprime d := by
    intro d hd
    have ⟨hpos, hlt⟩ := h d hd
    apply hc.of_dvd_right
    interval_cases d <;> decide
  have hc' := copProd ds h1
  simpa [Nat.Coprime, Nat.gcd_eq_left hp] using hc'
def hard (i : ℕ) := Nat.fib i / (Nat.fib i).gcd (2520^50)
lemma fibGood {ds : List ℕ} (h : ∀ d ∈ ds, 0 < d ∧ d < 10) (m : ℕ) (hm : Nat.fib m ∣ ds.prod) (hz : 0 ∉ ds) : m ≤ 12 ∧ Nat.fib m ∈ good := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have h0 : m ≠ 0 := by rintro rfl; simp [hz] at hm
    by_cases hs : Nat.Coprime m 120
    · have hc : (Nat.fib m).Coprime (Nat.fib 120) := by simp [Nat.Coprime, ← Nat.fib_gcd, hs.gcd_eq_one]
      have h' := badDiv h (hc.of_dvd_right (by decide : 2520 ∣ Nat.fib 120)) hm
      refine ⟨?_, by rw [h']; decide⟩
      by_contra! hlarge
      have hle := Nat.fib_mono (show 4 ≤ m by omega)
      rw [h'] at hle
      exact (by decide : ¬ Nat.fib 4 ≤ 1) hle
    · have hex : ∃ p : ℕ, (p = 2 ∨ p = 3 ∨ p = 5) ∧ p ∣ m := by
        by_contra! hn
        have h2 := hn 2 (Or.inl rfl)
        have h3 := hn 3 (Or.inr (Or.inl rfl))
        have h5 := hn 5 (Or.inr (Or.inr rfl))
        apply hs
        change m.Coprime (2*(2*(2*(3*5))))
        simp only [Nat.coprime_mul_iff_right]
        have h2' := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
        have h3' := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
        have h5' := ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h5).symm
        exact ⟨h2', h2', h2', h3', h5'⟩
      obtain ⟨p, hp, k, rfl⟩ := hex
      have hk : k < p * k := by rcases hp with rfl|rfl|rfl <;> omega
      have hsm := (ih k hk ((Nat.fib_dvd _ _ (dvd_mul_left k p)).trans hm)).1
      have hbound : p*k < 61 := by rcases hp with rfl|rfl|rfl <;> omega
      have ht : ∀ i : Fin 61, 0 < i.val → (i.val ≤ 12 ∧ Nat.fib i.val ∈ good) ∨ (1 < hard i.val ∧ Nat.Coprime (hard i.val) 2520 ∧ hard i.val ∣ Nat.fib i.val) := by decide
      rcases ht ⟨_, hbound⟩ (Nat.pos_of_ne_zero h0) with H|⟨hq,hc,hd⟩
      · exact H
      · have := badDiv h hc (hd.trans hm)
        omega

def S (k : ℕ) := lucas k % M
lemma recS (k : ℕ) : (S k + S (k+1))%M = S (k+2) := by simp [S,lucas,Nat.add_mod,Nat.add_comm]
lemma scanSound (k n : ℕ) (h : scan n (S k) (S (k+1)) = true) : (S (k+n), S (k+n+1)) ∈ starts ∧ ∀ i < n, ok (S (k+i)) = true := by
  induction n generalizing k with
  | zero => simpa [scan] using h
  | succ n ih =>
    simp only [scan, Bool.and_eq_true,recS] at h
    obtain ⟨ha,hb⟩ := ih (k+1) h.2
    refine ⟨by simpa only [show k + 1 + n = k + (n+1) by omega] using ha, ?_⟩
    rintro (_|i) hi
    · exact h.1
    · simpa only [show k+1+i = k+(i+1) by omega] using hb i (by omega)
lemma allOK (k : ℕ) : ok (S k) = true := by
  have hi (j : ℕ) : (S (500*j), S (500*j+1)) ∈ starts := by
    induction j with
    | zero => exact (by decide : (2,1) ∈ starts)
    | succ j ih => exact (scanSound _ _ (List.all_eq_true.mp scanAll _ ih)).1
  have := (scanSound _ _ (List.all_eq_true.mp scanAll _ (hi (k/500)))).2 (k%500) (Nat.mod_lt _ (by decide))
  rwa [Nat.add_comm, Nat.mod_add_div] at this
lemma split5 (x : ℕ) (h : 100000 ≤ x) : (Nat.digits 10 x).prod = v5 x * (Nat.digits 10 (x/100000)).prod := by
  have hh (k : ℕ) (hk : k ≠ 0) : (Nat.digits 10 k).prod = k%10*(Nat.digits 10 (k/10)).prod := by rw [Nat.digits_eq_cons_digits_div (by decide) hk,List.prod_cons]
  rw [hh x (by omega),hh (x/10) (by omega),Nat.div_div_eq_div_mul,hh (x/100) (by omega),Nat.div_div_eq_div_mul,hh (x/1000) (by omega),Nat.div_div_eq_div_mul,hh (x/10000) (by omega),Nat.div_div_eq_div_mul]
  simp only [v5, Nat.mul_assoc]
lemma rowFrom (x g : ℕ) (hg : g ∈ good) (ho : ok (x%M) = true) (he : g = v5 x * (Nat.digits 10 (x/100000)).prod) : row x g ∈ tab := by
  have hg' : 0 < g ∧ g ≤ 144 := by simp [good] at hg; omega
  have hv : 0 < v5 x := by by_contra! hz; rw [show v5 x = 0 by omega,Nat.zero_mul] at he; omega
  have hv' : v5 x ≤ 144 := by have := Nat.le_of_dvd hg'.1 (show v5 x ∣ g from ⟨_,he⟩); omega
  have hvM : v5 (x%M) = v5 x := by
    unfold v5
    repeat' apply congrArg₂ Nat.mul
    all_goals unfold M Q; omega
  have hq : x%M/100000 = x/100000%Q := by unfold M Q; omega
  have hrM : row (x%M) g = row x g := by
    unfold row
    rw [hvM,hq]
    apply congrArg (Prod.mk (g / v5 x))
    exact ((((Nat.mod_modEq (x/100000) Q).mul_left 9).add_right 1).mul_right 100000)
  have hmod : g % v5 x = 0 := Nat.mod_eq_zero_of_dvd ⟨_,he⟩
  have hf : (v5 (x%M) == 0 || decide (v5 (x%M) > 144)) = false := by simp [hvM,Nat.ne_of_gt hv,not_lt_of_ge hv']
  unfold ok at ho
  simp only [hf, Bool.false_eq_true, ↓reduceIte] at ho
  rw [← hrM]
  exact List.contains_iff_mem.mp (List.all_eq_true.mp ho _ (List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨hg,by simp [hvM,hmod]⟩,rfl⟩))
lemma large {n : ℕ} (h : 18 < lucas n) (hg : (Nat.digits 10 (lucas n)).prod ∈ good) : 100000 ≤ lucas n := by
  have hm : Monotone (fun k => lucas (k+1)) := monotone_nat_of_le_succ (fun k => by change lucas (k+1) ≤ lucas (k+1) + lucas k; omega)
  by_cases hn : n < 24
  · have hv : ∀ i : Fin 24, 18 < lucas i.val → (Nat.digits 10 (lucas i.val)).prod ∉ good := by decide
    exact False.elim (hv ⟨n,hn⟩ h hg)
  · have hh : lucas 24 ≤ lucas (n-1+1) := hm (show 23 ≤ n-1 by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hh
    exact le_trans (by decide : 100000 ≤ lucas 24) hh

lemma powerIn (k : ℕ) : 10^k%Q ∈ powers := by
  rw [show powers = (List.range 30).map (fun k => 10^k%Q) by decide]
  apply List.mem_map.mpr
  refine ⟨k%30, List.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
  have h : 10^30 ≡ 1 [MOD Q] := by decide
  have h1 := ((Nat.ModEq.refl (10^(k%30))).mul (h.pow (k/30)))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at h1
  exact h1.symm
abbrev Entry := ℕ × ℕ
def weight (x : Entry) : Entry := (9*(x.1-1),x.2)
def total (xs : List Entry) := (xs.map (fun p => p.1*p.2)).sum
def expan (ds : List ℕ) (k : ℕ) : List Entry := match ds with
  | [] => []
  | d::l => if d == 1 then expan l (k+1) else (d,10^k)::expan l (k+1)
lemma expand_ok (ds : List ℕ) (hh : ∀ d ∈ ds, 0 < d ∧ d < 10) (k : ℕ) :
    (∀ x ∈ expan ds k, (2 ≤ x.1 ∧ x.1 < 10) ∧ x.2%Q ∈ powers) ∧
    ((expan ds k).map Prod.fst).prod = ds.prod ∧
    total ((expan ds k).map weight) + 10^(k+ds.length) = 10^k*(9*Nat.ofDigits 10 ds + 1) := by
  induction ds generalizing k with
  | nil => simp [expan,total,Nat.ofDigits]
  | cons d ds ih =>
    have ⟨hd, hd'⟩ := hh d (by simp)
    obtain ⟨hxs,hprod,hsum⟩ := ih (fun d hd => hh d (by simp [hd])) (k+1)
    simp only [List.length_cons, show k + (ds.length + 1) = k+1+ds.length by omega]
    rw [Nat.ofDigits_cons]
    by_cases he : d = 1
    · subst d
      refine ⟨by simpa [expan] using hxs, by simpa [expan] using hprod, ?_⟩
      simp only [expan, beq_self_eq_true, ↓reduceIte, hsum, pow_succ]
      ring
    · have h1 : d - 1 + 1 = d := by omega
      simp only [expan, beq_iff_eq, he, ↓reduceIte, List.map_cons, List.prod_cons, hprod]
      refine ⟨?_, trivial, ?_⟩
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨⟨⟨by omega, hd'⟩,powerIn k⟩, hxs⟩
      · change 9*(d-1)*10^k + total _ + _ = _
        rw [Nat.add_assoc, hsum, pow_succ]
        nth_rw 2 [← h1]
        ring
lemma patmem (xs : List Entry) {f lo : ℕ} (hlen : xs.length < f)
    (hh : ∀ x ∈ xs, (2 ≤ x.1 ∧ x.1 < 10) ∧ lo ≤ x.1)
    (hs : xs.Pairwise (fun x y => x.1 ≤ y.1)) : (xs.map (fun x => 9*(x.1-1))) ++ [1] ∈ pats f (xs.map Prod.fst).prod lo := by
  induction xs generalizing f lo with
  | nil => cases f <;> simp_all [pats]
  | cons x xs ih =>
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show f ≠ 0 by omega)
    have ⟨⟨h2,h10⟩, hlo⟩ := hh x (by simp)
    have hd : x.1 ∈ digs := by simp [digs]; omega
    have hp : 0 < (xs.map Prod.fst).prod := by
      apply List.prod_pos
      intro d hm
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
      have := (hh y (by simp [hy])).1.1
      omega
    have hne : x.1 * (xs.map Prod.fst).prod ≠ 1 := by nlinarith
    simp only [List.map_cons, List.prod_cons, pats, beq_iff_eq, hne, ↓reduceIte, List.cons_append]
    apply List.mem_flatMap.mpr
    refine ⟨x.1, by simp [hd, hlo], List.mem_map.mpr ⟨_, ?_, rfl⟩⟩
    rw [Nat.mul_div_cancel_left _ (by omega : 0 < x.1)]
    apply ih (by simpa using hlen) (fun y hy => ⟨(hh y (by simp [hy])).1,(List.pairwise_cons.mp hs).1 y hy⟩) (List.pairwise_cons.mp hs).2
lemma lower (xs : List Entry) (h : ∀ x ∈ xs, 2 ≤ x.1) : 2^xs.length ≤ (xs.map Prod.fst).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons,List.map_cons,List.prod_cons,pow_succ]
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))
lemma build (x g : ℕ) (hg : g ∈ good) (he : g = v5 x * (Nat.digits 10 (x/100000)).prod) : ∃ z : List Entry, (∀ t ∈ z, t.2%Q ∈ powers) ∧ (z.map Prod.fst) ∈ pats 8 (row x g).1 2 ∧ total z % Q = (row x g).2 := by
  let ds := Nat.digits 10 (x/100000)
  change g = v5 x * ds.prod at he
  have hg' : 0 < g ∧ g ≤ 144 := by simp [good] at hg; omega
  have hp : 0 < ds.prod := by by_contra! h; rw [show ds.prod = 0 by omega, Nat.mul_zero] at he; omega
  have hv : 0 < v5 x := by by_contra! h; rw [show v5 x = 0 by omega, Nat.zero_mul] at he; omega
  have hb : ds.prod ≤ 144 := le_trans (Nat.le_of_dvd hg'.1 (show ds.prod ∣ g from he ▸ dvd_mul_left _ _)) hg'.2
  have hh : ∀ d ∈ ds, 0 < d ∧ d < 10 := by
    intro d hd
    refine ⟨?_, Nat.digits_lt_base (by decide) hd⟩
    by_contra! hz
    have h0 : 0 ∈ ds := (show d = 0 by omega) ▸ hd
    have := List.prod_eq_zero h0
    omega
  obtain ⟨hxs, hprod, hsum⟩ := expand_ok ds hh 5
  let ys := (expan ds 5).mergeSort (fun a b => decide (a.1 ≤ b.1))
  have hperm : ys.Perm (expan ds 5) := List.mergeSort_perm ..
  have hys (y) (hy : y ∈ ys) := hxs y (hperm.mem_iff.mp hy)
  have hpy : (ys.map Prod.fst).prod = ds.prod := (hperm.map _).prod_eq.trans hprod
  have hlen : ys.length < 8 := by
    have := lower ys (fun y hy => (hys y hy).1.1)
    by_contra! hw
    have h8 := Nat.pow_le_pow_right (by decide : 0 < 2) hw
    omega
  have hsort : ys.Pairwise (fun a b => a.1 ≤ b.1) := by
    simpa [ys] using List.pairwise_mergeSort (le := fun (a b : Entry) => decide (a.1 ≤ b.1)) (by simp; omega) (by simp; omega) (expan ds 5)
  have hpat := patmem ys (lo := 2) hlen (fun y hy => ⟨(hys y hy).1,(hys y hy).1.1⟩) hsort
  refine ⟨ys.map weight ++ [(1,10^(5+ds.length))], ?_, ?_, ?_⟩
  · intro y hy
    rcases List.mem_append.mp hy with hy|hy
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
      exact (hys t ht).2
    · obtain rfl := List.mem_singleton.mp hy
      exact powerIn _
  · rw [hpy] at hpat
    simpa [row,he,Nat.mul_div_cancel_left _ hv,List.map_map,Function.comp_def,weight] using hpat
  · have heq := ((hperm.map weight).map (fun (p : Entry) => p.1*p.2)).sum_eq
    change total (ys.map weight) = total ((expan ds 5).map weight) at heq
    simp only [total, List.map_append, List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.one_mul]
    change (total (ys.map weight) + _)%Q = _
    rw [heq, hsum, show Nat.ofDigits 10 ds = x/100000 from Nat.ofDigits_digits ..]
    change (100000*(9*(x/100000)+1))%Q = ((9*(x/100000)+1)*100000)%Q
    rw [Nat.mul_comm 100000]
lemma evalAll (xs : List Entry) (h : ∀ x ∈ xs, x.2%Q ∈ powers) {P : ℕ → Bool} {r : ℕ} (hr : r < Q) (hp : allS P (xs.map Prod.fst) r = true) : P ((r+total xs)%Q) = true := by
  induction xs generalizing r with
  | nil => simpa [allS,total,Nat.mod_eq_of_lt hr] using hp
  | cons x xs ih =>
    have h1 := List.all_eq_true.mp hp (x.2%Q) (h x (by simp))
    have h2 := ih (fun y hy => h y (by simp [hy])) (Nat.mod_lt _ (by decide : 0 < Q)) h1
    apply Eq.subst (motive := fun z => P z = true) _ h2
    change ((r+x.1*(x.2%Q))%Q+total xs)%Q = (r+(x.1*x.2+total xs))%Q
    rw [Nat.mod_add_mod, ← Nat.add_assoc]
    exact (((Nat.mod_modEq x.2 Q).mul_left x.1).add_left r).add_right _
lemma exclusion (z : List Entry) (w : List ℕ) (r : ℕ) (hw : w = z.map Prod.fst) (hz : ∀ x ∈ z, x.2%Q ∈ powers) (hr : total z%Q = r) (H : chk w r = true) : False := by
  let k := (w.length+1)/2
  unfold chk at H
  simp only [Bool.and_eq_true] at H
  obtain ⟨hl,hr'⟩ := H
  have hl' := List.all_eq_true.mp leftAll _ (List.contains_iff_mem.mp hl)
  have ha := @evalAll (z.take k) (fun x hx => hz x (List.mem_of_mem_take hx)) (mem (w.take k)) 0 (by decide) (by simpa [hw,k] using hl')
  have hb := @evalAll (z.drop k) (fun x hx => hz x (List.mem_of_mem_drop hx)) (fun t => !mem (w.take k) ((Q+r-t)%Q)) 0 (by decide) (by simpa [hw,k] using hr')
  have ht : total (z.take k) + total (z.drop k) = total z := by simp [total, ← List.sum_append, ← List.map_append]
  simp only [zero_add,Bool.not_eq_true'] at ha hb
  have hr1 : (Q+r-total (z.drop k)%Q)%Q = total (z.take k)%Q := by rw [← hr, ← ht,Nat.add_mod (total (z.take k))]; unfold Q; omega
  rw [hr1] at hb
  simp_all
set_option maxRecDepth 5000 in
lemma rowPass {t : ℕ × ℕ} (ht : t ∈ tab) : rowOK t = true := by
  have he : chunks.flatten = tab := by decide
  rw [← he] at ht
  obtain ⟨l,hl,ht⟩ := List.mem_flatten.mp ht
  exact List.all_eq_true.mp (List.all_eq_true.mp rightAll l hl) t ht
end LT

open LT OMA.S_oeis_a117769

theorem OMA.solution : type_of% @OMA.S_oeis_a117769.main := by
  intro n h hf
  obtain ⟨m,he⟩ := hf
  by_contra hz
  have hh : ∀ d ∈ Nat.digits 10 (lucas n), 0 < d ∧ d < 10 := fun d hd => ⟨Nat.pos_of_ne_zero (fun he => hz (he ▸ hd)), Nat.digits_lt_base (by decide) hd⟩
  have hg := (fibGood hh m (dvd_of_eq he.symm) hz).2
  rw [← he] at hg
  have hh5 := split5 _ (large h hg)
  have ht := rowFrom _ _ hg (allOK n) hh5
  obtain ⟨z,hz',hpat,hr⟩ := build _ _ hg hh5
  exact exclusion z _ _ rfl hz' hr (List.all_eq_true.mp (rowPass ht) _ hpat)
