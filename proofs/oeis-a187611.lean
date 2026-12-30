import OMAStatements.S_oeis_a187611

open OMA.S_oeis_a187611 Finset PowerSeries
private abbrev Pt := ℤ × ℤ

-- Generate paths from a fixed start. Distinct branches have different
-- second squares, so the list counts each path only once.
private def walks : ℕ → Pt → List (List Pt)
  | 0,z => [[z]]
  | k+1,z => (moves.flatMap fun d => walks k (z+d)).map (z :: ·)

private lemma shape {k : ℕ} {z : Pt} {l : List Pt} (h : l ∈ walks k z) :
    l.head? = some z ∧ l.length = k+1 := by
  induction k generalizing z l with
  | zero => simp [walks] at h; simp [h]
  | succ k ih =>
    simp only [walks,List.mem_map,List.mem_flatMap] at h
    obtain ⟨l,⟨d,_,hd⟩,rfl⟩ := h
    simp [(ih hd).2]

private lemma unique (k : ℕ) (z : Pt) : (walks k z).Nodup := by
  induction k generalizing z with
  | zero => simp [walks]
  | succ k ih =>
    rw [walks]
    apply List.Nodup.map (fun _ _ h => (List.cons.inj h).2)
    refine List.nodup_flatMap.mpr ⟨fun _ _ => ih _,(show moves.Nodup by decide).imp ?_⟩
    intro d e h l u v
    exact h (add_left_cancel (Option.some.inj ((shape u).1.symm.trans (shape v).1)))

private lemma path {k : ℕ} (f : Fin (k+1) → Pt) (z : Pt) :
    List.ofFn f ∈ walks k z ↔ f 0 = z ∧ ∀ i : Fin k, f i.succ - f i.castSucc ∈ moves := by
  induction k generalizing z with
  | zero => simp [walks,List.ofFn_succ]
  | succ k ih =>
    rw [walks,List.ofFn_succ,Fin.forall_fin_succ]
    simp only [List.mem_map,List.mem_flatMap,List.cons.injEq]
    constructor
    · rintro ⟨_,⟨d,h,u⟩,e,rfl⟩
      obtain ⟨g,w⟩ := (ih (fun i => f i.succ) _).mp u
      refine ⟨e.symm,?_,w⟩
      change f (Fin.succ 0) - f 0 ∈ moves
      rw [g,← e,add_sub_cancel_left]
      exact h
    · rintro ⟨e,h,u⟩
      subst z
      exact ⟨_,⟨_,h,(ih _ _).mpr ⟨by simp,u⟩⟩,rfl,rfl⟩

private def shapes := (walks 6 0).filter fun l => decide l.Nodup

private noncomputable def band (n : ℕ) (l : List ℤ) :=
  Ico (-l.foldr min 0) ((n:ℤ)-l.foldr max 0)
private def span (l : List ℤ) := (l.foldr max 0 - l.foldr min 0).toNat
private noncomputable def tourBox (n : ℕ) (l : List Pt) :=
  band n (l.map Prod.fst) ×ˢ band n (l.map Prod.snd)

private lemma sizeBand (n : ℕ) (l : List ℤ) : (band n l).card = n-span l := by
  have h : l.foldr min 0 ≤ l.foldr max 0 := by
    induction l with
    | nil => simp
    | cons a l _ => simp
  rw [band,Int.card_Ico,span]
  omega

private lemma inBand (n : ℕ) (l : List ℤ) (x : ℤ) :
    x ∈ band n l ↔ (0≤x ∧ x<n) ∧ ∀ y∈l,0≤y+x ∧ y+x<n := by
  rw [band,mem_Ico]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons,List.forall_mem_cons]
    grind

private def normed {n : ℕ} (p : Fin 7 → Fin n × Fin n) :=
  List.ofFn fun i => toZ (p i) - toZ (p 0)

private lemma inj {n : ℕ} : Function.Injective (@toZ n) := by
  rintro ⟨x,y⟩ ⟨u,v⟩
  simp [OMA.S_oeis_a187611.toZ,Fin.ext_iff]

private lemma tours {n : ℕ} (p : Fin 7 → Fin n × Fin n) :
    IsTour n 7 p ↔ normed p ∈ shapes := by
  simp only [normed,shapes,List.mem_filter,decide_eq_true_eq,path,List.nodup_ofFn,
    sub_self,sub_sub_sub_cancel_right,true_and]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨fun i => g i.castSucc i.succ (by simp),fun i j e => h (inj (by simpa using e))⟩
  · rintro ⟨h,g⟩
    refine ⟨fun i j e => g (by simp [e]),fun i j e => ?_⟩
    have hi : i.val < 6 := by omega
    rw [show j=(⟨i,hi⟩ : Fin 6).succ by ext; simp [e]]
    exact h _

private def inside (n : ℕ) (z : Pt) := (0≤z.1 ∧ z.1<n) ∧ (0≤z.2 ∧ z.2<n)
private lemma inBox (n : ℕ) (f : Fin 7 → Pt) (z : Pt) :
    z ∈ tourBox n (List.ofFn f) ↔ inside n z ∧ ∀ i,inside n (f i+z) := by
  simp only [tourBox,mem_product,inBand,List.map_ofFn,List.forall_mem_ofFn_iff,
    Function.comp_apply,inside,Prod.fst_add,Prod.snd_add,forall_and]
  tauto

private lemma placements (n : ℕ) (l : List Pt) (hl : l ∈ shapes) :
    ((univ.filter (IsTour n 7)).filter fun p => normed p = l).card = (tourBox n l).card := by
  refine card_bij (fun p _ => toZ (p 0)) ?_ ?_ ?_
  · intro p hp
    rw [← (mem_filter.mp hp).2,normed,inBox]
    simp [inside,OMA.S_oeis_a187611.toZ]
  · intro p hp q hq e
    have u := List.ofFn_injective ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
    funext i
    apply inj
    simpa [e] using congrFun u i
  intro z hz
  have m := (List.mem_filter.mp hl).1
  have repr (k : ℕ) (e : l.length=k) : ∃ f : Fin k → Pt, List.ofFn f = l := by
    subst k
    exact ⟨l.get,l.ofFn_get⟩
  obtain ⟨f,rfl⟩ := repr 7 (shape m).2
  have o := (path f 0).mp m
  have lift (i) : ∃ x : Fin n × Fin n,toZ x = f i+z := by
    obtain ⟨⟨a,b⟩,c,d⟩ := ((inBox _ _ _).mp hz).2 i
    exact ⟨(⟨_,Int.toNat_lt (by omega) |>.mpr b⟩,⟨_,Int.toNat_lt (by omega) |>.mpr d⟩),
      Prod.ext (Int.toNat_of_nonneg a) (Int.toNat_of_nonneg c)⟩
  choose p e using lift
  have q : normed p = List.ofFn f := by
    apply congrArg List.ofFn
    funext i
    simp [e,o.1]
  exact ⟨p,by simp only [mem_filter,mem_univ,tours,q,hl,and_self],by simp [e,o.1]⟩

private def extent (l : List Pt) : ℕ × ℕ :=
  (span (l.map Prod.fst),span (l.map Prod.snd))

private lemma formula (n : ℕ) :
    a n = ∑ l ∈ shapes.toFinset, (n-(extent l).1)*(n-(extent l).2) := by
  rw [a,card_eq_sum_card_fiberwise (f := normed) (t := shapes.toFinset)]
  · refine sum_congr rfl fun l h => ?_
    rw [placements n l (List.mem_toFinset.mp h),tourBox,card_product,sizeBand,sizeBand]
    rfl
  · exact fun p hp => List.mem_toFinset.mpr ((tours p).mp (mem_filter.mp hp).2)

-- The initial values and the three coefficients of the eventual
-- quadratic can all be checked on the same list of bounding boxes.
private def stat (i : ℕ) (d : ℕ × ℕ) :=
  if i=12 then 1 else if i=13 then d.1+d.2 else if i=14 then d.1*d.2
  else if i=15 then (if d.1 ≤ 12 ∧ d.2 ≤ 12 then 0 else 1) else (i-d.1)*(i-d.2)

private def vals (i : ℕ) := ([0, 0, 0, 0, 0, 48, 616, 2936, 8530, 17611, 32086, 51955, 2344, 28880, 85282, 0] : List ℕ).getD i 0

private def onPath (i : ℕ) (l : List Pt) :=
  if l.Nodup then stat i (extent l) else 0

private lemma filterSum (i : ℕ) (v : List (List Pt)) :
    ((v.filter (fun l => decide l.Nodup)).map (fun l => stat i (extent l))).sum =
      (v.map (onPath i)).sum := by
  induction v with
  | nil => simp
  | cons l v ih => by_cases h : l.Nodup <;> simp [h,onPath,ih]


private def dfs (i : ℕ) : ℕ → Pt → List Pt → ℕ
  | 0,z,l => stat i (extent (z::l))
  | k+1,z,l => (moves.map fun d =>
      if z+d ∈ z::l then 0 else dfs i k (z+d) (z::l)).sum

-- Prune an entire branch as soon as the next square is a repeat.
private lemma countWalks (i k : ℕ) (z : Pt) (l : List Pt) :
    ((walks k z).map (fun m => onPath i (l.reverse ++ m))).sum =
      if (z::l).Nodup then dfs i k z l else 0 := by
  induction k generalizing z l with
  | zero =>
    have e (v : List Pt) : extent v.reverse = extent v := by
      simp only [extent,span,List.map_reverse,(List.reverse_perm _).foldr_eq]
    simp only [walks,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,onPath,
      ← List.reverse_cons,List.nodup_reverse,dfs,e]
  | succ k ih =>
    have e (v : List Pt) : l.reverse ++ z::v = (z::l).reverse ++ v := by simp
    rw [walks,dfs]
    simp only [moves,List.flatMap_cons,List.flatMap_nil,List.map_append,List.map_map,
      Function.comp_def,List.sum_append,List.map_nil,List.sum_nil,add_zero,List.map_cons,
      List.sum_cons,e,ih]
    have ok (x : Pt) : (x::z::l).Nodup ↔ x ∉ z::l ∧ (z::l).Nodup := List.nodup_cons
    by_cases h : (z::l).Nodup <;> simp [ok,h,-List.nodup_cons]

set_option maxHeartbeats 30000000 in
private lemma checkData : ∀ i < 16, dfs i 6 0 [] = vals i := by
  decide +kernel

private lemma dataSum (i : ℕ) (h : i < 16) :
    ∑ l ∈ shapes.toFinset, stat i (extent l) = vals i := by
  rw [shapes,List.sum_toFinset _ ((unique 6 0).filter _),filterSum,← checkData i h]
  simpa using countWalks i 6 0 []

private lemma bounded (l : List Pt) (h : l ∈ shapes) :
    (extent l).1 ≤ 12 ∧ (extent l).2 ≤ 12 := by
  have eq : ∑ l ∈ shapes.toFinset, stat 15 (extent l) = 0 := dataSum _ (by decide)
  have b := sum_eq_zero_iff.mp eq l (List.mem_toFinset.mpr h)
  by_contra c
  simp [stat,c] at b

private lemma quadratic (n : ℕ) (h : 11 < n) :
    (a n : ℤ) = 2344*n^2 - 28880*n + 85282 := by
  rw [formula,Nat.cast_sum]
  trans ∑ l ∈ shapes.toFinset,
    ((stat 12 (extent l):ℤ)*n^2 - (stat 13 (extent l):ℤ)*n + (stat 14 (extent l):ℤ))
  · refine sum_congr rfl fun l hl => ?_
    have b := bounded l (List.mem_toFinset.mp hl)
    simp (disch := omega) [stat,Nat.cast_sub]
    ring
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,
    ← Nat.cast_sum,← Nat.cast_sum,← Nat.cast_sum,
    dataSum _ (by decide),dataSum _ (by decide),dataSum _ (by decide)]
  norm_num [vals,List.getD]

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a187611.main := by
  have small (i : ℕ) (h : i<12) : a i = vals i := by
    rw [formula,← dataSum i (by omega)]
    exact sum_congr rfl fun l _ => by simp (disch := omega) [stat,if_neg]
  have recA (n : ℕ) (h : 14<n) : (a n:ℤ) =
      3*a (n-1) - 3*a (n-2) + a (n-3) := by
    simp (disch := omega) [quadratic,Nat.cast_sub]
    ring
  refine ⟨quadratic,?_,recA⟩
  have q := quadratic
  generalize a = f at q small recA ⊢
  ring_nf
  ext n
  by_cases h : n ≤ 14
  · interval_cases n <;> simp (disch := omega) [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,small,q,-eq_intCast] <;>
      norm_num [vals,List.getD]
  have step (p : ℤ⟦X⟧) : coeff n (p*X) = coeff (n-1) p := by
    simpa only [pow_one,if_pos (show 1≤n by omega)] using coeff_mul_X_pow' p 1 n
  simp (disch := omega) [step,← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,if_neg,if_pos,-eq_intCast]
  linear_combination recA n (by omega)
