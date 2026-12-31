import OMAStatements.S_oeis_a200843

open OMA.S_oeis_a200843 Finset PowerSeries

private def b (m : ℕ) := #{x : Fin 8 → Fin m | good x}
private def ranks (j : ℕ) := #{x : Fin 8 → Fin j | good x ∧ Function.Surjective x}

-- Sorting the image gives a unique surjective word on its ranks.
private lemma byImage (m : ℕ) (s : Finset (Fin m)) :
    #{x ∈ {x : Fin 8 → Fin m | good x} | univ.image x = s} = ranks #s := by
  let e := s.orderIsoOfFin rfl
  let f : Fin #s → Fin m := fun i => e i
  have hf : StrictMono f := fun _ _ h => e.strictMono h
  symm
  refine card_bij (fun x _ => f ∘ x) ?_ (fun x _ y _ h => funext fun i =>
    hf.injective (congrFun h i)) ?_
  · intro x hx
    simp only [mem_filter,mem_univ,true_and,good,Function.comp_apply,hf.lt_iff_lt,gt_iff_lt] at hx ⊢
    refine ⟨hx.1,?_⟩
    ext y
    simp only [mem_image,mem_univ,true_and]
    refine ⟨by rintro ⟨i,rfl⟩; exact (e (x i)).property, fun h => ?_⟩
    obtain ⟨i,hi⟩ := hx.2 (e.symm ⟨y,h⟩)
    exact ⟨i,by simp [f,hi]⟩
  intro x hx
  simp only [mem_filter,mem_univ,true_and] at hx
  let g (i) : s := ⟨x i, hx.2 ▸ mem_image_of_mem x (mem_univ i)⟩
  have sur : Function.Surjective g := by
    intro y
    obtain ⟨i,_,h⟩ := mem_image.mp (hx.2.symm ▸ y.property : y.val ∈ univ.image x)
    exact ⟨i,Subtype.ext h⟩
  have h : f ∘ (e.symm ∘ g) = x := by ext i; simp [f,g]
  refine ⟨_,mem_filter.mpr ⟨mem_univ _,?_,e.symm.surjective.comp sur⟩,h⟩
  have h' : good (f ∘ (e.symm ∘ g)) := h.symm ▸ hx.1
  simpa only [good,Function.comp_apply,gt_iff_lt,hf.lt_iff_lt] using h'

private lemma decomp (m : ℕ) : b m = ∑ j ∈ range 9, m.choose j * ranks j := by
  let T : Finset (Finset (Fin m)) := {s : Finset (Fin m) | #s < 9}
  have h : ∀ s ∈ T, #s ∈ range 9 := fun s hs => by simpa [T] using hs
  rw [b,card_eq_sum_card_fiberwise (t:=T) (f:=fun x => univ.image x)]
  · simp_rw [byImage]
    rw [← sum_fiberwise_of_maps_to h (fun s => ranks #s)]
    refine sum_congr rfl fun j hj => ?_
    have e : {s ∈ T | #s = j} = powersetCard j univ := by
      ext s
      simp [T]
      grind
    rw [sum_congr rfl (g:=fun _ => ranks j) (fun s hs => congrArg ranks (mem_filter.mp hs).2),
      sum_const,smul_eq_mul,e,card_powersetCard,card_univ,Fintype.card_fin]
  intro x _
  exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt card_image_le (by simp)⟩

private def legal {m : ℕ} (x y z : Fin m) : Bool :=
  decide (¬(x < y ∧ y < z) ∧ ¬(x > y ∧ y > z))

private lemma front {m n : ℕ} (x y z : Fin m) (w : Fin n → Fin m) :
    good (Fin.cons x (Fin.cons y (Fin.cons z w))) ↔
      legal x y z ∧ good (Fin.cons y (Fin.cons z w)) := by
  let u : Fin (n+1) → Fin m := Fin.cons z w
  let v : Fin (n+2) → Fin m := Fin.cons y u
  let t : Fin (n+3) → Fin m := Fin.cons x v
  change good t ↔ legal x y z ∧ good v
  constructor
  · intro h
    refine ⟨?_,fun i j k a b => ?_⟩
    · simpa only [t,v,u,legal,Fin.cons_zero,Fin.cons_succ,decide_eq_true_eq] using h 0 (Fin.succ 0) (Fin.succ (Fin.succ 0)) rfl rfl
    simpa only [t,Fin.cons_succ] using h i.succ j.succ k.succ (by simp only [Fin.val_succ] at *; omega) (by simp only [Fin.val_succ] at *; omega)
  rintro ⟨p,q⟩ i j k a b
  cases i using Fin.cases with
  | zero =>
    have : j = Fin.succ 0 := Fin.ext (by simp only [Fin.val_succ,Fin.val_zero] at *; omega)
    have : k = Fin.succ (Fin.succ 0) := Fin.ext (by simp only [Fin.val_succ,Fin.val_zero] at *; omega)
    subst j k
    simpa only [t,v,u,legal,Fin.cons_zero,Fin.cons_succ,decide_eq_true_eq] using p
  | succ i =>
    obtain ⟨r,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show j ≠ 0 by rintro rfl; simp at a)
    obtain ⟨s,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show k ≠ 0 by rintro rfl; simp at b)
    simpa only [t,Fin.cons_succ] using q i r s (by simp only [Fin.val_succ] at *; omega) (by simp only [Fin.val_succ] at *; omega)

private def W {m : ℕ} : ℕ → Fin m → Fin m → ℕ
  | 0,_,_ => 1
  | n+1,x,y => ∑ z, if legal x y z then W n y z else 0

private lemma countW (m : ℕ) : b m = ∑ x : Fin m, ∑ y, W 6 x y := by
  have H (n : ℕ) (x y : Fin m) :
      (∑ w : Fin n → Fin m, if good (Fin.cons x (Fin.cons y w)) then 1 else 0) = W n x y := by
    induction n generalizing x y with
    | zero =>
      have e (w : Fin 0 → Fin m) : good (Fin.cons x (Fin.cons y w)) := fun i j k a b => by omega
      simp [e,W]
    | succ n ih =>
      rw [W,← (Fin.consEquiv (fun _ => Fin m)).sum_comp,Fintype.sum_prod_type]
      refine sum_congr rfl fun z _ => ?_
      change (∑ w : Fin n → Fin m, if good (Fin.cons x (Fin.cons y (Fin.cons z w))) then 1 else 0) = _
      by_cases p : legal x y z <;> simp [front,p,ih]
  rw [b,card_filter,← (Fin.consEquiv (fun _ => Fin m)).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [← (Fin.consEquiv (fun _ => Fin m)).sum_comp,Fintype.sum_prod_type]
  exact sum_congr rfl fun y _ => H 6 x y

set_option maxHeartbeats 3000000 in
private lemma solve (f : ℕ → ℕ)
    (h : ∀ q : ℕ, (∑ x : Fin q, ∑ y, W 6 x y) = ∑ j ∈ range 9, q.choose j * f j) :
    f 0=0 ∧ f 1=1 ∧ f 2=254 ∧ f 3=3292 ∧ f 4=13914 ∧
    f 5=27228 ∧ f 6=27382 ∧ f 7=13800 ∧ f 8=2770 := by
  have h0 : 0 = _ := Eq.trans (by decide +kernel) (h 0)
  have h1 : 1 = _ := Eq.trans (by decide +kernel) (h 1)
  have h2 : 256 = _ := Eq.trans (by decide +kernel) (h 2)
  have h3 : 4057 = _ := Eq.trans (by decide +kernel) (h 3)
  have h4 : 28610 = _ := Eq.trans (by decide +kernel) (h 4)
  have h5 : 132263 = _ := Eq.trans (by decide +kernel) (h 5)
  have h6 : 469116 = _ := Eq.trans (by decide +kernel) (h 6)
  have h7 : 1384813 = _ := Eq.trans (by decide +kernel) (h 7)
  have h8 : 3570086 = _ := Eq.trans (by decide +kernel) (h 8)
  norm_num [sum_range_succ,Nat.choose] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  omega


set_option maxHeartbeats 3000000 in
private lemma coeffs :
    ranks 0=0 ∧ ranks 1=1 ∧ ranks 2=254 ∧ ranks 3=3292 ∧ ranks 4=13914 ∧
    ranks 5=27228 ∧ ranks 6=27382 ∧ ranks 7=13800 ∧ ranks 8=2770 := by
  exact solve _ (fun q => (countW q).symm.trans (decomp q))

private def P (n : ℕ) : ℚ :=
  (1385*n^8+27500*n^7+207186*n^6+762440*n^5+1486905*n^4+1567580*n^3+
    864844*n^2+222960*n+20160)/20160

set_option maxHeartbeats 5000000 in
private lemma value (n : ℕ) : (a n : ℚ) = P n := by
  change (b (n+1) : ℚ) = _
  rw [decomp]
  norm_num [P,sum_range_succ,coeffs,Nat.cast_choose_eq_descPochhammer_div,descPochhammer_succ_eval,
    Nat.factorial]
  ring

set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a200843.main := by
  refine ⟨?_,fun n h => ?_⟩
  · ring_nf
    ext n
    by_cases h : n ≤ 9
    · interval_cases n <;> simp (disch := decide) [value,P,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+10 := ⟨n-10,by omega⟩
    simp (disch := omega) [value,P,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
    ring
  obtain ⟨k,rfl⟩ : ∃ k,n=k+10 := ⟨n-10,by omega⟩
  qify
  simp [value,P]
  ring
