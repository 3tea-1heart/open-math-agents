import OMAStatements.S_oeis_a104977

open OMA.S_oeis_a104977 Finset PowerSeries

private def P (n : ℕ) := (Icc 1 n).powerset.filter
    (fun s => s.sum id = n ∧ ∀ x ∈ s, (s.filter (· < x)).sum id ≤ x)

private lemma memP {s : Finset ℕ} {n : ℕ} :
    s ∈ P n ↔ s.sum id = n ∧ ∀ x ∈ s, 1 ≤ x ∧ (s.filter (· < x)).sum id ≤ x := by
  simp only [P,mem_filter,mem_powerset,subset_iff,mem_Icc]
  refine ⟨fun h => ⟨h.2.1,fun x hx => ⟨(h.1 hx).1,h.2.2 x hx⟩⟩,fun h => ⟨?_,h.1,fun x hx => (h.2 x hx).2⟩⟩
  intro x hx
  refine ⟨(h.2 x hx).1,?_⟩
  rw [← h.1]
  exact single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hx

private lemma cut {s : Finset ℕ} {n : ℕ} (hn : 0 < n) (h : s ∈ P n) :
    s.sup id ∈ s ∧ s.sup id ≤ n ∧ n-s.sup id ≤ s.sup id ∧ s.erase (s.sup id) ∈ P (n-s.sup id) := by
  obtain ⟨he,hp⟩ := memP.mp h
  let m := s.sup id
  have ne : s.Nonempty := nonempty_iff_ne_empty.mpr (by rintro rfl;simp at he;omega)
  have hm : m ∈ s := by simpa [m] using sup_mem_of_nonempty (f:=id) ne
  have t := sum_erase_add _ id hm
  change (s.erase m).sum id + m = s.sum id at t
  have f : s.filter (· < m) = s.erase m := by
    ext x
    simp only [mem_filter,mem_erase]
    have a : x ∈ s → x ≤ m := fun hx => le_sup (f:=id) hx
    grind
  have u := (hp m hm).2
  rw [f] at u
  change m ∈ s ∧ m ≤ n ∧ n-m ≤ m ∧ s.erase m ∈ P (n-m)
  refine ⟨hm,by omega,by omega,memP.mpr ⟨by omega,?_⟩⟩
  intro x hx
  obtain ⟨l,r⟩ := hp x (mem_of_mem_erase hx)
  exact ⟨l,le_trans (sum_le_sum_of_subset (filter_subset_filter _ (erase_subset _ _))) r⟩

private lemma extendP {s : Finset ℕ} {k m : ℕ} (h : s ∈ P k) (hm : m ∉ s) (a : k ≤ m)
    (b : 0 < m) : insert m s ∈ P (k+m) ∧ (insert m s).sup id = m := by
  have lt (x) (hx : x ∈ s) : x < m := by
    have u := (mem_Icc.mp (mem_powerset.mp (mem_filter.mp h).1 hx)).2
    exact lt_of_le_of_ne (u.trans a) (by rintro rfl; contradiction)
  obtain ⟨he,hp⟩ := memP.mp h
  have l : s.sup id ≤ m := Finset.sup_le fun x hx => (lt x hx).le
  refine ⟨memP.mpr ⟨by rw [sum_insert hm,he,add_comm];rfl,?_⟩,by rw [sup_insert];exact sup_eq_left.mpr l⟩
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · rw [filter_insert,if_neg (lt_irrefl _),filter_true_of_mem lt,he]
    exact ⟨b,a⟩
  rw [filter_insert,if_neg (not_lt.mpr (lt _ hx).le)]
  exact hp x hx

-- Split by the weight left after deleting the maximum. In the even case
-- the singleton of half the weight would repeat the new part.
private lemma countP (n : ℕ) (hn : 0 < n) :
    nonSquash n + (if n%2=0 then 1 else 0) = ∑ k ∈ range (n/2+1), nonSquash k := by
  let f (s : Finset ℕ) := n-s.sup id
  have h : (P n : Set (Finset ℕ)).MapsTo f (range (n/2+1)) := by
    intro s hs
    have t := (cut hn hs).2.2.1
    exact mem_range.mpr (by unfold f;omega)
  have err : (if n%2=0 then 1 else 0) =
      ∑ k ∈ range (n/2+1), if n=2*k then 1 else 0 := by
    rw [sum_eq_single_of_mem (n/2) (mem_range.mpr (by omega))]
    · split_ifs <;> omega
    intro i _ hi
    rw [if_neg (by omega)]
  change #(P n) + _ = _
  rw [card_eq_sum_card_fiberwise h,err,← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  let m := n-k
  have l : k ≤ m := by dsimp [m];omega
  have a : n=k+m := by dsimp [m];omega
  have r : 0 < m := by omega
  have g : #{s ∈ P n | f s = k} = #{s ∈ P k | m ∉ s} := by
    symm
    refine card_bij (fun s _ => insert m s) ?_ ?_ ?_
    · intro s hs
      obtain ⟨p,q⟩ := mem_filter.mp hs
      obtain ⟨u,v⟩ := extendP p q l r
      exact mem_filter.mpr ⟨a.symm ▸ u,by simp only [f,v];omega⟩
    · intro s hs t ht e
      simpa [(mem_filter.mp hs).2,(mem_filter.mp ht).2] using congrArg (fun w => erase w m) e
    intro s hs
    obtain ⟨p,q⟩ := mem_filter.mp hs
    unfold f at q
    obtain ⟨u,v,_,w⟩ := cut hn p
    rw [q] at w
    have e : m=s.sup id := by omega
    exact ⟨_,mem_filter.mpr ⟨w,by rw [e];simp⟩,by rw [e];exact insert_erase u⟩
  have ex : {s ∈ P k | m ∈ s} = if n=2*k then {{m}} else ∅ := by
    ext s
    by_cases hs : s ∈ P k ∧ m ∈ s
    · have u := sum_erase_add _ id hs.2
      change (s.erase m).sum id + m = s.sum id at u
      rw [(memP.mp hs.1).1] at u
      have z : (s.erase m).sum id = 0 := by omega
      have eq : s.erase m = ∅ := eq_empty_of_forall_notMem fun x (hx : x ∈ s.erase m) => by
        have t := (memP.mp hs.1).2 x (mem_of_mem_erase hx)
        have v : x ≤ (s.erase m).sum id := single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hx
        omega
      have e := insert_erase hs.2
      rw [eq] at e
      rw [if_pos (by omega)]
      exact iff_of_true (mem_filter.mpr hs) (mem_singleton.mpr e.symm)
    simp only [mem_filter,hs,false_iff]
    split
    · rw [mem_singleton]
      rintro rfl
      exact hs ⟨memP.mpr (by simp [show m=k by omega,filter_singleton];omega),by simp⟩
    simp
  rw [g]
  have t := card_filter_add_card_filter_not (s:=P k) (p:=fun s => m ∈ s)
  rw [ex,add_comm] at t
  split_ifs at t ⊢ <;> simpa [P,nonSquash] using t

private lemma signs (k : ℕ) (h : 1 ≤ k) :
    b (2*k) = -b (2*k-1) ∧ -(b (2*k) * b (2*k+1)) = b k := by
  have p := countP (2*k) (by omega)
  have q := countP (2*k+1) (by omega)
  have r := countP (2*k+2) (by omega)
  rw [if_pos (by omega),show 2*k/2=k by omega] at p
  rw [if_neg (by omega),show (2*k+1)/2=k by omega] at q
  rw [if_pos (by omega),show (2*k+2)/2=k+1 by omega,sum_range_succ] at r
  unfold b A090678
  rw [show 2*k-1+1=2*k by omega,show 2*k+1+1=2*k+2 by omega]
  generalize nonSquash (2*k) = x at *
  generalize nonSquash (2*k+1) = y at *
  generalize nonSquash (2*k+2) = z at *
  generalize nonSquash (k+1) = w at *
  have xy : x%2+y%2=1 := by omega
  have yz : y%2+z%2=1-w%2 ∨ y%2+z%2=3-w%2 := by omega
  constructor
  · rcases (by omega : x%2=0 ∨ x%2=1) with a|a <;> norm_num [show y%2=1-x%2 by omega,a]
  rw [← pow_add]
  rcases (by omega : w%2=0 ∨ w%2=1) with c|c <;>
    rcases yz with g|g <;> first | omega | norm_num [c,g]

noncomputable section
private abbrev S := ℚ⟦X⟧
private abbrev subSq : S →ₐ[ℚ] S := expand 2 (by decide)

private lemma cc (m k : ℕ) : constantCoeff (cf m k) = 1 := by cases k <;> simp [cf]

private lemma invSq (m k : ℕ) : subSq (cf m k)⁻¹ = (subSq (cf m k))⁻¹ := by
  rw [eq_inv_iff_mul_eq_one (by simp [subSq,cc]),← map_mul,
    PowerSeries.inv_mul_cancel _ (by simp [cc]),map_one]

-- Peel off one level if its successor has the opposite linear term.
private lemma peel (m j : ℕ) (s : S) (hs : constantCoeff s = 1)
    (h : cf (m+1) j = s-C (b m)*X) :
    (cf m (j+1))⁻¹ = 1-C (b m)*X*s⁻¹ := by
  rw [inv_eq_iff_mul_eq_one (by simp [cc])]
  have ne : cf (m+1) j ≠ 0 := fun t => by have p := cc (m+1) j; simp [t] at p
  apply mul_right_cancel₀ ne
  have e : cf m (j+1) * cf (m+1) j = s := by
    rw [cf,add_mul,mul_assoc _ _ (cf _ _),PowerSeries.inv_mul_cancel _ (by simp [cc]),h]
    ring
  rw [mul_assoc,e,sub_mul,mul_assoc (C _ * X),PowerSeries.inv_mul_cancel _ (by simp [hs]),h]
  ring

private lemma pairs (m j : ℕ) (h : 1 ≤ m) :
    cf (2*m) (2*j+1) = C (b (2*m))*X + subSq (cf m j) := by
  induction j generalizing m with
  | zero => simp [cf,add_comm]
  | succ j ih =>
    have p : cf (2*m+1+1) (2*j+1) = subSq (cf (m+1) j)-C (b (2*m+1))*X := by
      have a := (signs (m+1) (by omega)).1
      rw [show 2*(m+1)-1=2*m+1 by omega] at a
      rw [show 2*m+1+1=2*(m+1) by omega,ih _ (by omega),a,map_neg]
      ring
    rw [show 2*(j+1)+1=2*j+1+1+1 by omega,cf,
      peel _ _ _ (by simp [subSq,cc]) p,cf,map_add,map_one,map_mul,map_mul,expand_C,
      expand_X,invSq,← (signs m h).2,map_neg,map_mul]
    ring

private lemma jump (k : ℕ) :
    (cf 1 (2*k+2))⁻¹ = 1+X*subSq ((cf 1 k)⁻¹) := by
  have t : b 1 = -1 ∧ b 2 = 1 := by decide +kernel
  have p := pairs 1 k le_rfl
  have u : cf (1+1) (2*k+1) = subSq (cf 1 k)-C (b 1)*X := by
    change cf (2*1) _ = _
    rw [p,show 2*1=2 by decide,t.1,t.2,map_one,map_neg,map_one];ring
  rw [peel _ _ _ (by simp [subSq,cc]) u,invSq,t.1,map_neg,map_one]
  ring

private lemma invDvd {f g t : S} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (p : t ∣ f-g) : t ∣ f⁻¹-g⁻¹ := by
  have e : f⁻¹-g⁻¹ = f⁻¹ * (-(f-g)) * g⁻¹ := by
    rw [neg_sub,mul_sub,sub_mul,PowerSeries.inv_mul_cancel _ (by simp [hf]),
      mul_assoc,PowerSeries.mul_inv_cancel _ (by simp [hg])]
    ring
  rw [e]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_neg.mpr p) _) _

private lemma stable (m n k l : ℕ) (h : n ≤ k) (r : n ≤ l) :
    (X:S)^(n+1) ∣ cf m k - cf m l := by
  induction n generalizing m k l with
  | zero => rw [pow_one,X_dvd_iff];simp [cc]
  | succ n ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
    obtain ⟨u,hu⟩ := invDvd (cc _ _) (cc _ _) (ih (m+1) k l (by omega) (by omega))
    refine ⟨C (b m)*u,?_⟩
    rw [cf,cf,add_sub_add_left_eq_sub,← mul_sub,hu,pow_succ]
    ring

private lemma limitInv (n k : ℕ) (h : n ≤ k) : coeff n (cf 1 k)⁻¹ = coeff n den := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff_apply,constantCoeff_inv,cc];norm_num [den]
    | succ i =>
      have t := invDvd (cc _ _) (cc _ _) (stable 1 (i+1) k (2*k+2) h (by omega))
      have e := X_pow_dvd_iff.mp t (i+1) (by omega)
      rw [map_sub,sub_eq_zero,jump,map_add,coeff_succ_X_mul,coeff_one,if_neg (by omega),zero_add,
        subSq,coeff_expand] at e
      rw [e]
      split
      · rename_i d
        rw [ih (i/2) (by omega) k (by omega)]
        obtain ⟨j,rfl⟩ := d
        simp only [den,coeff_mk,Nat.mul_div_cancel_left _ (by decide : 0<2),
          show 2*j+1+1=(j+1)*2 by omega,Nat.log_mul_base (by decide : 1<2) (by omega : j+1≠0),pow_succ]
        split_ifs <;> first | rfl | omega
      rename_i d
      have l : 1 ≤ Nat.log 2 (i+1+1) := by rw [Nat.le_log_iff_pow_le (by decide) (by omega)];omega
      have u := dvd_pow_self 2 (by omega : Nat.log 2 (i+1+1) ≠ 0)
      rw [den,coeff_mk,if_neg (by omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a104977.main := by
  intro n k h
  have p : (X:S)^(n+1) ∣ (cf 1 k)⁻¹ - den := by
    rw [X_pow_dvd_iff]
    intro j hj;rw [map_sub,limitInv j k (by omega),sub_self]
  have hd : constantCoeff den = 1 := by rw [← coeff_zero_eq_constantCoeff_apply];norm_num [den]
  have u := invDvd (by simp [cc]) hd p
  have g : ((cf 1 k)⁻¹)⁻¹ = cf 1 k := by
    rw [inv_eq_iff_mul_eq_one (by simp [cc]),PowerSeries.mul_inv_cancel _ (by simp [cc])]
  have v := X_pow_dvd_iff.mp u n (by omega)
  rwa [g,map_sub,sub_eq_zero] at v

end
