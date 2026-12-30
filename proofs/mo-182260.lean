import OMAStatements.S_mo_182260

/-!
A take/skip pair for each subset item has a digit in a unique radix position
and shares a leading place that bounds the total number of coins by n.
The low digit represents the subset sum. The radix exceeds all possible
low-digit sums once the leading place is bounded. Digit uniqueness then
forces exactly one coin from every pair, giving a count-preserving equivalence.
The explicit vector algorithm is proved correct through a decomposition of
solutions according to whether their first multiplicity is zero.
-/

namespace OMA.S_mo_182260

theorem digits_eq {n B : ℕ} (d : Fin n → Fin B) :
    digits B (fun i => d i) = finFunctionFinEquiv d := by
  simp [digits,mul_comm]

theorem digits_bound {n B : ℕ} (d : Fin n → ℕ) (hd : ∀ i, d i < B) : digits B d < B^n :=
  (digits_eq fun i => ⟨d i,hd i⟩).trans_lt (Fin.isLt _)

theorem separate {B a b c d : ℕ} (ha : a < B) (hb : b < B) (h : a+B*c=b+B*d) : a=b ∧ c=d := by
  have h1 := congrArg (· % B) h
  have h2 := congrArg (· / B) h
  simp [Nat.add_mul_div_left,Nat.mod_eq_of_lt,Nat.div_eq_of_lt,ha,hb,show 0<B by omega] at h1 h2
  exact ⟨h1,h2⟩

theorem lt_base {n : ℕ} (w : Fin n → ℕ) (h : ℕ) :
    n+2 < base w h ∧ h+(∑ i, w i)+2 < base w h ∧ (∑ i, w i)*n < base w h := by
  unfold base
  generalize ∑ i, w i = s
  have := Nat.zero_le (n*h+n*s)
  refine ⟨?_,?_,?_⟩ <;> nlinarith

theorem target_eq (n B h : ℕ) : target n B h = h+B*(digits B (fun _ : Fin n => 1)+B^n*n) := by
  rw [target,pow_succ]; ring

theorem target_lt {n : ℕ} (w : Fin n → ℕ) (h : ℕ) :
    target n (base w h) h < base w h^(n+1)*(n+1) := by
  have := (lt_base w h).2.1
  have := Nat.mul_le_mul_left (base w h) (Nat.add_one_le_iff.2
    (digits_bound (B := base w h) (fun _ : Fin n => 1) (fun _ => by omega)))
  rw [target,pow_succ']
  linarith [Nat.zero_le (∑ i, w i)]

theorem weight_coins {n : ℕ} (w x y : Fin n → ℕ) (h : ℕ) :
    weight (coins w h) (Fin.append x y) =
      (∑ i, w i*x i)+base w h*(digits (base w h) (fun i => x i+y i)+base w h^n*∑ i, (x i+y i)) := by
  simp only [weight,Fin.sum_univ_add,coins,Fin.append_left,Fin.append_right,digits,mul_add,
    Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by simp only [take,skip,pow_succ]; ring

theorem decode {n h : ℕ} (w x y : Fin n → ℕ)
    (he : (∑ i, w i*x i)+base w h*(digits (base w h) (fun i => x i+y i)+base w h^n*∑ i, (x i+y i))
      = h+base w h*(digits (base w h) (fun _ : Fin n => 1)+base w h^n*n)) :
    (∀ i, x i+y i = 1) ∧ (∑ i, w i*x i) = h := by
  have ht := target_lt w h
  rw [target_eq,pow_succ'] at ht
  have hb := lt_base w h
  generalize base w h = B at he ht hb
  have hc : ∑ i, (x i+y i) ≤ n := Nat.lt_succ_iff.1
    (Nat.lt_of_mul_lt_mul_left (a := B*B^n) (lt_of_le_of_lt (by rw [← he,mul_add,← mul_assoc]; omega) ht))
  have hz (i) : x i+y i ≤ n :=
    (Finset.single_le_sum (f := fun i => x i+y i) (by simp) (Finset.mem_univ i)).trans hc
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Nat.mul_le_mul_left (w i) (show x i ≤ n by have := hz i; omega)
  rw [← Finset.sum_mul] at hs
  have hzB (i) : x i+y i < B := by have := hz i; omega
  have h1 : 1 < B := by omega
  obtain ⟨hlow,hhigh⟩ := separate (by omega) (by omega) he
  obtain ⟨htag,-⟩ := separate (digits_bound _ hzB) (digits_bound _ fun _ => h1) hhigh
  have := finFunctionFinEquiv.injective (a₁ := fun i => ⟨_,hzB i⟩) (a₂ := fun _ => ⟨1,h1⟩)
    (Fin.ext ((digits_eq _).symm.trans (htag.trans (digits_eq fun _ => ⟨1,h1⟩))))
  exact ⟨fun i => congrArg Fin.val (congrFun this i),hlow⟩

theorem coinEquiv {n : ℕ} (w : Fin n → ℕ) (h : ℕ) :
    Nonempty ({x : Fin n → ℕ // (∀ i, x i ≤ 1) ∧ weight w x = h} ≃
      Solutions (coins w h) (target n (base w h) h)) := by
  refine ⟨Equiv.ofBijective (fun x => ⟨Fin.append x.1 (1-x.1),?_⟩) ⟨fun a b q => ?_,fun ⟨z,hz⟩ => ?_⟩⟩
  · have t (i) : x.1 i+(1-x.1 i) = 1 := by have := x.2.1 i; omega
    rw [weight_coins,target_eq]
    simp [t]
    exact x.2.2
  · ext i
    simpa using congrFun (congrArg Subtype.val q) (Fin.castAdd n i)
  · obtain ⟨x,y,rfl⟩ : ∃ x y, z = Fin.append x y := ⟨_,_,Fin.append_castAdd_natAdd.symm⟩
    rw [weight_coins,target_eq] at hz
    have := decode w x y hz
    exact ⟨⟨x,fun i => by have := this.1 i; omega,this.2⟩,
      Subtype.ext (congrArg (Fin.append x) (funext fun i => by have := this.1 i; simp; omega))⟩

theorem coins_bound {n : ℕ} (w : Fin n → ℕ) (h : ℕ) (j : Fin (n+n)) :
    0 < coins w h j ∧ coins w h j ≤ base w h^(n+3) := by
  have hb := (lt_base w h).2.1
  have hw (i) : w i ≤ ∑ i, w i := Finset.single_le_sum (by simp) (Finset.mem_univ i)
  unfold coins
  generalize base w h = B at hb ⊢
  have key (i : Fin n) : 0 < skip B i ∧ skip B i+w i ≤ B^(n+3) := by
    have h1 : B*B^i.val ≤ B^(n+1) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : B ≤ B^(n+1) := Nat.le_self_pow (by omega) _
    have h3 : B^(n+1)*3 ≤ B^(n+3) :=
      (Nat.mul_le_mul_left _ ((show 3 ≤ B by omega).trans (Nat.le_self_pow two_ne_zero B))).trans_eq (pow_add B (n+1) 2).symm
    have := hw i
    unfold skip
    constructor <;> omega
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
    simp only [Fin.append_left,Fin.append_right,take] <;> have := key i <;> constructor <;> omega

theorem binary_bound {n h L : ℕ} (w : Fin n → ℕ) (hn : n ≤ 2^L) (hh : h ≤ 2^L)
    (hw : ∀ i, w i ≤ 2^L) : (base w h)^(n+3) ≤ 2^((L+1)*4*(n+3)) := by
  rw [pow_mul,pow_mul,pow_succ 2 L]
  refine Nat.pow_le_pow_left ?_ _
  have hs := Finset.sum_le_card_nsmul Finset.univ w _ fun i _ => hw i
  simp at hs
  have h1 : 1 ≤ 2^L := Nat.one_le_two_pow
  unfold base
  generalize 2^L = t at *
  have h2 : t ≤ t^2 := Nat.le_self_pow two_ne_zero t
  have h3 : t^3 ≤ t^4 := Nat.pow_le_pow_right h1 (by omega)
  have h4 : 1 ≤ t^4 := Nat.one_le_pow _ _ h1
  have := Nat.mul_le_mul (show n+1 ≤ 2*t by omega)
    (show h+(∑ i, w i)+1 ≤ 3*t^2 by nlinarith [Nat.mul_le_mul_right t hn])
  nlinarith

theorem term_le {n : ℕ} (w x : Fin n → ℕ) (i : Fin n) : w i*x i ≤ weight w x :=
  Finset.single_le_sum (f := fun j => w j*x j) (by simp) (Finset.mem_univ i)

theorem coord_bound {n h : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 0 < w i)
    (x : Solutions w h) (i : Fin n) : x.val i ≤ h :=
  (Nat.le_mul_of_pos_left _ (hw i)).trans ((term_le w x.1 i).trans x.2.le)

theorem finite_card {n h : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 0 < w i) :
    Finite (Solutions w h) ∧ Nat.card (Solutions w h) ≤ (h+1)^n := by
  let f (x : Solutions w h) (i : Fin n) : Fin (h+1) := ⟨x.val i,Nat.lt_succ_of_le (coord_bound hw x i)⟩
  have hf : f.Injective := fun x y e => Subtype.ext (funext fun i => congrArg Fin.val (congrFun e i))
  exact ⟨Finite.of_injective f hf,by simpa using Nat.card_le_card_of_injective f hf⟩

theorem recurrence {n h a : ℕ} (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (ha : 0 < a) :
    Nat.card (Solutions (Fin.cons a w) h) = Nat.card (Solutions w h) +
      (if a ≤ h then Nat.card (Solutions (Fin.cons a w) (h-a)) else 0) := by
  let v : Fin (n+1) → ℕ := Fin.cons a w
  have e (z) : weight v (z+Pi.single 0 1) = weight v z+a :=
    (dotProduct_add v z _).trans (congrArg _ (dotProduct_single_one v 0))
  let f (y : Solutions w h) : Solutions v h :=
    ⟨Fin.cons 0 y.1,by simpa [v,weight,Fin.sum_univ_succ] using y.2⟩
  let g (z : {z // weight v z+a = h}) : Solutions v h := ⟨z.1+Pi.single 0 1,(e _).trans z.2⟩
  have hg : g.Injective := fun x y q => Subtype.ext (add_right_cancel (congrArg Subtype.val q))
  have := (finite_card (h := h) hw).1
  have := (finite_card (h := h) (w := v) (Fin.cases ha hw)).1
  have := Finite.of_injective g hg
  have key : Nat.card (Solutions v h) = Nat.card (Solutions w h)+Nat.card {z // weight v z+a = h} := by
    rw [← Nat.card_sum]
    refine (Nat.card_eq_of_bijective (Sum.elim f g)
      ⟨Function.Injective.sumElim ?_ hg ?_,fun x => ?_⟩).symm
    · exact fun x y q => Subtype.ext (funext fun i => congrFun (congrArg Subtype.val q) i.succ)
    · intro x y q
      have := congrFun (congrArg Subtype.val q) 0
      simp [f,g] at this
    · by_cases h0 : x.1 0 = 0
      · refine ⟨.inl ⟨Fin.tail x.1,?_⟩,Subtype.ext (h0 ▸ Fin.cons_self_tail x.1)⟩
        simpa [v,weight,Fin.sum_univ_succ,h0,Fin.tail] using x.2
      · have q : x.1-Pi.single 0 1+Pi.single 0 1 = x.1 := tsub_add_cancel_of_le fun i => by
          obtain rfl | hi := eq_or_ne i 0 <;> simp [*] <;> omega
        exact ⟨.inr ⟨x.1-Pi.single 0 1,by rw [← e,q]; exact x.2⟩,Subtype.ext q⟩
  refine key.trans (congrArg _ ?_)
  split
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun z => by change _ ↔ weight v z = h-a; omega)
  · have : IsEmpty {z // weight v z+a = h} := ⟨fun z => by have := z.2; omega⟩
    simp

theorem row_correct {n a k : ℕ} (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (ha : 0 < a)
    (prev : ℕ → ℕ) (hp : ∀ j < k, prev j = Nat.card (Solutions w j)) (i : ℕ) (hi : i < k) :
    (row a prev k)[i] = Nat.card (Solutions (Fin.cons a w) i) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    replace ih := ih fun j hj => hp j (by omega)
    obtain hik | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
    · simpa only [row,Vector.getElem_push_lt hik] using ih i hik
    rw [row,Vector.getElem_push_eq,recurrence w hw ha,hp _ hi]
    simp only [ha,true_and]
    split_ifs <;> simp [ih]

theorem table_correct {n : ℕ} (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (H i : ℕ) (hi : i ≤ H) : (table H w)[i] = Nat.card (Solutions w i) := by
  induction n generalizing H i with
  | zero =>
    simp only [table,Vector.getElem_ofFn]
    split
    · exact (Nat.card_of_subsingleton (⟨0,by subst i; rfl⟩ : Solutions w i)).symm
    · have : IsEmpty (Solutions w i) := ⟨fun x => by have := x.2; simp [weight] at this; omega⟩
      simp
  | succ n ih =>
    have hw' : ∀ j, 0 < Fin.tail w j := fun j => hw j.succ
    refine (row_correct (Fin.tail w) hw' (hw 0) _ (fun j hj => ?_) i (by omega)).trans
      (by rw [Fin.cons_self_tail])
    simpa [lookup,hj] using ih (Fin.tail w) hw' H j (by omega)

theorem infiniteWithZero {n h : ℕ} (w : Fin n → ℕ) (i : Fin n) (hz : w i = 0)
    (x : Solutions w h) : Infinite (Solutions w h) := by
  refine Infinite.of_injective (fun k : ℕ => (⟨Function.update x.1 i k,
    (Finset.sum_congr rfl fun j _ => ?_).trans x.2⟩ : Solutions w h)) fun k l q => ?_
  · obtain rfl | hj := eq_or_ne j i <;> simp [*]
  · simpa using congrFun (congrArg Subtype.val q) i

theorem feasible_iff {n : ℕ} (w : Fin n → ℕ) (h : ℕ) :
    Nonempty (Solutions w h) ↔ Nonempty (Solutions (positiveWeights w h) h) := by
  constructor <;> rintro ⟨x⟩
  · refine ⟨⟨fun i => if w i=0 then 0 else x.1 i,(Finset.sum_congr rfl fun i _ => ?_).trans x.2⟩⟩
    by_cases hz : w i=0 <;> simp [positiveWeights,hz]
  · refine ⟨⟨x.1,(Finset.sum_congr rfl fun i _ => ?_).trans x.2⟩⟩
    by_cases hz : w i=0
    · have := (term_le (positiveWeights w h) x.1 i).trans x.2.le
      simp only [positiveWeights,hz,if_true] at this
      have : x.1 i=0 := Nat.lt_one_iff.1 (Nat.lt_of_mul_lt_mul_left (a := h+1) (by omega))
      simp [this]
    · simp [positiveWeights,hz]

theorem classify_count {n : ℕ} (w : Fin n → ℕ) (h : ℕ) :
    (countAll w h = none ↔ Infinite (Solutions w h)) ∧
    (∀ k, countAll w h = some k ↔ Finite (Solutions w h) ∧ Nat.card (Solutions w h)=k) := by
  have hp : ∀ i, 0 < positiveWeights w h i := fun i => by unfold positiveWeights; split <;> omega
  have := (finite_card (h := h) hp).1
  have he := table_correct _ hp h h le_rfl
  by_cases hz : ∃ i, w i=0
  · rcases isEmpty_or_nonempty (Solutions w h) with hx | ⟨⟨x⟩⟩
    · have : IsEmpty (Solutions (positiveWeights w h) h) :=
        not_nonempty_iff.1 fun q => not_nonempty_iff.2 hx ((feasible_iff w h).2 q)
      simp [countAll,he,show Finite (Solutions w h) from inferInstance]
    · have := (feasible_iff w h).1 ⟨x⟩
      have := infiniteWithZero w _ hz.choose_spec x
      simp [countAll,he,hz,Nat.card_pos,this,this.not_finite]
  · have e : positiveWeights w h = w := funext fun i => if_neg fun hi => hz ⟨i,hi⟩
    rw [e] at he hp
    have := (finite_card (h := h) hp).1
    simp [countAll,e,he,hz,this]

end OMA.S_mo_182260

open OMA.S_mo_182260 in
theorem OMA.solution : type_of% @OMA.S_mo_182260.main := by
  refine ⟨classify_count,fun w hw h => ⟨table_correct w hw h,coord_bound hw,(finite_card hw).2⟩,
    fun {n} w h => ⟨coinEquiv w h,fun j => (coins_bound w h j).1,fun L hn hh hw => ?_⟩,
    fun w x => by simp [weight,mul_add,Finset.sum_add_distrib]⟩
  have hu := binary_bound w hn hh hw
  refine ⟨(target_lt w h).le.trans (le_trans ?_ hu),fun j => (coins_bound w h j).2.trans hu⟩
  have := (lt_base w h).1
  exact (Nat.mul_le_mul_left _ (show n+1 ≤ base w h^2 by nlinarith)).trans_eq (pow_add _ (n+1) 2).symm
