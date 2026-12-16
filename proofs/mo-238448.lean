import OMAStatements.S_mo_238448

open OMA.S_mo_238448

namespace OMA.Gadget238448

variable {n m k : ℕ} {s t : Fin m → Fin n}

def base (v : Fin n) (i : Fin (m + 1)) : Edge n m := Sum.inl (v, i)

def side (v : Fin n) (i : Fin m) (b : Bool) : Edge n m := Sum.inr (v, i, b)

def key (d : ℕ) : Edge n m → Fin n × ℕ
  | .inl (v, i) => (v, i.val)
  | .inr (v, i, _) => (v, i.val + d)

def tag : Edge n m → Fin 3
  | .inl _ => 0
  | .inr (_, _, b) => if b then 2 else 1

lemma key_one (e : Edge n m) : key 1 e = first e := by
  rcases e with ⟨v,i⟩ | ⟨v,i,b⟩ <;> rfl

lemma key_zero (e : Edge n m) : key 0 e = second e := by
  rcases e with ⟨v,i⟩ | ⟨v,i,b⟩ <;> rfl

lemma key_tag (d : ℕ) (e f : Edge n m) (h : key d e = key d f)
    (ht : tag e = tag f) : e = f := by
  rcases e with ⟨v,i⟩ | ⟨v,i,b⟩ <;> rcases f with ⟨w,j⟩ | ⟨w,j,a⟩
  · simpa [key, Fin.ext_iff] using h
  · cases a <;> simp [tag] at ht
  · cases b <;> simp [tag] at ht
  · cases b <;> cases a <;> simp_all [key, tag, Fin.ext_iff]

lemma third_endpoint (i : Fin m) (v : Fin n) (h : v = s i ∨ v = t i) :
    third s t (base v i.castSucc) = Sum.inl i := by
  simp only [third, base, Fin.val_castSucc, dif_pos i.isLt, if_pos h]

lemma third_cases (e : Edge n m) : third s t e = Sum.inr e ∨
    ∃ i : Fin m, third s t e = Sum.inl i ∧
      (e = base (s i) i.castSucc ∨ e = base (t i) i.castSucc) := by
  rcases e with ⟨v,j⟩ | ⟨v,j,b⟩
  · by_cases hj : j.val < m
    · let i : Fin m := ⟨j.val, hj⟩
      have hi : i.castSucc = j := Fin.ext rfl
      by_cases hv : v = s i ∨ v = t i
      · have hh := third_endpoint i v hv
        rw [hi] at hh
        refine Or.inr ⟨i, hh, ?_⟩
        rw [hi]
        rcases hv with hv | hv <;> simp [base, hv]
      · left
        simp only [third, dif_pos hj]
        exact if_neg hv
    · exact Or.inl (by simp only [third, dif_neg hj])
  · exact Or.inl rfl

lemma third_pair {e f : Edge n m} (h : third s t e = third s t f) :
    e = f ∨ ∃ i : Fin m,
      (e = base (s i) i.castSucc ∧ f = base (t i) i.castSucc) ∨
      (e = base (t i) i.castSucc ∧ f = base (s i) i.castSucc) := by
  rcases third_cases (s := s) (t := t) e with he | ⟨i, he, hi⟩ <;>
    rcases third_cases (s := s) (t := t) f with hf | ⟨j, hf, hj⟩ <;> rw [he, hf] at h
  · exact Or.inl (Sum.inr.inj h)
  · contradiction
  · contradiction
  · cases Sum.inl.inj h
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact Or.inl (hi.trans hj.symm)
    · exact Or.inr ⟨_, Or.inl ⟨hi, hj⟩⟩
    · exact Or.inr ⟨_, Or.inr ⟨hi, hj⟩⟩
    · exact Or.inl (hi.trans hj.symm)

lemma remaining_colour : ∀ a b x y : Fin 3,
    a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y := by decide

lemma cancel_colour : ∀ a x y : Fin 3, a + x = a + y → x = y := by decide

def paint (c : Fin n → Fin 3) (e : Edge n m) : Fin 3 := c (key 0 e).1 + tag e

lemma paint_base (c : Fin n → Fin 3) (v : Fin n) (i : Fin (m + 1)) :
    paint c (base v i) = c v := by
  simp [paint, key, tag, base]

lemma paint_key (c : Fin n → Fin 3) (d : ℕ) (e f : Edge n m) (h : key d e = key d f)
    (hc : paint c e = paint c f) : e = f := by
  have hv (g : Edge n m) : (key 0 g).1 = (key d g).1 := by
    rcases g with ⟨v,i⟩ | ⟨v,i,b⟩ <;> rfl
  have huv : (key 0 e).1 = (key 0 f).1 := by rw [hv e, hv f, h]
  unfold paint at hc
  rw [← huv] at hc
  exact key_tag d e f h (cancel_colour _ _ _ hc)

lemma forward_colour (h : GraphColour s t) : HyperColour (k := k) s t := by
  obtain ⟨c, hc⟩ := h
  refine ⟨paint c, ?_⟩
  rintro e f hne ⟨j, hj⟩ hp
  unfold coord at hj
  by_cases h0 : j.val = 0
  · simp [h0, ← key_one] at hj
    exact hne (paint_key c 1 e f hj hp)
  by_cases h1 : j.val = 1
  · simp [h1, ← key_zero] at hj
    exact hne (paint_key c 0 e f hj hp)
  by_cases h2 : j.val = 2
  · simp [h2] at hj
    rcases third_pair hj with hef | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hne hef
    · exact hc i (by simpa only [paint_base] using hp)
    · exact hc i (by simpa only [paint_base] using hp.symm)
  · simp [h0, h1, h2] at hj
    exact hne hj

lemma backward_colour (hk : 3 ≤ k) (hst : ∀ i, s i ≠ t i)
    (h : HyperColour (k := k) s t) : GraphColour s t := by
  obtain ⟨c, hc⟩ := h
  let j0 : Fin k := ⟨0, by omega⟩
  let j1 : Fin k := ⟨1, by omega⟩
  let j2 : Fin k := ⟨2, by omega⟩
  have mono (v : Fin n) (i : Fin m) : c (base v i.castSucc) = c (base v i.succ) := by
    have hb : c (side v i false) ≠ c (side v i true) :=
      hc _ _ (by simp [side]) ⟨j1, by simp [j1, coord, second, side]⟩
    have h0 (b : Bool) : c (base v i.castSucc) ≠ c (side v i b) :=
      hc _ _ (by simp [base, side]) ⟨j1, by simp [j1, coord, second, base, side]⟩
    have h1 (b : Bool) : c (base v i.succ) ≠ c (side v i b) :=
      hc _ _ (by simp [base, side]) ⟨j0, by simp [j0, coord, first, base, side]⟩
    exact remaining_colour _ _ _ _ hb (h0 false) (h0 true) (h1 false) (h1 true)
  have constant (v : Fin n) (i : Fin (m + 1)) : c (base v i) = c (base v 0) :=
    Fin.induction rfl (fun j ih => (mono v j).symm.trans ih) i
  refine ⟨fun v => c (base v 0), fun i => ?_⟩
  change c (base (s i) 0) ≠ c (base (t i) 0)
  rw [← constant (s i) i.castSucc, ← constant (t i) i.castSucc]
  apply hc _ _ (by simpa [base] using hst i)
  refine ⟨j2, ?_⟩
  simp [j2, coord, third_endpoint i (s i) (Or.inl rfl), third_endpoint i (t i) (Or.inr rfl)]

lemma injective_coord (hk : 3 ≤ k) :
    Function.Injective (fun (e : Edge n m) (j : Fin k) => coord s t e j) := by
  intro e f h
  let j0 : Fin k := ⟨0, by omega⟩
  let j2 : Fin k := ⟨2, by omega⟩
  have h0 : key 1 e = key 1 f := by simpa [j0, coord, key_one] using congrFun h j0
  have h2 : third s t e = third s t f := by simpa [j2, coord] using congrFun h j2
  apply key_tag 1 e f h0
  rcases third_pair h2 with rfl | ⟨i, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;> rfl

end OMA.Gadget238448

open OMA.Gadget238448

theorem OMA.solution : type_of% @OMA.S_mo_238448.main := by
  intro n m k hk s t hst
  refine ⟨injective_coord hk, ?_, ⟨forward_colour, backward_colour hk hst⟩⟩
  simp [Edge, Fintype.card_sum, Fintype.card_prod]
  ring
