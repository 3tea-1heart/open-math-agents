import OMAStatements.S_mo_271067

open OMA.S_mo_271067

private theorem inv_inv_eq {G : Type} (grp : Grp G) (a : G) : grp.inv (grp.inv a) = a := by
  have h1 : grp.mul (grp.inv (grp.inv a)) (grp.inv a) = grp.one := grp.inv_mul (grp.inv a)
  calc grp.inv (grp.inv a)
      = grp.mul (grp.inv (grp.inv a)) grp.one := (grp.mul_one _).symm
    _ = grp.mul (grp.inv (grp.inv a)) (grp.mul (grp.inv a) a) := by rw [grp.inv_mul]
    _ = grp.mul (grp.mul (grp.inv (grp.inv a)) (grp.inv a)) a := (grp.mul_assoc _ _ _).symm
    _ = grp.mul grp.one a := by rw [h1]
    _ = a := grp.one_mul a

private theorem inv_mul_rev {G : Type} (grp : Grp G) (a b : G) :
    grp.inv (grp.mul a b) = grp.mul (grp.inv b) (grp.inv a) := by
  have h : grp.mul (grp.mul (grp.inv b) (grp.inv a)) (grp.mul a b) = grp.one := by
    calc grp.mul (grp.mul (grp.inv b) (grp.inv a)) (grp.mul a b)
        = grp.mul (grp.inv b) (grp.mul (grp.inv a) (grp.mul a b)) := grp.mul_assoc _ _ _
      _ = grp.mul (grp.inv b) (grp.mul (grp.mul (grp.inv a) a) b) := by rw [grp.mul_assoc]
      _ = grp.mul (grp.inv b) (grp.mul grp.one b) := by rw [grp.inv_mul]
      _ = grp.mul (grp.inv b) b := by rw [grp.one_mul]
      _ = grp.one := grp.inv_mul b
  calc grp.inv (grp.mul a b)
      = grp.mul grp.one (grp.inv (grp.mul a b)) := (grp.one_mul _).symm
    _ = grp.mul (grp.mul (grp.mul (grp.inv b) (grp.inv a)) (grp.mul a b)) (grp.inv (grp.mul a b)) := by rw [h]
    _ = grp.mul (grp.mul (grp.inv b) (grp.inv a)) (grp.mul (grp.mul a b) (grp.inv (grp.mul a b))) := grp.mul_assoc _ _ _
    _ = grp.mul (grp.mul (grp.inv b) (grp.inv a)) grp.one := by rw [grp.mul_inv]
    _ = grp.mul (grp.inv b) (grp.inv a) := grp.mul_one _

theorem OMA.solution : type_of% @OMA.S_mo_271067.main := by
  intro G grp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    exact ⟨grp.one, by rw [grp.one_mul, show grp.inv grp.one = grp.one by
      have := grp.mul_one (grp.inv grp.one); rw [← this, grp.inv_mul], grp.mul_one]⟩
  · intro a b ⟨g, hg⟩
    refine ⟨grp.inv g, ?_⟩
    rw [← hg, inv_inv_eq]
    calc grp.mul (grp.mul (grp.inv g) (grp.mul (grp.mul g a) (grp.inv g))) g
        = grp.mul (grp.inv g) (grp.mul (grp.mul (grp.mul g a) (grp.inv g)) g) := grp.mul_assoc _ _ _
      _ = grp.mul (grp.inv g) (grp.mul (grp.mul g a) (grp.mul (grp.inv g) g)) := by rw [grp.mul_assoc]
      _ = grp.mul (grp.inv g) (grp.mul (grp.mul g a) grp.one) := by rw [grp.inv_mul]
      _ = grp.mul (grp.inv g) (grp.mul g a) := by rw [grp.mul_one]
      _ = grp.mul (grp.mul (grp.inv g) g) a := (grp.mul_assoc _ _ _).symm
      _ = grp.mul grp.one a := by rw [grp.inv_mul]
      _ = a := grp.one_mul a
  · intro a b c ⟨g1, h1⟩ ⟨g2, h2⟩
    refine ⟨grp.mul g2 g1, ?_⟩
    rw [inv_mul_rev, ← h2, ← h1]
    simp only [grp.mul_assoc]
  · intro a
    constructor
    · intro hz b ⟨g, hg⟩
      rw [← hg, hz g, grp.mul_assoc, grp.mul_inv, grp.mul_one]
    · intro hs g
      have hb := hs (grp.mul (grp.mul g a) (grp.inv g)) ⟨g, rfl⟩
      calc grp.mul g a
          = grp.mul (grp.mul g a) grp.one := (grp.mul_one _).symm
        _ = grp.mul (grp.mul g a) (grp.mul (grp.inv g) g) := by rw [grp.inv_mul]
        _ = grp.mul (grp.mul (grp.mul g a) (grp.inv g)) g := (grp.mul_assoc _ _ _).symm
        _ = grp.mul a g := by rw [hb]
