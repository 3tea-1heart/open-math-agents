import OMAReductions.R_mo_210824_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ABC, license Apache-2.0).
本文件改编自 lefttosolve2/open-math-agents 的 ABC.abc.variants.lt_constant_mul.R3
（bd0e247d53f7dc9f5b3c7e3d87b170bc55760773，Apache-2.0）。
调整导入、命名空间和归约结论，直接使用有理数 abc 的非严格不等式。
-/

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical
open Filter
open scoped Pointwise
variable {S : Type} {m : Mode} {a : Obj S}
theorem stable_ray [Fintype S] [Nonempty S] (ha : a.Allowed m) : Stable (ray m a) where
  entry {k} hk := by
    let z := Traj.konst (a ^ k) (ha.pow k)
    let y := Traj.sample hk (ray m a ^ k)
    have g : Tx (ray m a) (y * z) := by
      refine Tx.of_dvd (Eventually.of_forall (fun n => ?_))
      rw [ray_atN ha]
      rintro _ rfl
      change ∃ _ ∈ (ray m a ^ k).atN (n / k) * ({a ^ k} : Set (Obj S)), _
      rw [Traj.pow_atN, ray_atN ha, Set.singleton_pow, Set.singleton_mul_singleton,
        ← pow_mul, ← pow_add]
      exact ⟨_, Set.mem_singleton _, pow_dvd_pow _ (Nat.lt_div_mul_add hk).le⟩
    have h : Tx z 1 := Tx.konst _ _
    exact g.trans (by simpa only [mul_one] using tx_compatible.mul_left y h)
  exit {k} hk := by
    refine Tx.of_dvd (Eventually.of_forall (fun n => ?_))
    rw [Traj.sample_atN, Traj.pow_atN, ray_atN ha, ray_atN ha, Set.singleton_pow, ← pow_mul]
    rintro _ rfl
    exact ⟨_, Set.mem_singleton _, pow_dvd_pow _ (Nat.div_mul_le_self ..)⟩

end OAI.NumberTheory.Transcendence.Tensor.Tropical
theorem OMA.solution : OMA.R_mo_210824_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := fun {S m a} _ _ ha => @OAI.NumberTheory.Transcendence.Tensor.Tropical.stable_ray S m a _ _ ha
