import CombUnipotent.Analytic.ChainCoordinates

/-! # Separation of heads and injectivity along a string -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan BMSZ.Orbit.StringSpace
attribute [local instance 100] LieRing.ofAssociativeRing

theorem chain_head_power_injective {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ
    V} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (i j : ℕ) (hj : j ≤ i) :
    Function.Injective (fun x : H i ↦ (T ^ j) x.val) := by
  intro x y hxy
  change (T ^ j) x.val = (T ^ j) y.val at hxy
  have hkill : (T ^ j) (x.val - y.val) = 0 := by
    rw [map_sub, hxy, sub_self]
  have he : T ^ i = T ^ (i - j) * T ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  have hker : x.val - y.val ∈ LinearMap.ker (T ^ i) := by
    rw [LinearMap.mem_ker, he, Module.End.mul_apply, hkill, map_zero]
  apply Subtype.ext
  apply sub_eq_zero.mp
  exact Submodule.disjoint_def.mp (hh i).disjoint _ (Jordan.lower_small T i hker)
    ((H i).sub_mem x.property y.property)

theorem chain_head_separation {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ V} {T
    : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (i j : ℕ) (hij : i < j) :
    Disjoint (H i) (H j) := by
  rw [Submodule.disjoint_def]
  intro x hxi hxj
  have hx : (T ^ (i + 1)) x = 0 :=
    LinearMap.mem_ker.mp ((hh i).le hxi)
  have he : T ^ j = T ^ (j - (i + 1)) * T ^ (i + 1) := by
    rw [← pow_add, Nat.sub_add_cancel hij]
  have hk : x ∈ LinearMap.ker (T ^ j) := by
    rw [LinearMap.mem_ker, he, Module.End.mul_apply, hx, map_zero]
  have hl : x ∈ Jordan.lower T j := Jordan.lower_small T j hk
  apply Submodule.disjoint_def.mp (hh j).disjoint <;> assumption

end BMSZ.Counting.Analytic
