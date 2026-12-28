import CombUnipotent.Theory.SiegelRankOneInjective

/-! # The bracket and an invariant functional determine the entire kernel -/

noncomputable section

namespace BMSZ.Theory.SiegelRankOne
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module

namespace Algebra
variable {K I : Type} {χ : K → ℂ} [Fintype I] {V : I → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] {W : Type}
  [AddCommGroup W] [Module ℂ W]

structure Circle (B : Algebra χ W) : Prop where
  first : ∀ b, ∃ y : W, y ≠ 0 ∧ B.Weight (sign b) y
  finite : ∀ S : Submodule ℂ W, (∀ n y, B.Weight n y → y ∈ S) → S = ⊤

variable {B : Algebra χ W} (c : B.Circle) (μ : W →ₗ[ℂ] ℂ)
  (hμ : ∀ b x, μ (B.step b x) = 0) (hm : μ ≠ 0)
  (ht : B.Thin)

include hμ hm c in
theorem unit : ∃ x, B.Weight 0 x ∧ μ x = 1 := by
  by_contra! h
  apply hm
  apply LinearMap.ker_eq_top.mp
  apply c.finite
  intro n x hx
  by_cases hn : n = 0
  · subst n
    rw [LinearMap.mem_ker]
    by_contra he
    apply h ((μ x)⁻¹ • x)
    · intro k
      rw [map_smul,hx,zpow_zero,one_smul,one_smul]
    · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ he]
  exact vanishes μ hμ hn hx

include ht in
theorem projects {x : W} (hx : B.Weight 0 x) (hu : μ x = 1)
    {y : W} (hy : B.Weight 0 y) : y - μ y • x = 0 := by
  obtain ⟨a,rfl⟩ := ht _ _ _ hx hy (fun h ↦ by simp [h] at hu)
  rw [map_smul,hu,smul_eq_mul,mul_one,sub_self]

include hμ ht in
theorem endpoints {x : W} (hx : B.Weight 0 x) (hu : μ x = 1)
    (b : Bool) {w : W} (hw : B.Weight (sign b) w) (hn : w ≠ 0) : B.Extremal b w := by
  refine ⟨hn,hw,?_⟩
  have h := B.shift (!b) _ _ hw
  rw [show sign b + sign (!b) = 0 by cases b <;> decide] at h
  simpa [hμ] using projects μ ht hx hu h

variable {A : ∀ i, Algebra χ (V i)}
  {d : I → Bool} {v : ∀ i, V i} {w : I → W}
  (e : ∀ i, (A i).Extremal (d i) (v i)) (s : ∀ i, (A i).Simple)
  (u : ∀ i, B.Extremal (d i) (w i))

include ht hμ c in
theorem exhaustive (hd : Function.Surjective d) {x : W} (hx : B.Weight 0 x)
    (hu : μ x = 1) :
    ∀ y, y - μ y • x ∈ (joined e s u).range := by
  let p := (LinearMap.id : W →ₗ[ℂ] W) - μ.smulRight x
  suffices (joined e s u).range.comap p = ⊤ from fun y ↦
    (show y ∈ (joined e s u).range.comap p by rw [this]; trivial)
  apply c.finite
  intro n y hy
  change y - μ y • x ∈ (joined e s u).range
  by_cases hn : n = 0
  · subst n
    rw [projects μ ht hx hu hy]
    exact Submodule.zero_mem _
  rw [vanishes μ hμ hn hy,zero_smul,sub_zero]
  exact covers e s u hd ht hn hy

include c ht hμ hm e s in
theorem exact (hd : Function.Bijective d) :
    ∃ f : (∀ i, V i) →ₗ[ℂ] W, Intertwines A B f ∧ Function.Injective f ∧ μ.ker = f.range := by
  obtain ⟨x,hx,hu⟩ := unit c μ hμ hm
  choose y hn hy using c.first
  let U := fun i ↦ endpoints μ hμ ht hx hu (d i) (hy _) (hn _)
  refine ⟨joined e s U,compatible _ _ _,injective _ _ _ hd.1,le_antisymm ?_ ?_⟩
  · intro z hz
    have he := exhaustive c μ hμ ht e s U hd.2 hx hu z
    rw [LinearMap.mem_ker.mp hz,zero_smul,sub_zero] at he
    exact he
  · rintro _ ⟨q,rfl⟩
    exact zero_mean e s U μ hμ q

end Algebra

end BMSZ.Theory.SiegelRankOne
