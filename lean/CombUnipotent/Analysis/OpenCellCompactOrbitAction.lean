import CombUnipotent.Analysis.OpenCellCompactOrbitValues

/-! # The full compact action and both scalar restrictions from one parabolic model -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
variable {J K Ω : Type*} [Group J] [Group K] [TopologicalSpace J] [TopologicalSpace K]
  [TopologicalSpace Ω] [MeasurableSpace K]
  {P : Subgroup J} {p : J → Ω} {i : K →* J} {δ : J → ℝ≥0} {dk : Measure K}
variable {G H X : Type*} [Group G] [Group H] [Group X]
  {a : G →* J} {b : H →* J} {m : G →* H} {j : X →* H}
variable {F V : Type*}
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {l : F →L[ℂ] C(K,ℂ)} {r : V →L[ℂ] C(K,ℂ)}
  {f : F → H → ℂ} {v : V → H → ℂ}

variable (L : Values P i b l f) (U : Values P i b r v) (R : OrbitModel P p i δ dk)
  (hδ : ∀ t ∈ P, L.scalar t * U.scalar t = (δ t : ℂ))
  {π : J →* (F →L[ℂ] F)} {σ : J →* (V →L[ℂ] V)}
include L U R hδ


omit U hδ in
theorem Values.translate
    (hπ : ∀ g x t, L.value (π g x) t = L.value x (t*g))
    {g : J} {k k' : K} (he : p (i k') = p (i k * g)) (x : F) :
    l (π g x) k = L.scalar (i k * g * (i k')⁻¹) * l x k' := by
  rw [← L.compact,hπ]
  exact L.compare R he.symm x

variable [IsTopologicalAddGroup F] [IsTopologicalAddGroup V]

theorem Values.ambient
    (hπ : ∀ g x t, L.value (π g x) t = L.value x (t*g))
    (hσ : ∀ g x t, U.value (σ g x) t = U.value x (t*g))
    (h₁ : Opposite l r) (h₂ : Opposite r l)
    (hL : ∀ x, Continuous fun k ↦ π (i k) x)
    (hU : ∀ y, Continuous fun k ↦ σ (i k) y) :
    AmbientAction dk i π σ l r := by
  refine ⟨h₁,h₂,fun k x ↦ ?_,hL,hU,fun g ↦ ?_⟩
  · rw [← L.compact,hπ,map_one,one_mul,L.compact]
  obtain ⟨C,hC⟩ := R.jacobian g
  refine ⟨C,_,_,?_,fun x k ↦ L.translate R hπ (hC k).1 x,
    fun y k ↦ U.translate R hσ (hC k).1 y⟩
  intro k
  rw [L.product U R hδ (hC k).1.symm,(hC k).2]

omit U R hδ [IsTopologicalAddGroup F] [IsTopologicalAddGroup V]
  [TopologicalSpace J] [MeasurableSpace K] in
theorem Values.middle (D : Double P δ a b m)
    {χ : G →* ℂ} (hχ : ∀ g, L.scalar (a g * b (m g)) = χ g)
    (hπ : ∀ g x t, L.value (π g x) t = L.value x (t*g)) (g x y) :
    f (π (a g) x) y = χ g * f x (m g⁻¹ * y) := by
  have e : b y * a g = (a g * b (m g)) * b (m g⁻¹*y) := by
    rw [map_mul,map_inv,map_inv,← mul_assoc,mul_inv_cancel_right,(D.commute _ _).eq]
  rw [← L.target,hπ,e,L.left _ (D.diagonal _),hχ,L.target]

end Compact
end BMSZ.Analysis.OpenCell
