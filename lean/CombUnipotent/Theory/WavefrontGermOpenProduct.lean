import CombUnipotent.Theory.WavefrontGermLeviClosed

/-! # The product of two complementary subgroups is open in the parabolic -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

theorem open_multiply {H L N : Type} [Group H] [Group L] [Group N]
    [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace N]
    [IsTopologicalGroup H] [IsTopologicalGroup L] [IsTopologicalGroup N]
    [T2Space H] [BaireSpace H] [SigmaCompactSpace L] [SigmaCompactSpace N]
    (i : L →* H) (j : N →* H) (hi : Continuous i) (hj : Continuous j)
    (hs : ∀ x, ∃ l n, x = i l * j n) :
    IsOpenMap (fun z : L × N ↦ i z.1 * j z.2) := by
  let act : MulAction (L × N) H := {
    smul g x := i g.1 * x * (j g.2)⁻¹
    one_smul x := by
      change i 1 * x * (j 1)⁻¹ = x
      simp
    mul_smul g h x := by
      change i (g.1*h.1) * x * (j (g.2*h.2))⁻¹ =
        i g.1 * (i h.1 * x * (j h.2)⁻¹) * (j g.2)⁻¹
      simp [mul_assoc] }
  have : ContinuousSMul (L × N) H := by
    constructor
    change Continuous (fun z : (L × N) × H ↦ i z.1.1 * z.2 * (j z.1.2)⁻¹)
    fun_prop
  have : MulAction.IsPretransitive (L × N) H := by
    constructor
    intro x y
    obtain ⟨l₁,n₁,rfl⟩ := hs x
    obtain ⟨l₂,n₂,rfl⟩ := hs y
    refine ⟨(l₂*l₁⁻¹,n₂⁻¹*n₁),?_⟩
    change i (l₂*l₁⁻¹) * (i l₁ * j n₁) * (j (n₂⁻¹*n₁))⁻¹ = i l₂ * j n₂
    rw [map_mul,map_mul,map_inv,map_inv]
    group
  let e := (Homeomorph.refl L).prodCongr (Homeomorph.inv N)
  have ho := (isOpenMap_smul_of_sigmaCompact (G := L × N) (1 : H)).comp e.isOpenMap
  have he : (fun z : L × N ↦ i z.1 * j z.2) = (fun z : L × N ↦ z • (1 : H)) ∘ e := by
    funext z
    change i z.1 * j z.2 = i z.1 * 1 * (j z.2⁻¹)⁻¹
    rw [mul_one,map_inv,inv_inv]
  rwa [he]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
