import CombUnipotent.Theory.WavefrontGermLevi

/-! # The normalized Levi covariance on the actual section space -/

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

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  (π : A.G →* (E →L[ℂ] E)) (ψ : u.frame.native.large →* ℂ)

theorem translates {Y : Sections U} (V : VectorSection u ψ π Y)
    (g y : U.G) (v : Y.X) :
    V.ev y ((sectionAction Y).act g v) = V.ev (y*g) v :=
  V.right g y v

variable [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E]

def leviAction : Action (LeviCover u) := twist π (linearCharacter u ψ)

theorem covariance {Y : Sections U} (V : VectorSection u ψ π Y)
    (l : LeviCover u) (y : U.G) (v : Y.X) :
    V.ev (embed u l * y) v =
      (Real.sqrt (modulus u l) : ℂ) • (leviAction u π ψ).act l (V.ev y v) := by
  let r := includeBlock u l.2
  have h := (V.normalized v).middle l.1 (u.frame.embedding l.1 * (r.val * y))
  have h' := (V.normalized v).small r (r.val * y)
  simp only [map_inv,inv_mul_cancel_left] at h h'
  change V.ev (u.frame.embedding l.1 * r.val * y) v =
    (Real.sqrt (modulus u l) : ℂ) • (linearCharacter u ψ l.2 • π l.1 (V.ev y v))
  rw [mul_assoc,← h,← h',map_smul,smul_smul]
  rfl

end BMSZ.Theory.WavefrontRow.Incidence.Germs
