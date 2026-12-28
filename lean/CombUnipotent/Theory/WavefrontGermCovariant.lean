import CombUnipotent.Theory.WavefrontGermPositive
import CombUnipotent.Theory.WavefrontGermRadical

/-! # Normalized sections on the embedded real Levi and radical -/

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

variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
    (π : A.G →* (E →L[ℂ] E)) (ψ : u.frame.native.large →* ℂ)
    (hπ : InductionStep.Genuine A.native.defining π)
    (hψ : u.frame.native.Natural ψ)

def Covariant (hπ : InductionStep.Genuine A.native.defining π)
    (hψ : u.frame.native.Natural ψ) (f : U.G → E) : Prop :=
  ∀ (l : Levi u) (n : u.frame.native.par.N) y,
    f (l.val * n.val * y) =
      (Real.sqrt (delta u l) : ℂ) • (inducing u π ψ hπ hψ).act l (f y)

theorem covariant {f : U.G → E} (hf : Normalized u ψ π f) :
    Covariant u π ψ hπ hψ f := by
  intro l n y
  obtain ⟨l,rfl⟩ := (embed u).rangeRestrict_surjective l
  obtain ⟨t,he,ht⟩ := radical_scalar u ψ n
  have hi := hf.small t (t.val * y)
  rw [inv_mul_cancel_left,ht,one_smul,he] at hi
  let r := includeBlock u l.2
  have h := hf.middle l.1 (u.frame.embedding l.1 * (r.val * (n.val*y)))
  have h' := hf.small r (r.val * (n.val*y))
  simp only [map_inv,inv_mul_cancel_left] at h h'
  rw [delta_apply,inducing_apply]
  change f (u.frame.embedding l.1 * r.val * n.val * y) =
    (Real.sqrt (modulus u l) : ℂ) • (linearCharacter u ψ l.2 • π l.1 (f y))
  rw [mul_assoc,mul_assoc,← h,← h',← hi,map_smul,smul_smul]
  rfl

end BMSZ.Theory.WavefrontRow.Incidence.Germs
