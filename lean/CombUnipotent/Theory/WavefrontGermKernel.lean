import CombUnipotent.Theory.WavefrontGermDiagonal

/-! # Descent of the Levi action across the common finite kernel -/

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

set_option maxHeartbeats 1600000 in
theorem kernel (hπ : InductionStep.Genuine A.native.defining π)
    (hψ : u.frame.native.Natural ψ) (l : LeviCover u) (hl : embed u l = 1) (x : E) :
    (leviAction u π ψ).act l x = x := by
  let p := u.frame.native
  change u.frame.embedding l.1 * l.2.val = 1 at hl
  have h : u.frame.embedding l.1 = p.W.small.subtype (includeBlock u l.2)⁻¹ :=
    eq_inv_of_mul_eq_one_left hl
  have he := overlap_trivial (Y := p.Y) h
  have h' := F.overlap u.C₀ k p.diagonal π ψ hπ
    (fun e t h₀ ↦ hψ.genuine e t ((u.C₃.kernel _).mp h₀))
  have hf : diagonalLift p.diagonal l.1 * smallLift p.diagonal (includeBlock u l.2) =
      ⟨F.j l.1,overlap_mem p.diagonal l.1 he⟩ := by
    apply Subtype.ext
    change F.j l.1 * F.ι (u.frame.embedding l.1) * F.ι l.2.val = F.j l.1
    rw [mul_assoc,← map_mul,hl,map_one,mul_one]
  have hz := h' l.1 he x
  rw [← hf,map_mul,diagonal_trivial u ψ hψ,one_mul] at hz
  exact hz

end BMSZ.Theory.WavefrontRow.Incidence.Germs
