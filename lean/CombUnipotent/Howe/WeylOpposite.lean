import CombUnipotent.Howe.WeylAveraging

/-!
# Each invariant image belongs to the opposite image

Restrict the invariance of the input to the positive compact
group on that side. Its fixed algebra is the opposite image.
-/

noncomputable section
namespace BMSZ.Howe
open Module Analysis.SectionTen.Moment Fock ClassicalSpace
open Complex (I)
open scoped Classical

open BMSZ.AC BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Theory.Annihilator
open BMSZ.Counting.Continuation UniversalEnvelopingAlgebra
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [AddCommGroup X] [Module ℂ X]
  {P : ClassicalSpace V} {Q : ClassicalSpace W} (hd : P.IsHoweDual Q)
  {ρ : (V →ₗ[ℂ] W) →ₗ[ℂ] End ℂ X}
  (h : Quantization.CCR (P.howeSpace Q hd) ρ)

open AC.Isometry CenterImage
variable [Nontrivial X]

theorem invariant_target {u : AC.Symbols.algebra P} (hu : u ∈ fullInvariants P) :
    targetWeyl hd h u ∈ (sourceWeyl hd h).range := by
  rw [sourceWeyl_range]
  change (targetIn hd h u).val ∈ (weyl h).fixedInside _
  apply ((weyl h).fixedInside_mem _).mpr
  rintro _ ⟨a,rfl⟩ f e
  let k : P.isometryGroup := ⟨a.val,a.prop.1.1⟩
  exact (targetIn_natural hd h k 1 f e u).trans (congrArg _ (hu k))

theorem invariant_source {v : AC.Symbols.algebra Q} (hv : v ∈ fullInvariants Q) :
    sourceWeyl hd h v ∈ (targetWeyl hd h).range := by
  rw [targetWeyl_range]
  change (sourceIn hd h v).val ∈ (weyl h).fixedInside _
  apply ((weyl h).fixedInside_mem _).mpr
  rintro _ ⟨b,rfl⟩ f e
  let k : Q.isometryGroup := ⟨b.val,b.prop.1.1⟩
  exact (sourceIn_natural hd h 1 k f e v).trans (congrArg _ (hv k))

end BMSZ.Howe
