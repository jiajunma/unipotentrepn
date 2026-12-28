import CombUnipotent.Theory.GoodIntegralOscillatorCWFull

/-! # Compact type multiplicity of scalar induction by evaluation at the identity -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms

namespace CW

variable {R : ClassicalGroup} {X Y : Type}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {π : R.G →* (X →L[ℂ] X)} {σ : R.G →* (Y →L[ℂ] Y)}

/-- Admissibility for inverse compact convolution. -/
abbrev Rank (R : ClassicalGroup) {E : Type}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (t : R.G →* (E →L[ℂ] E)) := Admissible R.dk R.native.K.subtype t

theorem scalar_multiplicity {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
    {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
    {ψ : u.frame.native.large →* ℂ} {L : Sections R}
    (b : ScalarSection u ψ L) : FiniteMultiplicity R.native.K.subtype L.τ := by
  intro S hs _ hS
  let H := homSpace R.native.K.subtype L.τ S
  let a : H →ₗ[ℂ] Module.Dual ℂ S := {
    toFun T := ((ContinuousMap.evalCLM ℂ 1).comp b.compact).toLinearMap.comp T.val
    map_add' := by intro T U; ext x; simp
    map_smul' := by intro c T; ext x; simp }
  apply FiniteDimensional.of_injective a
  intro T U h
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  apply b.inj
  apply ContinuousMap.ext
  intro k
  let g : S := ⟨fun x ↦ f.val (x*k),hS _ _ f.prop⟩
  have hh := DFunLike.congr_fun h g
  change b.compact (T.val g) 1 = b.compact (U.val g) 1 at hh
  rw [T.prop k f g (fun _ ↦ rfl),U.prop k f g (fun _ ↦ rfl),b.translate,b.translate] at hh
  exact hh

theorem scalar_rank {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
    {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
    {ψ : u.frame.native.large →* ℂ} {L : Sections R}
    (b : ScalarSection u ψ L) (h : ModuleOf R L.τ) : Rank R L.τ := by
  exact InductionStep.admissible h.frechet.complete h.inverse
    ((finiteMultiplicity_iff R.native.K.subtype L.τ R.dk).mp (scalar_multiplicity b))

end CW
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
