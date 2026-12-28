import CombUnipotent.Theory.GoodIntegralOscillatorLadderTarget

/-! # The image of finite creation words in an admissible Hausdorff quotient -/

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


namespace Orbital
open Ladder
open SiegelDistribution
open SiegelSeed ClassicalSpace CompactFrame
open scoped SchwartzMap
attribute [local instance] locally σfinite inv
variable {S A U R : ClassicalGroup} {l m n : ℕ} {d : ClassicalGroup.Diagram S A U R l m n}
  {D : SiegelSeed.Frame R.space} {k : K n} {r κ : ℕ}
  (a : SiegelDistribution.Aligned D d.D₀.howe d.D₀.basis k)
  (h : Appears S.sig A.sig U.sig r κ) (ph : d.Phases)

attribute [local instance] dk_inv

def classes (d : ClassicalGroup.Diagram S A U R l m n) (k : K n) :=
  (algebraic n).map (quotient d k).toLinearMap

theorem classes_dense : Dense (classes d k : Set (Space d.ambient)) :=
  (quotient_onto d k).denseRange.dense_image (quotient d k).continuous (Ladder.dense n)

theorem classes_stable (b : R.native.K) (x : Space d.ambient) (hx : x ∈ classes d k) :
    residual d.ambient b.val x ∈ classes d k := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨r,hr⟩ := exists_cutoff hu
  exact ⟨_,from_cutoff (target_cutoff (d := d) (k := k) b r u hr),(target_quotient _ _).symm⟩

theorem classes_finite (x : Space d.ambient) (hx : x ∈ classes d k) :
    FiniteOrbit R.native.K.subtype (residual d.ambient) x := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨r,hr⟩ := exists_cutoff hu
  let V := (cutoff n r).map (quotient d k).toLinearMap
  have : Module.Finite ℂ V := Module.Finite.of_fg
    ((Module.Finite.iff_fg.mp (cutoff_finite n r)).map _)
  apply Submodule.finiteDimensional_of_le (S₂ := V)
  apply Submodule.span_le.mpr
  rintro _ ⟨b,rfl⟩
  exact ⟨_,target_cutoff (d := d) (k := k) b r u hr,(target_quotient _ _).symm⟩

theorem classes_eq (ha : Admissible R.dk R.native.K.subtype (residual d.ambient)) :
    classes d k = Rallis.finite d.ambient := by
  let Ω := d.ambient
  let : UniformSpace (Space Ω) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (Space Ω) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (Space Ω) := complete Ω
  have : BaireSpace (Space Ω) := frechet_baire _
  refine le_antisymm (fun x hx ↦ classes_finite x hx) ?_
  intro x hx
  exact Moment.Fock.finite_mem_of_dense
    (fun x ↦ (trivial_strong Ω x).comp continuous_subtypeVal) ha
    classes_dense classes_stable classes_finite hx

end Orbital
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
