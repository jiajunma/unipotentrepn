import CombUnipotent.Howe.AlgebraicCriterion
import CombUnipotent.Howe.FullAscending
import CombUnipotent.Howe.PolynomialAction

/-!
# Application of the algebraic criterion to the full Fock quotient

The only further property used here is finite compact multiplicity
for the prescribed target action. The argument applies to every
realization, including the zero module.
-/

noncomputable section
namespace BMSZ.AC

open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}

open Analysis.SectionTen.HarishChandra

namespace Model
variable (Z : Model s t α β b)

theorem length_of_compact (hs : Sheet s) (ht : ClassicalCover t)
    (M : HC s X) (hl : M.FiniteLength) (T : HC t (Z.Full M))
    (hr : Z.Realizes M T) (hf : FiniteTypes T.K) : T.FiniteLength :=
  T.finiteLength_of_acc ht (Z.ascending hs X M hl T hr) hf

theorem algebraic_length_of_compact
    (h : ClassicalCover s → ClassicalCover t →
      Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature →
      ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC s X), M.FiniteLength →
        ∀ T : HC t (Z.Full M), Z.Realizes M T → FiniteTypes T.K) :
    AlgebraicLength Z := by
  intro hs ht hv X _ _ M hl
  obtain ⟨T,hr,_⟩ := Z.realization ht hv X M
  exact ⟨T,hr,Z.length_of_compact hs.sheets ht M hl T hr (h hs ht hv X M hl T hr)⟩

end Model
end BMSZ.AC
