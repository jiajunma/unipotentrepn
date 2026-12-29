import CombUnipotent.AC.Ideal
import CombUnipotent.Analysis.IntegralCycleReflectionVacuum

/-! # From the ideal power bound to the annihilator bound

The length assertion concerns the full algebraic tensor quotient. No
convergence, stable range, or nonzero condition is part of its statement.
-/

noncomputable section

namespace BMSZ.LocalAssumptions
open Analysis.SectionTen.Moment ClassicalSpace ClassicalSpace.PolarOrbit

/-- The comparison for a fixed cover and a fixed diagram, issue 49. -/
class GradedSupport {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] {Q : ClassicalSpace V} (s : Cover G Q) (xs : DualPart) : Prop where
  compare : AC.VoganComparison s xs

end BMSZ.LocalAssumptions

namespace BMSZ.AC
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit LocalAssumptions

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {xs ys : DualPart} (Z : Model s t α β b)

/-- The target on the full quotient has the prescribed Lie and compact actions. -/
def Model.Realizes (M : HC s X) (T : HC t (Z.Full M)) : Prop :=
  (∀ h, T.K h = Z.K M h) ∧ (∀ A, T.D A = Z.D M A)

/-- Closure of the finite-length algebraic category for the normalized model. -/
def AlgebraicLength : Prop :=
  ClassicalCover s → ClassicalCover t →
  Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature →
  ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC s X), M.FiniteLength →
    ∃ T : HC t (Z.Full M), Z.Realizes M T ∧ T.FiniteLength

variable [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]

/-- Lemma 8.5 for any realization with the proved finite length property. -/
theorem Model.bounded_of_realizes [GradedSupport s ys] [GradedSupport t xs]
    (hs : ClassicalCover s) (ht : ClassicalCover t)
    (hy : (shape Q ys).Nonempty) (hx : (shape P xs).Nonempty)
    (hi : P.momentRight Q ⁻¹' shapeClosure Q ys ⊆ P.momentLeft Q ⁻¹' shapeClosure P xs)
    (M : HC s X) (hl : M.FiniteLength) (hm : M.bounded ys)
    (T : HC t (Z.Full M)) (hr : Z.Realizes M T) (hT : T.FiniteLength) :
    T.bounded xs := by
  obtain ⟨F,hF,ha⟩ := M.exists_good hl
  obtain ⟨m,hp⟩ := (GradedSupport.compare (s := s) (xs := ys) hs hy X M hl F hF ha).mp hm
  obtain ⟨U,hU,he,hb⟩ := Z.graded_bounded hi M hs.sheets hF ha hp
  have hk : (T.K : H → Module.End ℂ (Z.Full M)) = Z.K M := funext hr.1
  rw [← hk] at hU
  exact (GradedSupport.compare (s := t) (xs := xs) ht hx _ T hT U hU
    (fun v ↦ (he v).trans (hr.2 _).symm)).mpr hb

end BMSZ.AC
