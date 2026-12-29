import CombUnipotent.Howe.VacuumModel
import CombUnipotent.Analysis.NativeClosure
import CombUnipotent.AC.HCInheritance

/-!
# The first projection before JAMS (10.2)

A comparison of the smooth action with a given algebraic module uses
the actual compact-finite subspace, all components of the compact group
and the noncompact infinitesimal actions. The compact Lie action in a
Harish-Chandra module is already fixed by its rational compact action.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open Analysis.Symplectic Analysis.Heisenberg Fock.Schrodinger
open Analysis.StarExact.Decay Analysis.QuotientDual
open ClassicalSpace ClassicalSpace.PolarOrbit
open Cycle.Stabilizer.SquareRoot ClassicalGroup
open scoped TensorProduct

variable {S A : ClassicalGroup} {E F X Y : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

abbrev FinitePart (S : ClassicalGroup) (σ : S.G →* (E →L[ℂ] E)) :=
  finiteSpace S.native.K.subtype σ

structure RealizesFinite (d : S.CoverData) (σ : S.G →* (E →L[ℂ] E))
    {s : Cover (ClassicalLift.Points S) S.space} (N : HC s X) (i : X →ₗ[ℂ] E) : Prop where
  injective : Function.Injective i
  image : LinearMap.range i = FinitePart S σ
  compact : ∀ k : S.native.K, ∀ x, i (N.K (ClassicalLift.compactLift d.standard.line k) x) =
    σ k.val (i x)
  derivative : ∃ D : Differential (S.native.paths d.finite) σ, ∀ u x,
    i (N.D (HC.direction S.space u) x) = D.act u (i x)


variable {P : SchrödingerPair S A} {ι : Type} [Fintype ι]
  [Algebra (Poly A.V) (Pol ι)] [Algebra (Poly S.V) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  {a : ClassicalLift.Points A → Pol ι → Pol ι}
  {b : TargetMove (Poly A.V) (Poly S.V) (ClassicalLift.Points S) a}
  {Z : Model (ClassicalLift.source S A) (ClassicalLift.target S A) α β b}
  {e : Pol ι ≃ₗ[ℂ] vacuumPart P}
  {π : A.G →* (E →L[ℂ] E)}
  {M : HC (ClassicalLift.source S A) X} {j : X →ₗ[ℂ] E}

namespace Model

def SmoothProjection (P : SchrödingerPair S A) (π : A.G →* (E →L[ℂ] E))
    (Z : Model (ClassicalLift.source S A) (ClassicalLift.target S A) α β b)
    (e : Pol ι ≃ₗ[ℂ] vacuumPart P) (M : HC (ClassicalLift.source S A) X)
    (j : X →ₗ[ℂ] E) (T : HC (ClassicalLift.target S A) (Z.Full M)) : Prop :=
  ∃ N : HC (ClassicalLift.target S A) (FinitePart S (full P.ω π)),
    N.FiniteLength ∧ RealizesFinite P.target (full P.ω π) N (FinitePart S (full P.ω π)).subtype ∧
    ∃! q : Z.Full M →ₗ[ℂ] FinitePart S (full P.ω π),
      T.Respects N q ∧ Function.Surjective q ∧
      ∀ p x, (q (Z.q M p x)).val = Analytic.pure P.ω π (e p).val (j x)

end Model
end BMSZ.AC
