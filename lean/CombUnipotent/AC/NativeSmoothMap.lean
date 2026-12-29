import CombUnipotent.AC.SmoothCycles
import CombUnipotent.AC.SignatureBounds
import CombUnipotent.Howe.PairCoordinates
import CombUnipotent.Analysis.NativeClosure

/-! # The first projection directly on the vacuum tensor quotient -/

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

variable {P : SchrödingerPair S A} {ι : Type} [Fintype ι]
  [Algebra (Poly A.V) (Pol ι)] [Algebra (Poly S.V) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  {a : ClassicalLift.Points A → Pol ι → Pol ι}
  {b : TargetMove (Poly A.V) (Poly S.V) (ClassicalLift.Points S) a}
  {Z : Model (ClassicalLift.source S A) (ClassicalLift.target S A) α β b}
  {e : Pol ι ≃ₗ[ℂ] vacuumPart P}
  {π : A.G →* (E →L[ℂ] E)}
  {M : HC (ClassicalLift.source S A) X} {j : X →ₗ[ℂ] E}
  {xs ys : DualPart}

open Orbit Orbit.Levi OrbitFibre Bundles Cycle Cayley.KS
open Homogeneous hiding Poly
open scoped Fibres
open Analysis MeasureTheory Analysis.RootDensity Topology LocalAssumptions

set_option maxHeartbeats 1200000

variable [SMulCommClass (Poly A.V) (Poly S.V) (Pol ι)]
  [IsScalarTower ℂ (Poly A.V) (Pol ι)] [IsScalarTower ℂ (Poly S.V) (Pol ι)]
  [SMulCommClass (Poly A.V) ℂ (Pol ι)]

theorem HC.Respects.inverse_equiv
    {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} {s : Cover G Q} {U : HC s X} {T : HC s Y}
    {C : X ≃ₗ[ℂ] Y} (h : HC.Respects U T C.toLinearMap) :
    HC.Respects T U C.symm.toLinearMap := by
  constructor
  · intro g y
    apply C.injective
    rw [LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
      ← LinearEquiv.coe_coe C,h.compact,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  · intro g y
    apply C.injective
    rw [LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
      ← LinearEquiv.coe_coe C,h.lie,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]

namespace Native

variable {N : HC (ClassicalLift.target S A) (FinitePart S (full P.ω π))}
  {T : HC (ClassicalLift.target S A) ((vacuumPart P ⊗[ℂ] X) ⧸ nativeRelations P Z M)}

/-- This formula does not refer to a polynomial representative of the vacuum vector. -/
def PureProjection (P : SchrödingerPair S A)
    (π : A.G →* (E →L[ℂ] E)) (Z : Model (ClassicalLift.source S A)
      (ClassicalLift.target S A) α β b) (M : HC (ClassicalLift.source S A) X)
    (j : X →ₗ[ℂ] E) (N : HC (ClassicalLift.target S A) (FinitePart S (full P.ω π)))
    (T : HC (ClassicalLift.target S A) ((vacuumPart P ⊗[ℂ] X) ⧸ nativeRelations P Z M))
    (p : HC.Projection T N) : Prop :=
  ∀ u x, (p.p ((nativeRelations P Z M).mkQ (u ⊗ₜ[ℂ] x))).val =
    Analytic.pure P.ω π u.val (j x)

theorem PureProjection.unique {p q : HC.Projection T N}
    (hp : PureProjection P π Z M j N T p) (hq : PureProjection P π Z M j N T q) :
    p = q := by
  have he : p.p = q.p := by
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := (nativeRelations P Z M).mkQ_surjective v
    induction w using TensorProduct.inductionOn with
    | tmul u x => exact Subtype.ext ((hp u x).trans (hq u x).symm)
    | add _ _ h1 h2 => rw [map_add,map_add,map_add,h1,h2]
  cases p
  cases q
  simp only at he
  cases he
  rfl

/-- For every realization of the actual algebraic lift, the first arrow
is the unique equivariant projection with the prescribed values. -/
theorem pure_projection
    (he : Z.VacuumMap (Fock.Schrodinger.op P.model.basis) (Analysis.Vacuum.vector P.dim) e)
    (hπ : CasselmanWallach P.source π) (hx : RealizesFinite P.source π M j)
    (hl : M.FiniteLength) (hT : Action P Z e M (nativeRelations P Z M) T)
    (hn : RealizesFinite P.target (full P.ω π) N (FinitePart S (full P.ω π)).subtype)
    (hN : N.FiniteLength) :
    ∃! p : HC.Projection T N, PureProjection P π Z M j N T p := by
  obtain ⟨T₀,C,hr,hC,hq⟩ := hT.2.1
  obtain ⟨U,hu,hU,f,⟨h₁,h₂,h₃⟩,_⟩ :=
    Model.smooth_projection he hx (pair_squares P.dual Z.chart.dual) hr hπ hl
  have heq : U = N := (target_coordinates P (P.full_casselmanWallach hπ)).unique
    ⟨hU,hu⟩ ⟨hn,hN⟩
  subst U
  let p : HC.Projection T N :=
    ⟨f.comp C.symm.toLinearMap,h₁.comp hC.inverse_equiv,h₂.comp C.symm.surjective⟩
  have hp : PureProjection P π Z M j N T p := by
    intro u x
    obtain ⟨w,rfl⟩ := e.surjective u
    change (f (C.symm ((nativeRelations P Z M).mkQ (e w ⊗ₜ[ℂ] x)))).val = _
    have hu : C (Z.q M w x) = (nativeRelations P Z M).mkQ (e w ⊗ₜ[ℂ] x) := hq w x
    rw [← hu,C.symm_apply_apply,h₃]
  exact ⟨p,hp,fun _ h ↦ h.unique hp⟩

end Native

end BMSZ.AC
