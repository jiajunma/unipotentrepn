import CombUnipotent.AC.VacuumAnnihilator
import CombUnipotent.Howe.WeylSchwartz
import CombUnipotent.AC.NativeSymbols

/-! # The full moment bound on every native action and the polynomial realization -/

noncomputable section
namespace BMSZ.AC.IdealTransfer
open Module Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open Analysis.Symplectic Analysis.Heisenberg Fock.Schrodinger
open ClassicalSpace ClassicalSpace.PolarOrbit
open Cycle.Stabilizer Cycle.Stabilizer.SquareRoot
open Orbit Orbit.Levi Howe
open scoped TensorProduct Classical
set_option maxHeartbeats 1500000

variable {S A : ClassicalGroup} (P : ClassicalGroup.SchrödingerPair S A)
  {ι : Type} [Fintype ι]
  [Algebra (Poly A.V) (Pol ι)] [Algebra (Poly S.V) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  {a : ClassicalLift.Points A → Pol ι → Pol ι}
  {b : TargetMove (Poly A.V) (Poly S.V) (ClassicalLift.Points S) a}
  (Z : Model (ClassicalLift.source S A) (ClassicalLift.target S A) α β b)
  (e : Pol ι ≃ₗ[ℂ] vacuumPart P)
  {X : Type} [AddCommGroup X] [Module ℂ X] (M : HC (ClassicalLift.source S A) X)

variable {xs ys : DualPart}
  (hi : S.space.momentRight A.space ⁻¹' shapeClosure A.space ys ⊆
    S.space.momentLeft A.space ⁻¹' shapeClosure S.space xs)
  (hb : M.bounded ys)

include hi hb in
/-- The transfer uses precisely the two pure-class equations. -/
theorem vacuum_bound {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (T : HC (ClassicalLift.target S A) Y) (q : vacuumPart P →ₗ[ℂ] X →ₗ[ℂ] Y)
    (hspan : Submodule.span ℂ (Set.range fun z : vacuumPart P × X ↦ q z.1 z.2) = ⊤)
    (hs : ∀ (z : A.space.g) p x,
      q (Z.vacuumSourceLie z p) x + q p (M.D z x) = 0)
    (ht : ∀ (z : S.space.g) p x, T.D z (q p x) = q (Z.vacuumTargetLie z p) x) :
    T.bounded xs := by
  letI : Nontrivial (Analysis.Model P.dim) := ⟨_,_,Analysis.Heisenberg.vector_nonzero P.dim⟩
  exact bound_of_transfer P.model.howe (schrodingerCCR P) M T hi hb
    (vacuum_ann P.model.howe (schrodingerCCR P) (Analysis.Vacuum.vector P.dim)
      M T q hspan hs ht)

include hi hb in
theorem polynomial_bound
    (he : Z.VacuumMap (Fock.Schrodinger.op P.model.basis) (Analysis.Vacuum.vector P.dim) e)
    (T : HC (ClassicalLift.target S A) (Z.Full M)) (hr : Z.Realizes M T) :
    T.bounded xs := by
  let q := (Z.q M).comp e.symm.toLinearMap
  have hq (p : Pol ι) (x : X) : q (e p) x = Z.q M p x := by
    change Z.q M (e.symm (e p)) x = _
    rw [e.symm_apply_apply]
  refine vacuum_bound P Z M hi hb T q ?_ ?_ ?_
  · refine top_unique ?_
    rw [← Z.spans M]
    apply Submodule.span_mono
    rintro _ ⟨p,x,rfl⟩
    exact ⟨(e p,x),hq p x⟩
  · intro z u x
    obtain ⟨p,rfl⟩ := e.surjective u
    have hs : Z.vacuumSourceLie z (e p) = e (Z.omega z p) := (he.derived 0 z.val p).symm
    rw [hs,hq,hq]
    exact Z.lie_relation M z p x
  intro z u x
  obtain ⟨p,rfl⟩ := e.surjective u
  have ht : Z.vacuumTargetLie z (e p) = e (Z.omegaLeft z p) := (he.derived z.val 0 p).symm
  rw [ht,hq,hq,hr.2]
  rfl

variable [SMulCommClass (Poly A.V) (Poly S.V) (Pol ι)]
  [IsScalarTower ℂ (Poly A.V) (Pol ι)] [IsScalarTower ℂ (Poly S.V) (Pol ι)]
  [SMulCommClass (Poly A.V) ℂ (Pol ι)]

include hi hb in
/-- Every action with the prescribed pure-class rule satisfies the annihilator bound.
No filtration of the target is needed. -/
theorem native_action_bound
    (T : HC (ClassicalLift.target S A) ((vacuumPart P ⊗[ℂ] X) ⧸ nativeRelations P Z M))
    (hr : Native.Action P Z e M (nativeRelations P Z M) T) : T.bounded xs := by
  let R := nativeRelations P Z M
  let q := (TensorProduct.mk ℂ (vacuumPart P) X).compr₂ R.mkQ
  refine vacuum_bound P Z M hi hb T q (span_classes R) ?_ hr.2.2.2.1
  intro z u x
  change R.mkQ (Z.vacuumSourceLie z u ⊗ₜ[ℂ] x) + R.mkQ (u ⊗ₜ[ℂ] M.D z x) = 0
  rw [← map_add]
  exact (Submodule.Quotient.mk_eq_zero R).mpr (Submodule.subset_span (.inl ⟨z,u,x,rfl⟩))

end BMSZ.AC.IdealTransfer
