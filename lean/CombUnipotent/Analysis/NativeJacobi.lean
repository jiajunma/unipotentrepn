import CombUnipotent.Analysis.NativeHeisenberg
import CombUnipotent.Analysis.IntegralFockIndependent
import CombUnipotent.Analysis.NativePhase
import CombUnipotent.Analysis.PositiveMatrixMotion
import CombUnipotent.Analysis.HeisenbergJacobiSmooth

/-!
# The full oscillator action in JAMS 6.2

Both matrices act on the Hom space. The induced motion fixes the central
coordinate. The semidirect product acts by unitary implementers.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open Heisenberg Symplectic SemidirectProduct
attribute [local instance] Jacobi.topology

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)

def jointPhase (g : S.G × A.G) : Phase P.dim →ₗ[ℝ] Phase P.dim :=
  P.model.basis.act
    (pair P.model.howe (S.native.defining.data.rep g.1) (A.native.defining.data.rep g.2))

theorem jointPhase_continuous (x : Phase P.dim) :
    Continuous (fun g ↦ P.jointPhase g x) := by
  have h := (Adapted.last_continuous A.native.native P.model.basis x).comp A.native.cover.cont
  refine ((P.phaseMatrix_continuous.comp continuous_fst).clm_apply
    (h.comp continuous_snd)).congr fun g ↦ ?_
  change P.model.basis.act (pair P.model.howe (S.native.defining.data.rep g.1) 1)
    (P.model.basis.act (pair P.model.howe 1 (A.native.defining.data.rep g.2)) x) = _
  rw [← P.model.basis.act_mul,← pair_mul,mul_one,one_mul]
  rfl

def jointAction : Jacobi.LinearAction P.motion where
  act g := LinearMap.toContinuousLinearMap <| (phaseCoordinates P.dim).toLinearMap.comp
    (((P.jointPhase g).prodMap (LinearMap.id (M := ℝ))).comp
      (phaseCoordinates P.dim).symm.toLinearMap)
  cont := by
    apply continuous_clm_apply.mpr
    intro x
    let e := phaseCoordinates P.dim
    exact e.continuous_of_finiteDimensional.comp
      ((P.jointPhase_continuous (e.symm x).1).prodMk (continuous_const (y := (e.symm x).2)))
  apply g x := P.model.basis.heisenbergAction_point S.native.defining.data.rep
    A.native.defining.data.rep g (join x.1 x.2.1) x.2.2

theorem extended_restrict :
    P.extended.comp inl = Heisenberg.schrodinger P.dim :=
  SemidirectProduct.lift_comp_inl _ _ P.covariant.conj

theorem extended_joint :
    Continuous (fun z : (Point P.dim ⋊[P.motion] (S.G × A.G)) × Model P.dim ↦
      P.extended z.1 z.2) := by
  have : LocallyCompactSpace S.G := S.native.localG
  have : LocallyCompactSpace A.G := A.native.localG
  have h := (Jacobi.coordinates_continuous (α := P.motion)).comp
    (continuous_fst (Y := Model P.dim))
  refine (rho_joint.comp (h.fst.prodMk
    (P.ω.joint_strong.comp (continuous_snd.prodMk h.snd)))).congr fun z ↦ ?_
  change Heisenberg.rho (coordinates P.dim ((coordinates P.dim).symm z.1.left)) _ = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem extended_smooth : Jacobi.SmoothAction P.extended :=
  Jacobi.extension_smooth P.jointAction P.extended P.extended_restrict
    P.extended_unitary P.extended_joint

theorem extended_vacuum (k : S.G × A.G) (hk : k ∈ compactPair (S := S) (A := A))
    (u : Model P.dim) (hu : u ∈ vacuumLine P.dim) :
    P.extended (inr k) u = Symplectic.Two.zeta P.target.standard.line P.source.standard.line
      k.1 k.2 • u := by
  rw [vacuumLine_eq,Submodule.mem_span_singleton] at hu
  obtain ⟨c,rfl⟩ := hu
  rw [map_smul,extended_apply,left_inr,right_inr,rho_one,
    P.normalized k.1 hk.1 k.2 hk.2,smul_comm c]

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
