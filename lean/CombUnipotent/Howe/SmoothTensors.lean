import CombUnipotent.Howe.SmoothCoordinates
import CombUnipotent.Howe.BalancedPolynomial
import CombUnipotent.Analysis.NativeTransfer

/-!
# Descent of the polynomial pure tensors to the Hausdorff full lift

First compare the diagonal compact action on the real cover and extend
it by regularity. Differentiation on compact curves supplies the compact
part of the Lie relations. The other directions use the source transfer.
-/

noncomputable section
namespace BMSZ.AC.Model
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

variable (he : Z.VacuumMap (Fock.Schrodinger.op P.model.basis) (Analysis.Vacuum.vector P.dim) e)
  (hx : RealizesFinite P.source π M j)
  (hv : Cycle.Stabilizer.VacuumSquares (ClassicalLift.source S A) (ClassicalLift.target S A)
    A.space.gradingSignature S.space.gradingSignature)

def vacuumEmbedding (e : Pol ι ≃ₗ[ℂ] vacuumPart P) : Pol ι →ₗ[ℂ] Analysis.Model P.dim :=
  (vacuumPart P).subtype.comp e.toLinearMap

def smoothTensor (e : Pol ι ≃ₗ[ℂ] vacuumPart P) (π : A.G →* (E →L[ℂ] E))
    (j : X →ₗ[ℂ] E) : Pol ι →ₗ[ℂ] X →ₗ[ℂ] Analytic.Lift P.ω π :=
  ((Analytic.polynomial P.ω π (vacuumEmbedding e)).flip.comp j).flip

omit [Fintype ι] [Algebra (Poly A.V) (Pol ι)] [Algebra (Poly S.V) (Pol ι)] in
theorem smoothTensor_apply (p : Pol ι) (x : X) :
    smoothTensor e π j p x = Analytic.pure P.ω π (e p).val (j x) := rfl

include he hx

theorem smoothTensor_compact (g : ClassicalLift.Points A) (p : Pol ι) (x : X) :
    smoothTensor e π j (a g p) (M.K g x) = smoothTensor e π j p x := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub,sub_eq_zero]
  refine Z.real_balance M (actual_sheets P.dual Z.chart.dual).1.sheets
    ((smoothTensor e π j).compr₂ l) ?_ g p x
  intro k u y
  apply congrArg l
  obtain ⟨z,hz⟩ := lift_onto P.source _ k
  have ht := he.native_compact.1 z (e u)
  rw [transfer_apply] at ht
  change (e (a (ClassicalLift.compactLift P.source.standard.line z) u)).val = _ at ht
  rw [← hz,smoothTensor_apply,smoothTensor_apply,ht,hx.compact]
  exact Analytic.source_eq P.ω π z.val (e u).val (j y)

theorem smoothTensor_noncompact (u : Coordinate A.V) (p : Pol ι) (x : X) :
    smoothTensor e π j (Z.omega (HC.direction A.space u) p) x +
      smoothTensor e π j p (M.D (HC.direction A.space u) x) = 0 := by
  obtain ⟨D,hD⟩ := hx.derivative
  rw [smoothTensor_apply,smoothTensor_apply,hD]
  exact P.transfer_source (φ := vacuumEmbedding e) (R := Z.oscillator) Z.chart Z.onto
    he.op D u p (j x)

include hv

theorem smoothTensor_relations :
    Z.relations M ≤ (TensorProduct.lift (smoothTensor e π j)).ker := by
  apply Submodule.span_le.mpr
  rintro _ (⟨B,p,x,rfl⟩|⟨g,p,x,rfl⟩)
  · rw [SetLike.mem_coe,LinearMap.mem_ker,map_add,TensorProduct.lift.tmul,TensorProduct.lift.tmul]
    exact Z.balance_omega hv (actual_sheets P.dual Z.chart.dual).1 M (smoothTensor e π j)
      (smoothTensor_compact he hx) (smoothTensor_noncompact he hx) B p x
  rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,TensorProduct.lift.tmul,TensorProduct.lift.tmul,
    smoothTensor_compact he hx,sub_self]

def smoothMap (he : Z.VacuumMap (Fock.Schrodinger.op P.model.basis) (Analysis.Vacuum.vector P.dim) e)
    (hx : RealizesFinite P.source π M j)
    (hv : Cycle.Stabilizer.VacuumSquares (ClassicalLift.source S A) (ClassicalLift.target S A)
      A.space.gradingSignature S.space.gradingSignature) :
    Z.Full M →ₗ[ℂ] Analytic.Lift P.ω π :=
  (Z.relations M).liftQ (TensorProduct.lift (smoothTensor e π j)) (smoothTensor_relations he hx hv)

theorem smoothMap_apply (p : Pol ι) (x : X) :
    smoothMap he hx hv (Z.q M p x) = Analytic.pure P.ω π (e p).val (j x) := by
  rw [smoothMap,q_apply,Submodule.mkQ_apply,Submodule.liftQ_apply,TensorProduct.lift.tmul,
    smoothTensor_apply]

end BMSZ.AC.Model
