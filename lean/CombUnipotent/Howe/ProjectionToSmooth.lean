import CombUnipotent.Howe.SmoothImage
import CombUnipotent.Howe.FiniteImage
import CombUnipotent.Howe.AlgebraicArrows
import CombUnipotent.AC.RealizedLength

/-!
# The algebraic to smooth projection in JAMS (10.2)

This comparison uses the source identification and the given
oscillator. It does not require an irreducible source.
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

variable {T : HC (ClassicalLift.target S A) (Z.Full M)} (hr : Z.Realizes M T)

include hr

theorem smoothMap_compact (k : S.native.K) (y : Z.Full M) :
    smoothMap he hx hv (T.K (ClassicalLift.compactLift P.target.standard.line k) y) =
      full P.ω π k.val (smoothMap he hx hv y) := by
  have eq : (smoothMap he hx hv).comp (T.K (ClassicalLift.compactLift P.target.standard.line k)) =
      (full P.ω π k.val).toLinearMap.comp (smoothMap he hx hv) := by
    apply Z.on_classes M
    intro p x
    have ht := he.native_compact.2 k (e p)
    rw [transfer_apply] at ht
    change (e (b.move (ClassicalLift.compactLift P.target.standard.line k) p)).val = _ at ht
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← Z.q_target M hr,smoothMap_apply,
      smoothMap_apply,ht]
    exact Analytic.target_eq P.ω π k.val (e p).val (j x)
  exact DFunLike.congr_fun eq y

theorem smoothMap_derivative [PolynormableSpace ℂ E] :
    ∃ D : Differential (S.native.paths P.target.finite) (full P.ω π), ∀ u y,
      smoothMap he hx hv (T.D (HC.direction S.space u) y) = D.act u (smoothMap he hx hv y) := by
  obtain ⟨D,hD⟩ := P.transfer_target (φ := vacuumEmbedding e) (R := Z.oscillator)
    Z.chart Z.onto he.op π
  refine ⟨D,fun u y ↦ ?_⟩
  have eq : (smoothMap he hx hv).comp (T.D (HC.direction S.space u)) =
      (D.act u).comp (smoothMap he hx hv) := by
    apply Z.on_classes M
    intro p x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← Z.q_targetLie M hr,
      smoothMap_apply,smoothMap_apply]
    exact (hD u p (j x)).symm
  exact DFunLike.congr_fun eq y

include he hx hv in
theorem smooth_projection (hπ : CasselmanWallach P.source π) (hl : M.FiniteLength) :
    SmoothProjection P π Z e M j T := by
  have := hπ.poly
  obtain ⟨hs,ht⟩ := actual_sheets P.dual Z.chart.dual
  obtain ⟨D,hD⟩ := smoothMap_derivative he hx hv hr
  obtain ⟨N,hn,hi,q,hq,ho,h⟩ := finite_image P.target ht (smoothMap_range he hx hv hπ)
    (smoothMap_compact he hx hv hr) D hD (Z.finite_on_realization hs ht M hl T hr)
  have heq : ∀ p x, (q (Z.q M p x)).val = Analytic.pure P.ω π (e p).val (j x) :=
    fun p x ↦ (h _).trans (smoothMap_apply he hx hv p x)
  refine ⟨N,hn,hi,q,⟨hq,ho,heq⟩,?_⟩
  intro q' hq'
  apply Z.on_classes M
  intro p x
  exact Subtype.ext ((hq'.2.2 p x).trans (heq p x).symm)

end BMSZ.AC.Model
