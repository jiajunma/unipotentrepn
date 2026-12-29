import CombUnipotent.Howe.VacuumContraction
import CombUnipotent.Howe.PolynomialOperators
import CombUnipotent.Classical.Weights

/-!
# The target vacuum scalar in the fixed chart

The compact Lie action preserves the annihilation space. Its
restriction is the infinitesimal inverse action on the argument
of a polarized linear map. This fixes the sign in the trace formula.
-/

noncomputable section
namespace BMSZ.AC

open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}

namespace Model
variable (Z : Model s t α β b)

def compactAxis (A : P.k) : P.g := ⟨A.val,(P.mem_k.mp A.prop).1⟩

theorem omega_vacuum (A : P.k) :
    Z.omegaLeft (compactAxis A) 1 =
      -(LinearMap.trace ℂ _ (P.targetAction Q Z.chart.dual A) / 2) • (1 : Pol ι) := by
  let T := Fock.lie A.val (0 : Module.End ℂ V)
  let D := P.targetAction Q Z.chart.dual A
  have he (x : P.polarization Q) : T x = (D x).val := by
    ext v
    change Fock.lie A.val (0 : Module.End ℂ V) x v = _
    rw [lie_apply,LinearMap.zero_comp,zero_sub]
    rfl
  have hs : ∀ x ∈ P.polarization Q, T x ∈ P.polarization Q := by
    intro x hx
    rw [show T x = _ from he ⟨x,hx⟩]
    exact (D ⟨x,hx⟩).prop
  have hD : T.restrict hs = D := LinearMap.ext fun x ↦ Subtype.ext (he x)
  have hz (f) (hf : f ∈ P.polarization Q) : Z.oscillator.op f 1 = 0 := by
    rw [← Z.onto] at hf
    obtain ⟨x,rfl⟩ := hf
    simp [Z.oscillator.lower]
  have h := (Z.oscillator.ccr Z.chart.dual Z.onto).vacuum rfl
    (P.isCompl_polarization_creation Q Z.chart.dual)
    (fun f hf g hg ↦ (P.orthogonal_polarization Q Z.chart.dual _).mpr hg _ hf)
    (fun f hf g hg ↦ (P.orthogonal_creation Q Z.chart.dual _).mpr hg _ hf) hs hz
  rw [hD] at h
  exact h

theorem omega_scalar (A : P.k) :
    Z.omegaLeft (compactAxis A) 1 =
      ((((Q.gradingSignature.2 : ℂ) - Q.gradingSignature.1) *
        LinearMap.trace ℂ _ (P.positiveAction A)) / 2) • (1 : Pol ι) := by
  rw [omega_vacuum,P.trace_targetAction]
  congr 1
  ring

end Model
end BMSZ.AC
