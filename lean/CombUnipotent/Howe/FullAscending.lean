import CombUnipotent.Howe.GoodAscending
import CombUnipotent.AC.Length

/-!
# The ascending chain condition on the full lift

Both scalar towers follow from the two given moment substitutions.
The target only has to realize the prescribed operators.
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

theorem moment_tower (h : MomentAction V ι) :
    IsScalarTower ℂ (Poly V) (Pol ι) := by
  constructor
  intro c p z
  rw [← MvPolynomial.C_mul',mul_smul,h.scalar_smul]

theorem moment_comm : SMulCommClass (Poly V) (Poly W) (Pol ι) := by
  constructor
  intro p q z
  simp only [Algebra.smul_def]
  rw [mul_left_comm]

theorem moment_scalar : SMulCommClass (Poly V) ℂ (Pol ι) := by
  constructor
  intro p c z
  simp only [Algebra.smul_def]
  rw [mul_left_comm]

namespace Model

variable (Z : Model s t α β b)

def Ascending : Prop :=
  Sheet s →
  ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC s X), M.FiniteLength →
    ∀ T : HC t (Z.Full M), Z.Realizes M T →
      WellFounded ((· > ·) : T.Parts → _ → Prop)

theorem ascending : Z.Ascending := by
  intro hs X _ _ M hl T hr
  letI := moment_tower (of_pullback α β Z.src)
  letI := moment_tower (of_pullback β α Z.tgt)
  letI := moment_comm (V := V) (W := W) (ι := ι)
  letI := moment_scalar (V := V) (ι := ι)
  obtain ⟨F,U,_,hU,_,ha,_⟩ := Z.lemma_8_4 M hs hl
  have hk : (fun g ↦ T.K g) = Z.K M := funext hr.1
  rw [← hk] at hU
  exact T.good_ascending hU fun v ↦ (ha v).trans (hr.2 _).symm

end Model
end BMSZ.AC
