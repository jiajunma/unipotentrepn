import CombUnipotent.AC.PolynomialModel
import CombUnipotent.AC.LocalAction

/-! # The comparison and the finite length lift on specified compact covers -/

noncomputable section

namespace BMSZ.AC
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)


namespace Model

/-- Apply the cover and vacuum hypotheses before choosing the source module
or a good filtration. The target of the map is the associated graded of
the very same quotient which carries the full action. -/
def Applied : Prop :=
  letI := moment_tower (of_pullback α β Z.src)
  letI := moment_tower (of_pullback β α Z.tgt)
  letI := moment_comm (V := V) (W := W) (ι := ι)
  letI := moment_scalar (V := V) (ι := ι)
  (∀ (N : Type) [AddCommGroup N] [Module (Poly V) N] [Module ℂ N]
    [IsScalarTower ℂ (Poly V) N] [Module.Finite (Poly V) N]
    (u : G → N →+ N) (d : Compatible s u), Mixed.LocallyAlgebraic s (compactOp d) →
      Module.Finite (Poly W) (Theta (Poly V) (Poly W) a u)) ∧
  ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC s X),
    (∃! T : HC t (Z.Full M), Z.Realizes M T) ∧
    (M.FiniteLength → ∃ T : HC t (Z.Full M), Z.Realizes M T ∧ T.FiniteLength) ∧
    ∀ (F : Layers V X) (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (HC.direction Q u)),
      let B := (Z.presentation M ha).raising Z.onto Z.tgt
      B.layers.space = level F (Z.q M) ∧
      (∀ v, B.layers.act v = Z.D M (HC.direction P v)) ∧
      ∃ hT : Good B.layers (Z.K M),
        ∃! f : Theta (Poly V) (Poly W) a hF.graded →ₗ[Poly W] B.layers.Gr,
          Function.Surjective f ∧
          (∀ h z, f (b.action hF.graded h z) = hT.graded h (f z)) ∧
          ∀ d m (p : Slot ι d) (x : F.space m),
            f ((diagonal (Poly V) (Poly W) a hF.graded).mkQ (p.val ⊗ₜ[Poly V] F.term m x)) =
              B.layers.term (d/2+m) (B.pure p x)

theorem apply_results (hs : ClassicalCover s) (ht : ClassicalCover t)
    (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
    (h : Z.PolynomialResults) : Z.Applied := by
  let := moment_tower (of_pullback α β Z.src)
  let := moment_tower (of_pullback β α Z.tgt)
  let := moment_comm (V := V) (W := W) (ι := ι)
  let := moment_scalar (V := V) (ι := ι)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  refine ⟨?_,?_⟩
  · intro N _ _ _ _ _ u d hr
    exact h₁ hs.sheets N u d ((Mixed.local_iff hs).mp hr)
  intro X _ _ M
  exact ⟨h₃ ht hv X M,h₄ hs ht hv X M,h₂ hs.sheets X M⟩

end Model

/-- One simultaneous instance, using the same chart for all input modules. -/
def AppliedModel (s : Cover G Q) (t : Cover H P) : Prop :=
  ∃ (d : ℕ) (α : (Fin d → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W))
      (β : (Fin d → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)),
    letI := (pullback α β).toAlgebra
    letI := (pullback β α).toAlgebra
    ∃ (a : G → Pol (Fin d) → Pol (Fin d))
      (b : TargetMove (Poly V) (Poly W) H a) (Z : Model s t α β b), Z.Applied

theorem applied_model (hd : P.IsHoweDual Q) (hs : ClassicalCover s) (ht : ClassicalCover t)
    (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature) :
    AppliedModel s t := by
  obtain ⟨d,α,β,a,b,Z,h⟩ := polynomial_model s t hd
  let := (pullback α β).toAlgebra
  let := (pullback β α).toAlgebra
  exact ⟨d,α,β,a,b,Z,Z.apply_results hs ht hv h⟩

end BMSZ.AC
