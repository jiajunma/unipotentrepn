import CombUnipotent.Analysis.IntegralFockPull
import CombUnipotent.Analysis.IntegralThetaAlgebraic

/-! # Lemma 8.4 on the Fock quotient, and its use in Theorem 8.17 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open Module TensorProduct
open scoped Classical TensorProduct

variable {V W X Y : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {F : Layers V X} {T : Layers W Y}
  {ι : Type*} [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  [SMulCommClass (Poly V) (Poly W) (Pol ι)]
  {q : Pol ι →ₗ[ℂ] X →ₗ[ℂ] Y}
  {K L H D : Type*} [Group K] [Group H] [Fintype D]
  [TopologicalSpace X] {P : Paths V H D} {i : K →* H} {r : H → X →L[ℂ] X}
  {a : K → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) L a}
  {J : Type*} [Fintype ι] {D₀ : Joint F ι J K}
  {hF : Layers.Good P i r F}

namespace Representation

variable (R : Representation hF D₀ b)
  (α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)) (β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V))
  (hα : algebraMap (Poly V) (Pol ι) = pullback α β)
  (hβ : algebraMap (Poly W) (Pol ι) = pullback β α)

abbrev layers (R : Representation hF D₀ b)
    (hβ : algebraMap (Poly W) (Pol ι) = pullback β α) : Layers W D₀.Lift :=
  (R.raising (of_pullback β α hβ)).layers

abbrev action (R : Representation hF D₀ b)
    (hα : algebraMap (Poly V) (Pol ι) = pullback α β)
    (hβ : algebraMap (Poly W) (Pol ι) = pullback β α) : L → (R.layers α β hβ).Gr →+ (R.layers α β hβ).Gr :=
  (R.compactData (of_pullback α β hα)).action (R.raising (of_pullback β α hβ))

def graded (R : Representation hF D₀ b)
    (hα : algebraMap (Poly V) (Pol ι) = pullback α β)
    (hβ : algebraMap (Poly W) (Pol ι) = pullback β α) :
    Theta (Poly V) (Poly W) a hF.compact →ₗ[Poly W] (R.layers α β hβ).Gr :=
  (R.compactData (of_pullback α β hα)).projection (R.raising (of_pullback β α hβ))
    (of_pullback α β hα) R.source_symbol

theorem lemma_8_4 :
    Function.Surjective (R.graded α β hα hβ) ∧
    (∀ l z, R.graded α β hα hβ (b.action hF.compact l z) =
      R.action α β hα hβ l (R.graded α β hα hβ z)) := by
  let C := R.compactData (of_pullback α β hα)
  let B := R.raising (of_pullback β α hβ)
  exact ⟨C.onto B _ R.source_symbol,C.equivariant B _ R.source_symbol⟩

theorem filtration [Module.Finite (Poly W) (Theta (Poly V) (Poly W) a hF.compact)] :
    (∀ n, FiniteDimensional ℂ ((R.layers α β hβ).space n)) ∧
    (∀ y, ∃ n, y ∈ (R.layers α β hβ).space n) ∧
    (∀ n l y, y ∈ (R.layers α β hβ).space n →
      (R.compactData (of_pullback α β hα)).t l y ∈ (R.layers α β hβ).space n) ∧
    Module.Finite (Poly W) (R.layers α β hβ).Gr :=
  ⟨finite F D₀.value hF.finite,exhaustive F D₀.value D₀.spans,
    (R.compactData (of_pullback α β hα)).stable (R.raising (of_pullback β α hβ)),
    Module.Finite.of_surjective _ (R.lemma_8_4 α β hα hβ).1⟩

end Representation
end BMSZ.Analysis.SectionTen.Moment.Fock
