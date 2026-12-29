import CombUnipotent.AC.Comparison
import CombUnipotent.Analysis.IntegralCycleReflectionModel

/-! # A simultaneous solution of 8.12 and 8.16 on the full polarization -/

noncomputable section
namespace BMSZ.AC.Commutative
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres TensorProduct

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}

open Fock

/-- Every chart of the full polarization with its two actual pullbacks
has the same comparison property for the native actions. -/
theorem native_chart (hs : ClassicalCover s) (ht : ClassicalCover t)
    {ι : Type} [Fintype ι]
    (α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)) (β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V))
    (hx : (shape P xs).Nonempty) :
    letI := (pullback α β).toAlgebra
    letI := (pullback β α).toAlgebra
    ∀ c : Polarized P Q xs α β, Comparison s t xs (Native.action c s t) := by
  let _ := (pullback α β).toAlgebra
  let _ := (pullback β α).toAlgebra
  have h₁ := Stabilizer.SquareRoot.towers α β
  have h₂ := Stabilizer.SquareRoot.towers β α
  exact fun c ↦ comparison hs ht (Native.actions c s t) c hx

/-- Existence on every regular descent. No oscillator, choice of
filtration or external algebraic length assertion enters. -/
theorem native (hs : ClassicalCover s) (ht : ClassicalCover t) (hd : P.IsHoweDual Q)
    (h : DualPart.RegularDescent xs (finrank ℂ V)) (hx : (shape P xs).Nonempty) :
    ∃ (k : ℕ) (α : (Fin k → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W))
      (β : (Fin k → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)),
      letI := (pullback α β).toAlgebra
      letI := (pullback β α).toAlgebra
      ∃ c : Polarized P Q xs α β, Comparison s t xs (Native.action c s t) := by
  obtain ⟨k,α,β,c⟩ := polarized_coordinates hd h hx
  exact ⟨k,α,β,c,native_chart hs ht α β hx c⟩

end BMSZ.AC.Commutative
