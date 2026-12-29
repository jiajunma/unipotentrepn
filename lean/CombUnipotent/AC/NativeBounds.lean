import CombUnipotent.AC.EquivBound

/-! # Lemma 8.5 and Theorem 8.17 on the actual vacuum tensor quotient -/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open Analysis.Symplectic Analysis.Heisenberg Fock.Schrodinger
open ClassicalSpace ClassicalSpace.PolarOrbit
open Cycle.Stabilizer Cycle.Stabilizer.SquareRoot
open scoped TensorProduct

open Orbit Orbit.Levi OrbitFibre Bundles
open Cycle Cayley.KS
open scoped Fibres
open Homogeneous hiding Poly
open LocalAssumptions

variable {S A : ClassicalGroup} (P : ClassicalGroup.SchrödingerPair S A)

namespace Native

/-- The bound may first be read on all symbols. We separately prove
the stronger statement with the annihilator condition. -/
def Comparisons
    (C : ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y], HC (ClassicalLift.target S A) Y →
      DualPart → Prop) : Prop :=
  ∃ (d : ℕ) (α : (Fin d → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V))
    (β : (Fin d → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)),
    letI := (pullback α β).toAlgebra
    letI := (pullback β α).toAlgebra
    ∃ (a : ClassicalLift.Points A → Pol (Fin d) → Pol (Fin d))
      (b : TargetMove (Poly A.V) (Poly S.V) (ClassicalLift.Points S) a)
      (Z : Model (ClassicalLift.source S A) (ClassicalLift.target S A) α β b),
      let := moment_tower (of_pullback α β Z.src)
      let := moment_tower (of_pullback β α Z.tgt)
      let := moment_comm (V := A.V) (W := S.V) (ι := Fin d)
      let := moment_scalar (V := A.V) (ι := Fin d)
      Z.PolynomialResults ∧ VacuumComparison P Z ∧
      ∃ (e : Pol (Fin d) ≃ₗ[ℂ] vacuumPart P)
        (hs : ClassicalCover (ClassicalLift.source S A))
        (ht : ClassicalCover (ClassicalLift.target S A)),
        Z.VacuumMap (Fock.Schrodinger.op P.model.basis) (Analysis.Vacuum.vector P.dim) e ∧
        (∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC (ClassicalLift.source S A) X),
          M.FiniteLength → Result P Z e M (nativeRelations P Z M)) ∧
        (∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC (ClassicalLift.source S A) X),
          M.FiniteLength → ∀ T, Action P Z e M (nativeRelations P Z M) T →
          ∀ xs ys, (shape S.space xs).Nonempty →
          S.space.momentRight A.space ⁻¹' shapeClosure A.space ys ⊆
            S.space.momentLeft A.space ⁻¹' shapeClosure S.space xs →
          M.bounded ys → C _ T xs ∧ ∀ U : HC.Filtration T, U.Supported xs) ∧
        ∀ xs, DualPart.RegularDescent xs (finrank ℂ A.V) → (shape S.space xs).Nonempty →
          let ys := DualPart.momentDescent xs (finrank ℂ A.V)
          ∃ L : GroupOf (ClassicalLift.source S A) ys →ₗ[ℂ]
            GroupOf (dualCover (ClassicalLift.target S A)) xs,
            Geometric (ClassicalLift.source S A) (ClassicalLift.target S A) ys xs L hs ht ∧
            ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC (ClassicalLift.source S A) X),
              M.FiniteLength → M.bounded ys →
              ∀ T, Action P Z e M (nativeRelations P Z M) T →
              C _ T xs ∧ Estimate Z hs ht M T xs L

set_option maxHeartbeats 1200000 in
theorem comparisons
    (C : ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y], HC (ClassicalLift.target S A) Y →
      DualPart → Prop)
    (hc : ClassicalCover (ClassicalLift.target S A) →
      ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (N : HC (ClassicalLift.target S A) Y),
        N.FiniteLength → ∀ xs, (shape S.space xs).Nonempty →
        (∀ U : HC.Filtration N, U.Supported xs) → C Y N xs) :
    Comparisons P C := by
  obtain ⟨d,α,β,a,b,Z,hZ,hv,e,h,exists_action⟩ := lemma_8_4_native P
  letI := (pullback α β).toAlgebra
  letI := (pullback β α).toAlgebra
  let := moment_tower (of_pullback α β Z.src)
  let := moment_tower (of_pullback β α Z.tgt)
  let := moment_comm (V := A.V) (W := S.V) (ι := Fin d)
  let := moment_scalar (V := A.V) (ι := Fin d)
  obtain ⟨hs,ht⟩ := actual_sheets P.dual Z.chart.dual
  refine ⟨d,α,β,a,b,Z,hZ,hv,e,hs,ht,h,exists_action,?_,?_⟩
  · intro X _ _ M hm T hT xs ys hx hi hp
    obtain ⟨T₀,E,hr,he,_⟩ := hT.2.1
    have hu := Z.supported_equiv hs ht hx hi M hm hp T₀ hr T E he
    exact ⟨hc ht _ T hT.1 xs hx hu,hu⟩
  intro xs hreg hx
  obtain ⟨L,⟨hl,hL⟩,_⟩ := Joint.positive_map hs ht (Z.polar hreg hx) Z.actions
  refine ⟨_,geometric hs ht L hl hL,?_⟩
  intro X _ _ M hm hp T hT
  obtain ⟨T₀,E,hr,he,_⟩ := hT.2.1
  have hest := estimate_equiv Z hs ht M T hL hreg hx hm hp hT.1 T₀ hr E he
  exact ⟨hc ht _ T hT.1 xs hx hest.1,hest⟩

/-- Only the forward implication of Lemma 8.2 is used in this assertion. -/
theorem symbols :
    Comparisons P (fun _ _ _ N xs ↦ ∀ U : HC.Filtration N, U.Supported xs) :=
  comparisons P _ fun _ _ _ _ _ _ _ _ h ↦ h

/-- The converse implication for the target is used exactly here. -/
theorem annihilator [DenseOrbit (ClassicalLift.target S A)] :
    Comparisons P (fun _ _ _ N xs ↦ N.bounded xs) := by
  apply comparisons
  intro ht Y _ _ N hn xs hx hu
  obtain ⟨U⟩ := HC.filtration_nonempty hn
  exact (HC.vogan_comparison xs ht hx Y N hn U.levels U.good U.agrees).mpr (hu U)

end Native

end BMSZ.AC
