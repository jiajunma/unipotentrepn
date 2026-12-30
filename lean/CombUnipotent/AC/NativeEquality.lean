import CombUnipotent.AC.GoodIdentity
import CombUnipotent.AC.NativeBounds

/-! # Equality on the compact-finite vacuum quotient for the specified real pair -/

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

variable {S A : ClassicalGroup} (P : ClassicalGroup.SchrödingerPair S A)

namespace Native

/-- One chart, one map of bundle classes and all compatible good
filtrations. The last predicate records any additional support conclusion. -/
def Equality (xs : DualPart)
    (C : ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y], HC (ClassicalLift.target S A) Y → Prop) : Prop :=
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
        let ys := DualPart.momentDescent xs (finrank ℂ A.V)
        ∃ L : GroupOf (ClassicalLift.source S A) ys →ₗ[ℂ]
          GroupOf (dualCover (ClassicalLift.target S A)) xs,
          Geometric (ClassicalLift.source S A) (ClassicalLift.target S A) ys xs L hs ht ∧
          ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC (ClassicalLift.source S A) X),
            M.FiniteLength → M.bounded ys →
            ∀ T, Action P Z e M (nativeRelations P Z M) T →
            C _ T ∧ Estimate Z hs ht M T xs L ∧
              ∀ (F : HC.Filtration M) (U : HC.Filtration T),
                U.targetCycle ht xs = L (cycle hs ys F.good.graded)

variable {xs : DualPart} (hreg : DualPart.RegularDescent xs (finrank ℂ A.V))
  (he : finrank ℂ A.V - xs.tail.sum ≤ 1) (hx : (shape S.space xs).Nonempty)

include hreg he hx

set_option maxHeartbeats 1200000 in
theorem equality_of_support
    (C : ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y], HC (ClassicalLift.target S A) Y → Prop)
    (hc : ClassicalCover (ClassicalLift.target S A) →
      ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (N : HC (ClassicalLift.target S A) Y),
        N.FiniteLength → (∀ U : HC.Filtration N, U.Supported xs) → C Y N) :
    Equality P xs C := by
  obtain ⟨d,α,β,a,b,Z,hZ,hv,e,h,exists_action⟩ := lemma_8_4_native P
  let := (pullback α β).toAlgebra
  let := (pullback β α).toAlgebra
  let := moment_tower (of_pullback α β Z.src)
  let := moment_tower (of_pullback β α Z.tgt)
  let := moment_comm (V := A.V) (W := S.V) (ι := Fin d)
  let := moment_scalar (V := A.V) (ι := Fin d)
  obtain ⟨hs,ht⟩ := actual_sheets P.dual Z.chart.dual
  have hv' := Native.squares P.dual Z.chart.dual
  obtain ⟨L,⟨hl,hL⟩,_⟩ := Joint.positive_map hs ht (Z.polar hreg hx) Z.actions
  refine ⟨d,α,β,a,b,Z,hZ,hv,e,hs,ht,h,exists_action,_,geometric hs ht L hl hL,?_⟩
  intro X _ _ M hm hp T hT
  obtain ⟨T₀,E,hr,hk,_⟩ := hT.2.1
  have hest := estimate_equiv Z hs ht M T hL hreg hx hm hp hT.1 T₀ hr E hk
  refine ⟨hc ht _ T hT.1 hest.1,hest,fun F U ↦ ?_⟩
  exact (equality_equiv Z hs ht hv' hL hreg he hx hp hm T T₀ hr E hk F U).2

theorem symbol_equality :
    Equality P xs (fun _ _ _ T ↦ ∀ U : HC.Filtration T, U.Supported xs) :=
  equality_of_support P hreg he hx _ fun _ _ _ _ _ _ h ↦ h

set_option maxHeartbeats 1600000 in
theorem bounded_equality :
    Equality P xs (fun _ _ _ T ↦ T.bounded xs) := by
  obtain ⟨d,α,β,a,b,Z,hZ,hv,e,hs,ht,h,acts,L,hL,hl⟩ := symbol_equality P hreg he hx
  letI := (pullback α β).toAlgebra
  letI := (pullback β α).toAlgebra
  let := moment_tower (of_pullback α β Z.src)
  let := moment_tower (of_pullback β α Z.tgt)
  let := moment_comm (V := A.V) (W := S.V) (ι := Fin d)
  let := moment_scalar (V := A.V) (ι := Fin d)
  refine ⟨d,α,β,a,b,Z,hZ,hv,e,hs,ht,h,acts,L,hL,?_⟩
  intro X _ _ M hm hb T hT
  exact ⟨IdealTransfer.native_action_bound P Z e M (regular_inclusion Z.chart.dual hreg hx)
    hb T hT,(hl X M hm hb T hT).2⟩

end Native

end BMSZ.AC
