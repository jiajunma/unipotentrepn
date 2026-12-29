import CombUnipotent.AC.OperatorGrowth

/-! # The PBW growth comparison without highest weight hypotheses -/

noncomputable section
namespace BMSZ.AC.Growth
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical
open BMSZ.Theory.MixedBound Symbols Fock

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X : Type} [AddCommGroup X] [Module ℂ X] {M : HC s X} {F : Layers V X}

variable [FiniteDimensional ℂ V]

theorem dimension (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (HC.direction Q u))
    (hu : layerBound Q F) {a b : ℕ} (hd : detects M F a b) :
    AV.DualSpace.dim ((AV.enveloping (matrixLie Q)).av M.fibre) ≤
      2 * AV.DualSpace.dim (tracePoint Q '' support Q F.Gr) := by
  let d := AV.DualSpace.dim (tracePoint Q '' support Q F.Gr)
  obtain ⟨C,hC⟩ := hu
  rw [AV.PBW.av,AV.PBW.dim_variety,AV.PBW.dimension_le]
  apply (growth_iff (pbw Q) _ _).mpr
  have aux (m n : ℕ) (hm : m ≤ a*n+b+n) :
      finrank ℂ (F.space m) ≤ (C*(a+b+2)^d)*(n+1)^d := by
    rw [mul_assoc,← mul_pow]
    exact (hC m).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _))
  refine ⟨(C*(a+b+2)^d)^2,fun n ↦ (size_bound hF ha hd n).trans ?_⟩
  rw [two_mul,pow_add,sq,mul_mul_mul_comm]
  exact Nat.mul_le_mul (aux _ n (by omega)) (aux _ n le_rfl)

theorem of_estimates (hu : HilbertBound s) (hd : OperatorDetection s) :
    SymbolGrowth s := by
  intro X _ _ M F hF ha
  obtain ⟨_,_,h⟩ := hd X M F hF ha
  exact dimension hF ha (hu X M F hF ha) h

end BMSZ.AC.Growth
