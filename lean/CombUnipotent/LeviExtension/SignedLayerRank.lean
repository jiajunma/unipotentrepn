import CombUnipotent.LeviExtension.SignedLayerTotal
import CombUnipotent.LeviExtension.CartanTermCardinal
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # The total fibre dimension is the outer sum times the Cartan multiplicity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

open BMSZ BMSZ.Orbit ClassicalSpace Levi MvPolynomial
open ClassicalSpace.PolarOrbit SYD BMSZ.Analysis

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {T : Module.End ℂ V} {k : ℕ}
    {s : Kind} {E : SYD} {D : ILS} {c p : Signs}
    {J Λ : Type} [Fintype J] [Fintype Λ] {m : SYD.Cycle}
    {X R : Type} [AddCommGroup X] [Module ℂ X] [Fintype R]
open BMSZ.Analysis.SectionTen.Moment (Poly Fibre)
variable (N : R → Type) [∀ j, AddCommGroup (N j)] [∀ j, Module ℂ (N j)]
    [∀ j, Module (Poly X) (N j)] [∀ j, IsScalarTower ℂ (Poly X) (N j)] (x : Module.End ℂ X)

/-- The total fibre dimension is the outer sum times the Cartan multiplicity. -/
theorem signed_layer_rank
    (hr : RowType C s 0) (hp : Permitted s k E) (ha : c ∈ choices s k E)
    (ht : T ∈ C.p) (hn : IsNilpotent T) (hf : Fits C T D)
    (he : point D.unmark = point (term s k E c))
    (hJ : Fintype.card J =
      (if exceptional (orthogonal s) k (cols E) then
        (if value D.unmark (position (cols E) k) = eqPair 1 then 2 else 0)
      else 1))
    (hΛ : Fintype.card Λ = Fintype.card J) :
    (∑ j : R, ∑ _i : Λ, finrank ℂ (Fibre (N j) x)) =
      (∑ j : R, finrank ℂ (Fibre (N j) x)) * SYD.multiplicity s k (rows E) := by
  rw [signed_layer_total N x (Λ := Λ),
    cartan_term_cardinal hr hp ha ht hn hf he hJ hΛ]

end BMSZ.Theory.LeviExtension.Effective
