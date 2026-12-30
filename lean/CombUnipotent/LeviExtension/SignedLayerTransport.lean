import CombUnipotent.LeviExtension.SignedLayerCycle
import CombUnipotent.LeviExtension.SignedFibreSum
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # Transport the signed layer sum to the family e -/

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

/-- Transport the signed layer sum to the family e. -/
theorem signed_layer_transport
    (hr : RowType C s 0)
    (hp : Permitted s k E)
    (ha : c ∈ choices s k E)
    (ht : T ∈ C.p)
    (hn : IsNilpotent T)
    (hf : Fits C T D)
    (he : point D.unmark = point (term s k E c))
    (hJ : Fintype.card J = (if exceptional (orthogonal s) k (cols E) then (if value D.unmark (position (cols E) k) = eqPair 1 then 2 else 0) else 1))
    (hΛ : Fintype.card Λ = Fintype.card J)
    (hm : Over s (cols E) p m)
    (hmE : m (point E) = ((∑ j : R, finrank ℂ (Fibre (N j) x) : ℕ) : ℤ))
    (e : Λ → Module.End ℂ X)
    (w : ∀ (j : R) i, Fibre (N j) (e i) ≃ₗ[ℂ] Fibre (N j) x) :
    inductionMap s k m (point D.unmark) =
      ((∑ j : R, ∑ i : Λ, finrank ℂ (Fibre (N j) (e i)) : ℕ) : ℤ) := by
  have hcard : Fintype.card Λ =
      {P | fixed_choice C T (cols E) k P}.ncard :=
    (cartan_term_cardinal hr hp ha ht hn hf he hJ hΛ).trans
      (signed_term_count hr hp ha ht hn hf he).symm
  have hcycle :
      inductionMap s k m (point D.unmark) =
        ((∑ j : R, finrank ℂ (Fibre (N j) x) : ℕ) : ℤ) *
          ((Fintype.card Λ : ℕ) : ℤ) := by
    rw [signed_cycle_count hr hp ha ht hn hf he hm, hmE, ← hcard]
  have hS :
      (∑ j : R, ∑ i : Λ, finrank ℂ (Fibre (N j) (e i))) =
        Fintype.card Λ * (∑ j : R, finrank ℂ (Fibre (N j) x)) := by
    calc
      _ = ∑ j : R, Fintype.card Λ * finrank ℂ (Fibre (N j) x) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact signed_fibre_sum e x (w j)
      _ = Fintype.card Λ * (∑ j : R, finrank ℂ (Fibre (N j) x)) := by
        rw [← Finset.mul_sum]
  calc
    inductionMap s k m (point D.unmark) =
        ((∑ j : R, finrank ℂ (Fibre (N j) x) : ℕ) : ℤ) *
          ((Fintype.card Λ : ℕ) : ℤ) := hcycle
    _ = ((Fintype.card Λ * (∑ j : R, finrank ℂ (Fibre (N j) x)) : ℕ) : ℤ) := by
      rw [Nat.cast_mul]
      exact mul_comm _ _
    _ = ((∑ j : R, ∑ i : Λ, finrank ℂ (Fibre (N j) (e i)) : ℕ) : ℤ) := by
      rw [← hS]

end BMSZ.Theory.LeviExtension.Effective
