import CombUnipotent.LeviExtension.SignedLayerRank
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # The layer-rank double sum evaluates the signed cycle -/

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

/-- The layer-rank double sum evaluates the signed cycle. -/
theorem signed_layer_cycle
    (hr : RowType C s 0) (hp : Permitted s k E)
    (ha : c ∈ choices s k E) (ht : T ∈ C.p) (hn : IsNilpotent T)
    (hf : Fits C T D) (he : point D.unmark = point (term s k E c))
    (hJ : Fintype.card J = (if exceptional (orthogonal s) k (cols E) then (if value D.unmark (position (cols E) k) = eqPair 1 then 2 else 0) else 1))
    (hΛ : Fintype.card Λ = Fintype.card J)
    (hm : Over s (cols E) p m)
    (hmE : m (point E) = ((∑ j : R, finrank ℂ (Fibre (N j) x) : ℕ) : ℤ)) :
    inductionMap s k m (point D.unmark) =
      ((∑ j : R, ∑ _i : Λ, finrank ℂ (Fibre (N j) x) : ℕ) : ℤ) := by
  let A : ℕ := {P | fixed_choice C T (cols E) k P}.ncard
  let a : ℕ := ∑ j : R, finrank ℂ (Fibre (N j) x)
  let b : ℕ := ∑ j : R, ∑ _i : Λ, finrank ℂ (Fibre (N j) x)
  have hterm : A = SYD.multiplicity s k (rows E) :=
    signed_term_count hr hp ha ht hn hf he
  have hcard : Fintype.card Λ = SYD.multiplicity s k (rows E) :=
    cartan_term_cardinal hr hp ha ht hn hf he hJ hΛ
  have hΛA : Fintype.card Λ = A := hcard.trans hterm.symm
  have hb : b = a * A := by
    calc
      b = Fintype.card Λ * a := by
        simp [b, a, Finset.mul_sum]
      _ = a * A := by
        rw [hΛA]
        exact Nat.mul_comm _ _
  have hcycle : inductionMap s k m (point D.unmark) =
      m (point E) * (A : ℤ) :=
    signed_cycle_count hr hp ha ht hn hf he hm
  rw [hcycle, hmE]
  change (a : ℤ) * (A : ℤ) = (b : ℤ)
  rw [← Nat.cast_mul, ← hb]

end BMSZ.Theory.LeviExtension.Effective
