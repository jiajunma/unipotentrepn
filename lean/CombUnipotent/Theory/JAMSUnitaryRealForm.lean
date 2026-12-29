import CombUnipotent.Theory.JAMSUnitaryTangent

/-! # The unitary projection and its two real coordinates -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Opposition

theorem unitary_projection_difference {g : GroupLabel} (x : Signature.group g) :
    Signature.projection g x - Signature.projection g x⁻¹ ∈ unitaryTangent g := by
  change formSkew g (Signature.projection g x - Signature.projection g x⁻¹)
  apply (skew_iff_adjoint (g := g) _).mpr
  rw [signature_adjoint_sub, unitary_projection_inverse x,
    unitary_projection_inverse (x⁻¹), inv_inv, neg_sub]

theorem unitary_exponentials (g : GroupLabel) :
    GoodOscillator.Exponentials (Signature.projection g) (unitaryTangent g) := by
  intro X
  obtain ⟨c, hc, hproj, _⟩ := skew_exp_lift (g := g) (A := X.val) X.prop
  refine ⟨c, hc, ?_⟩
  intro t
  exact hproj t

theorem unitary_skew_pair (g : GroupLabel) :
    Function.Bijective (fun p : (unitaryTangent g) × (unitaryTangent g) ↦ p.1.val + Complex.I •
      p.2.val) := by
  constructor
  · intro a b h
    rcases a with ⟨X, Y⟩
    rcases b with ⟨U, W⟩
    change X.val + Complex.I • Y.val = U.val + Complex.I • W.val at h
    have hzero : X.val - U.val + Complex.I • (Y.val - W.val) = 0 := by
      rw [smul_sub]
      calc
        X.val - U.val + (Complex.I • Y.val - Complex.I • W.val)
            = (X.val + Complex.I • Y.val) - (U.val + Complex.I • W.val) := by abel
        _ = 0 := sub_eq_zero.mpr h
    obtain ⟨hX, hY⟩ := unitary_tangent_real_form (g := g)
      ((unitaryTangent g).sub_mem X.property U.property)
      ((unitaryTangent g).sub_mem Y.property W.property) hzero
    apply Prod.ext
    · exact Subtype.ext (sub_eq_zero.mp hX)
    · exact Subtype.ext (sub_eq_zero.mp hY)
  · intro A
    obtain ⟨X, Y, hX, hY, hA⟩ := unitary_skew_decomposition (g := g) A
    exact ⟨(⟨X, hX⟩, ⟨Y, hY⟩), hA⟩

end BMSZ.Theory.Paper.JAMS.Family
