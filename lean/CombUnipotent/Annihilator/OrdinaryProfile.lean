import CombUnipotent.Annihilator.VermaMonomials
import CombUnipotent.Annihilator.VermaProfile

/-! # The weight profile and denominator of a cyclic ordinary Verma module -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}

namespace Flag.Roots
variable (R : B.Roots)

variable {M : Fibre D.U} {v : M.V} {ν : B.Weight}

theorem ordinary_profile (hk : PBW.relations M v = R.relations ν)
    (hx : ∀ x, ∃ u, M.d u v = x) (μ : B.Weight) :
    FiniteDimensional ℂ (B.spaceAt M (μ-R.rho)) ∧
      R.profile M μ = R.partitionFunction ν μ :=
  R.profile_of_words R.positive_cartan hk.ge (R.verma_pbw ν M v hk hx) μ

theorem ordinary_delta (hk : PBW.relations M v = R.relations ν)
    (hx : ∀ x, ∃ u, M.d u v = x) (μ : B.Weight) :
    R.denominator (R.profile M) μ = if μ = ν then 1 else 0 :=
  R.delta_of_words R.positive_cartan hk.ge (R.verma_pbw ν M v hk hx) μ

end Flag.Roots

end BMSZ.Counting.Continuation.AV
