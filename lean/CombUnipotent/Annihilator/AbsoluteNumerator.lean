import CombUnipotent.Annihilator.VermaMonomials
import CombUnipotent.Annihilator.OrbitDegree

/-! # Character denominator and first degree without a PBW hypothesis -/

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

variable {R : B.Roots} {Q : R.Lattice} {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y)

theorem verma_numerator (ν μ : B.Weight) :
    R.denominator (R.character Y (Z.verma ν)) μ = if μ = ν then 1 else 0 := by
  have : BMSZ.LocalAssumptions.OrdinaryBasis R := ⟨R.verma_pbw⟩
  exact Z.verma_difference R.positive_cartan ν μ

variable (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  [A : BMSZ.LocalAssumptions.RootAndCentre R]
  [C : BMSZ.LocalAssumptions.FiniteCharacters T]
  [H : BMSZ.LocalAssumptions.HighestCharacters Z]
  [N : BMSZ.LocalAssumptions.VermaNumbers Z]

theorem character_moment (u : R.weyl) (q : Q.Q) (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val)) (d : ℕ) :
    B.moment (R.denominator (R.profile (Y.obj (Z.label (u.val (lam+q.val)))))) d =
      Z.numerator P c lam u d (lam+q.val) := by
  have : BMSZ.LocalAssumptions.OrdinaryBasis R := ⟨R.verma_pbw⟩
  exact Z.moment_simple P c lam u q hr hd d

theorem order_by_slices [Pr : BMSZ.LocalAssumptions.PrimitiveOrbit D]
    [Sl : BMSZ.LocalAssumptions.OrbitalSlices R] [Gr : BMSZ.LocalAssumptions.GradedTerms R]
    (u : R.weyl) :
    Z.order P c lam u = R.positive.card - (Z.supportOrbit P c lam u).half := by
  have : BMSZ.LocalAssumptions.OrdinaryBasis R := ⟨R.verma_pbw⟩
  exact Z.order_orbit P c lam u


end Standards
end BMSZ.Counting.Continuation.AV
