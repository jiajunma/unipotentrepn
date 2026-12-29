import CombUnipotent.Homogeneous.TwistedIsotropy

/-! # Descent and twisting preserve every invariant subspace -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

open ClassicalSpace.PolarOrbit.Infinitesimal Graded
variable {O : OrbitRanks V xs} {i : O.points}
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {ρ : Stabilizer.groupAt s O i →* Module.End ℂ X}

variable (hs : AC.ClassicalCover s) (h : GenuineFibre s O i ρ)

theorem matrixTwist_untwist (g : Stabilizer.groupAt s O i) :
    (s.vacuum g.val)⁻¹ • matrixTwist hs h (matrixProjection s O i g) = ρ g := by
  rw [matrixTwist_apply,inv_smul_smul₀ (char_nonzero _ _)]

theorem matrixTwist_invariant (P : Submodule ℂ X) :
    InvariantFibre ρ P ↔ ∀ a, ∀ v ∈ P, matrixTwist hs h a v ∈ P := by
  constructor
  · intro hp a v hv
    obtain ⟨g,rfl⟩ := matrixProjection_onto s O i a
    rw [matrixTwist_apply,LinearMap.smul_apply]
    exact P.smul_mem _ (hp g v hv)
  intro hp g v hv
  rw [← matrixTwist_untwist hs h g,LinearMap.smul_apply]
  exact P.smul_mem _ (hp _ v hv)

theorem matrixTwist_simple : SimpleFibre ρ ↔ Nontrivial X ∧
    ∀ P : Submodule ℂ X, (∀ a, ∀ v ∈ P, matrixTwist hs h a v ∈ P) → P = ⊥ ∨ P = ⊤ := by
  unfold SimpleFibre
  simp_rw [matrixTwist_invariant hs h]

theorem matrixTwist_square (g : Stabilizer.groupAt s O i) :
    ((s.vacuum g.val)⁻¹ ^ 2) • (matrixTwist hs h (matrixProjection s O i g))^2 = (ρ g)^2 := by
  rw [← smul_pow, matrixTwist_untwist hs h]

end BMSZ.Homogeneous
