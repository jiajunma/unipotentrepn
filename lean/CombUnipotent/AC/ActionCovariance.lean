import CombUnipotent.AC.TranslateInputs
import CombUnipotent.AC.PBWEvaluation

/-! # Covariance for arbitrary elements of the enveloping algebra -/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical
open Symbols UniversalEnvelopingAlgebra

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X : Type} [AddCommGroup X] [Module ℂ X] {M : HC s X} {F : Layers V X}

/-- The action used here is exactly the representation defining the PBW variety. -/
theorem covariance (M : HC s X) (k : G) (u : algebra Q) (x : X) :
    M.K k (atVector M x u) =
      atVector M (M.K k x) (Isometry.twist (Isometry.image s k) u) := by
  let T := Isometry.twist (Isometry.image s k)
  change M.K k (M.fibre.d u x) = M.fibre.d (T u) (M.K k x)
  let i := ι ℂ (L := matrixLie Q)
  have hu : u ∈ Algebra.adjoin ℂ (Set.range i) := by
    rw [show Algebra.adjoin ℂ (Set.range i) = ⊤ from AV.enveloping_generated (matrixLie Q)]
    trivial
  induction hu using Algebra.adjoin_induction generalizing x with
  | mem a ha =>
    obtain ⟨b,rfl⟩ := ha
    dsimp only [T,i]
    erw [Isometry.twist_gen,M.generator,M.generator]
    exact M.cov k b x
  | algebraMap c =>
    erw [AlgEquiv.commutes,AlgHom.commutes]
    exact map_smul (M.K k) c x
  | add a b _ _ ha hb =>
    rw [map_add T,map_add M.fibre.d,map_add M.fibre.d]
    change M.K k (M.fibre.d a x + M.fibre.d b x) =
      M.fibre.d (T a) (M.K k x) + M.fibre.d (T b) (M.K k x)
    erw [map_add (M.K k),ha,hb]
    rfl
  | mul a b _ _ ha hb =>
    rw [map_mul T,map_mul M.fibre.d,map_mul M.fibre.d]
    change M.K k (M.fibre.d a (M.fibre.d b x)) =
      M.fibre.d (T a) (M.fibre.d (T b) (M.K k x))
    erw [ha,hb]

end BMSZ.AC.HC
