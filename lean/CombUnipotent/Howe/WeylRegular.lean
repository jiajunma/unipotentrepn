import CombUnipotent.Howe.WeylJoint
import CombUnipotent.Analysis.IntegralPolarAverage

/-!
# Polynomiality of the full adjoint orbit in the enveloping algebra

With the trivial grading the complexified compact group is the
whole complex isometry group. Its action on any word is polynomial
in the matrix entries, since inverse matrices are adjoints.
-/

noncomputable section
namespace BMSZ.Howe
open Module Analysis.SectionTen.Moment Fock ClassicalSpace
open Complex (I)
open scoped Classical

open BMSZ.AC BMSZ.AC.Symbols BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Theory.Annihilator
open BMSZ.Counting.Continuation UniversalEnvelopingAlgebra
open ClassicalSpace.PolarOrbit OrbitFibre
attribute [local instance 2000] LieRing.ofAssociativeRing

namespace CenterImage
open AC.Isometry
variable {V : Type} [AddCommGroup V] [Module ℂ V] {P : ClassicalSpace V}

def fullCover (P : ClassicalSpace V) : Cover P.isometryGroup (positive P) where
  rep := P.isometryGroup.subtype
  compact g := ⟨g.prop,fun _ ↦ rfl⟩
  onto g h := ⟨⟨g,h.1⟩,rfl⟩
  vacuum := 1

variable [FiniteDimensional ℂ V]

theorem adjoint_regular (x : matrixLie P) :
    MatrixMap (fullCover P) (fun g ↦ adjoint g x) := by
  let i : matrixLie P →ₗ[ℂ] End ℂ V := P.g.subtype
  obtain ⟨p,hp⟩ := i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr P.g.subtype_injective)
  have m := MatrixMap.matrix (fullCover P)
  have h := (MatrixMap.pair (LinearMap.llcomp ℂ V V V)
    (m.post ((LinearMap.llcomp ℂ V V V).flip x.val)) m.inv).post p
  convert h using 1
  funext g
  exact (DFunLike.congr_fun hp (adjoint g x)).symm

theorem twist_regular (u : algebra P) :
    MatrixMap (fullCover P) (fun g ↦ twist g u) := by
  have hu : u ∈ Algebra.adjoin ℂ (Set.range (ι ℂ (L := matrixLie P))) := by
    rw [AV.enveloping_generated]
    trivial
  induction hu using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨x,rfl⟩ := hu
    simp only [twist_gen]
    exact (adjoint_regular x).post (ι ℂ).toLinearMap
  | algebraMap c =>
    simp only [AlgEquiv.commutes]
    exact MatrixMap.constant _
  | add u v _ _ h k =>
    simp only [map_add]
    exact h.add k
  | mul u v _ _ h k =>
    simp only [map_mul]
    exact MatrixMap.pair (LinearMap.mul ℂ (algebra P)) h k

end CenterImage

end BMSZ.Howe
