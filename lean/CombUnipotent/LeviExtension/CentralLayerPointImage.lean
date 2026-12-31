import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Submodule.Equiv
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A B M N : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- The pure tensor map carries products of sets to products of images. -/
theorem central_point_image (S : Set A) (T : Set M) :
    TensorProduct.mk A B M 1 '' (S • T) =
      (algebraMap A B '' S) • (TensorProduct.mk A B M 1 '' T) := by
  have hsmul (a : A) (m : M) :
      TensorProduct.mk A B M 1 (a • m) =
        algebraMap A B a • TensorProduct.mk A B M 1 m := by
    rw [map_smul]
    exact (IsScalarTower.algebraMap_smul B a _).symm
  change TensorProduct.mk A B M 1 ''
      Set.image2 (fun (a : A) (m : M) => a • m) S T =
    Set.image2 (fun (b : B) (y : B ⊗[A] M) => b • y)
      (algebraMap A B '' S) (TensorProduct.mk A B M 1 '' T)
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases Set.mem_image2.mp hz with ⟨a, ha, m, hm, rfl⟩
    refine Set.mem_image2.mpr
      ⟨algebraMap A B a, ⟨a, ha, rfl⟩,
        TensorProduct.mk A B M 1 m, ⟨m, hm, rfl⟩, ?_⟩
    exact (hsmul a m).symm
  · intro hx
    rcases Set.mem_image2.mp hx with
      ⟨b, ⟨a, ha, rfl⟩, y, ⟨m, hm, rfl⟩, hxy⟩
    refine ⟨a • m, Set.mem_image2.mpr ⟨a, ha, m, hm, rfl⟩, ?_⟩
    exact (hsmul a m).trans hxy

end BMSZ.Theory.LeviExtension.Effective
