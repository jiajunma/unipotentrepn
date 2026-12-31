import CombUnipotent.Theory.JAMSOrbitTests
import CombUnipotent.Theory.JAMSCharacterIdeal
import CombUnipotent.Annihilator.FaithfulGenerator

/-! # The counit on adjoints, highest weight relations and actions -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Counting.ComplexGroups
open BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open DualPart
open BMSZ.Counting.Continuation.AV

theorem zero_lie_factors {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (d : f.U n
    →ₐ[ℂ] Module.End ℂ V) (hz : ∀ x : f.Lie n, d (ι ℂ x) = 0) :
    d = (Algebra.ofId ℂ (Module.End ℂ V)).comp (matrixData f n).augmentation := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  change d (ι ℂ x) = (Algebra.ofId ℂ (Module.End ℂ V)) ((matrixData f n).augmentation (ι ℂ x))
  have h : (matrixData f n).augmentation (ι ℂ x) = 0 := (matrixData f n).augment_gen x
  rw [hz x, h, map_zero]

theorem augmentation_adjoint {f : Family} {n : ℕ} (a : f.U n ≃ₐ[ℂ] f.U n) (ha : Adjoint a) (u : f.U
    n) :
    (matrixData f n).augmentation (a u) = (matrixData f n).augmentation u := by
  let ε : f.U n →ₐ[ℂ] ℂ := (matrixData f n).augmentation
  have he : ∀ x : f.Lie n, ε (ι ℂ x) = 0 := (matrixData f n).augment_gen
  obtain ⟨g, _, hg⟩ := ha
  have h : ε.comp a.toAlgHom = ε := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change ε (a (ι ℂ x)) = ε (ι ℂ x)
    obtain ⟨y, _, hy⟩ := hg x
    rw [hy, he y, he x]
  exact DFunLike.congr_fun h u

theorem verma_augmentation_zero {f : Family} {n : ℕ} {l : List ℤ} (hw : ∀ x : f.Lie n,
    Family.weight l x = 0) (u : f.U n) (hu : u ∈ f.verma n l) :
    (matrixData f n).augmentation u = 0 := by
  unfold Family.verma at hu
  let ε : f.U n →ₐ[ℂ] ℂ := (matrixData f n).augmentation
  have he : ∀ x : f.Lie n, ε (ι ℂ x) = 0 := (matrixData f n).augment_gen
  refine Submodule.span_induction (motive := fun u _ ↦ ε u = 0) ?_ ?_ ?_ ?_ hu
  · rintro a ⟨x, _, rfl⟩
    rw [hw x, map_zero, sub_zero, he x]
  · exact map_zero ε
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, add_zero]
  · intro a v _ hv
    change ε (a * v) = 0
    rw [map_mul, hv, mul_zero]

end BMSZ.Theory.Paper.JAMS.Family
