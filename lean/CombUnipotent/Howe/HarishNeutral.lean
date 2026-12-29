import CombUnipotent.Howe.HarishCharacter
import CombUnipotent.Theory.JAMSClassicalKernel

/-! # The half-neutral parameter and the entire invariant kernel -/

noncomputable section
namespace BMSZ.Theory.Paper.JAMS.Family
open Module Matrix BMSZ.Counting.Continuation.AV
open BMSZ.Howe.JointTest AdjointSpace UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {f : Family} {n : ℕ}

open Analysis.SectionTen.InductionStep

theorem neutral_spectral (f : Family) (n : ℕ) (l : List ℤ) :
    neutralFunctional f n l = spectral f n (fun i ↦ (Center.point l).getD i.val 0) := by
  ext H
  rw [neutralFunctional_apply,spectral_apply,
    sum_leading (fun i ↦ (l.getD i.val 0 : ℂ)/2 * H.val.val i i)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Center.point,List.getD_eq_getElem?_getD,List.getElem?_map,first]
  cases l[i.val]? <;> simp

theorem neutral_value (hc : classicalSize f n) (l : List ℤ) (hl : l.length = n/2)
    (z : f.invariants n) :
    listValue z ((Center.point l).map (· ^ 2)) = classicalChar f n l (fixedElement z) := by
  rw [listValue_apply hc z _ (by simpa [Center.point] using hl)]
  change (matrixRoots f n).canonical.χ (spectral f n _) (fixedElement z) = _
  rw [← neutral_spectral f n l]
  exact (vermaValue_central (neutralFunctional f n l) (fixedElement z)).symm.trans
    ((matrixRoots f n).top_central (Basis.ofVectorSpace ℂ (matrixUpper f n)) _
      (matrixRoots f n).centre_theorem.system _)

theorem invariant_equations (hc : classicalSize f n) (l : List ℤ) (hl : l.length = n/2) :
    (Set.range fun z : f.invariants n ↦ z.val - algebraMap ℂ (f.U n)
      (listValue z ((Center.point l).map (· ^ 2)))) = f.kernel n l := by
  rw [classical_kernel_character hc hl]
  ext u
  constructor
  · rintro ⟨z,rfl⟩
    dsimp only
    rw [neutral_value hc l hl]
    let c := classicalChar f n l (fixedElement z)
    refine ⟨fixedElement z - algebraMap ℂ _ c,rfl,
      (f.invariants n).sub_mem z.prop ((f.invariants n).algebraMap_mem c),?_⟩
    rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]
  rintro ⟨z,rfl,hz,he⟩
  refine ⟨⟨z.val,hz⟩,?_⟩
  dsimp only
  rw [neutral_value hc l hl,show fixedElement ⟨z.val,hz⟩ = z from rfl,he,map_zero,sub_zero]

end BMSZ.Theory.Paper.JAMS.Family
