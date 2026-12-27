import CombUnipotent.Cartans.RealMatrixDerivative

/-! # Computing the entire centralizer of a full-rank diagonal Lie algebra -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End FormData Change
variable {I : Type} [Fintype I] {D : FormData I}
  {U : Type} [AddCommGroup U] [Module ℝ U]

namespace Diagonal
variable (F : Diagonal D U) [DecidableEq I]

theorem distinct {u : U} (h : (F.op u).charpoly.Separable) :
    Function.Injective (F.value u) := by
  intro i j e
  by_contra hn
  have hi : (F.op u).HasEigenvector (F.value u i) (letter i) :=
    ⟨mem_eigenspace_iff.mpr (letter_scale i _), letter_ne i⟩
  obtain ⟨c,hc⟩ := proportional h hi
    (show F.op u (letter j) = F.value u i • letter j by rw [e]; exact letter_scale j _)
  simpa [letter_apply,Ne.symm hn] using congrFun hc j

variable [FiniteDimensional ℝ U] (hr : finrank ℂ (Vec I) / 2 ≤ finrank ℝ U)
  {T : Set (Vec I)} (hm : maximal D T)

include hr hm in
theorem member (g : Vec I ≃ₗ[ℂ] Vec I) :
    g ∈ centralizer D.space (Set.range F.op) ↔
      ∃ z ∈ T, ∀ x, g x = scales z x := by
  constructor
  · rintro ⟨hg,hd,hc⟩
    obtain ⟨R,⟨u,hu⟩,_⟩ := F.family.generic_centralizer F.injective hr
    have he : (F.op u).charpoly.Separable := by
      change F.op u = R.op at hu
      rw [hu]
      exact R.simple
    have hs : separates {F.value u} := fun _ _ hn ↦ ⟨_,rfl,(F.distinct he).ne hn⟩
    have hz : centralizes g {F.value u} := by
      rintro _ (rfl : _ = F.value u) x
      exact DFunLike.congr_fun (hc (F.op u) ⟨u,rfl⟩).eq.symm x
    obtain ⟨z,hz⟩ := Change.diagonal g hs hz
    exact (hm.2 g hg hd).mp (centralizes_of_scale g _ (scale_of_diagonal g hz))
  · rintro ⟨z,hz,hg⟩
    obtain ⟨f,hf,hd,he⟩ := hm.1 z hz
    have : g = f := LinearEquiv.ext fun x ↦ (hg x).trans (he x).symm
    subst g
    refine ⟨hf,hd,?_⟩
    rintro _ ⟨u,rfl⟩
    apply LinearMap.ext
    intro x
    change scales (F.value u) (f x) = f (scales (F.value u) x)
    rw [he,he]
    funext i
    exact mul_right_comm _ _ _

include hr hm in
theorem realization : realizes D.space (centralizer D.space (Set.range F.op)) D T := by
  refine ⟨⟨LinearEquiv.refl _ _,fun _ _ ↦ rfl,fun _ ↦ rfl,fun _ _ ↦ rfl⟩,?_,?_⟩
  · exact fun g ↦ (F.member hr hm g).mp
  · intro z hz
    obtain ⟨g,_,_,he⟩ := hm.1 z hz
    exact ⟨g,(F.member hr hm g).mpr ⟨z,hz,he⟩,he⟩
end Diagonal

end BMSZ.Counting.RealMatrix.Regular
