import CombUnipotent.Howe.OneKernel
import CombUnipotent.Howe.CompactRank
import CombUnipotent.Analysis.NativeRadial
import CombUnipotent.Analysis.IntegralCompactImage

/-!
# Polynomial detection on the compact source

The inverse defining matrix is used because the source acts
on Fock arguments by inverse postcomposition. In rank zero
the whole covering group equals its chosen maximal compact.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory Symplectic Heisenberg QuotientDual
open BMSZ.Analysis.SectionTen.Moment BMSZ.Howe
open Fock Fock.Schrodinger MvPolynomial Module
open scoped Classical ComplexConjugate

variable (A : ClassicalGroup)

theorem compact_mem_maximal [CompactSpace A.G] (g : A.G) : g ∈ A.native.K := by
  have hr := A.compact_iff_rank.mp inferInstance
  have he : A.native.coord g = A.native.coord 1 :=
    funext fun i ↦ (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt) hr).elim
  obtain ⟨x,hx⟩ := A.native.cover.onto (A.native.model.torus (A.native.coord g))
  obtain ⟨k,l,hg⟩ := A.compact_factors g x hx
  obtain ⟨u,v,hu⟩ := A.compact_factors 1 x (he ▸ hx)
  have h : x = (u : A.G)⁻¹ * (v : A.G)⁻¹ := by
    calc
      x = ((u : A.G)⁻¹ * ((u : A.G) * x * v)) * (v : A.G)⁻¹ := by group
      _ = _ := by rw [← hu,mul_one]
  rw [hg,h]
  exact A.native.K.mul_mem (A.native.K.mul_mem k.prop
    (A.native.K.mul_mem (A.native.K.inv_mem u.prop) (A.native.K.inv_mem v.prop))) l.prop

namespace CompactOccurrence

def entries (g : A.G) : Module.Dual ℂ (Module.End ℂ A.V) → ℂ :=
  fun L ↦ L (A.native.defining.data.rep g⁻¹).val.toLinearMap

theorem continuous_entries : Continuous (entries A) := by
  apply continuous_pi
  intro a
  let L := LinearMap.toMatrix A.space.polarBasis A.space.polarBasis
  have h := (a.comp L.symm.toLinearMap).continuous_of_finiteDimensional.comp
    (A.native.native.continuous.comp (A.native.cover.cont.comp continuous_inv))
  refine h.congr fun g ↦ ?_
  change a (L.symm (L (A.matrix.rep (A.native.cover.proj g⁻¹)).val.toLinearMap)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem entries_conj (i : Module.Dual ℂ (Module.End ℂ A.V)) (g : A.G) :
    entries A g (PolynomialImage.conjugateCoord A.space i) = conj (entries A g i) := by
  have ht : A.space.homJ A.space (A.native.defining.data.rep g⁻¹).val.toLinearMap =
      (A.native.defining.data.rep g⁻¹).val.toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := A.space.J_surjective x
    erw [BMSZ.ClassicalSpace.homJ_apply_J]
    exact (A.native.defining.data.rep g⁻¹).prop.2 z
  exact congrArg (fun T ↦ conj (i T)) ht

theorem entries_determine {k l : A.G} (h : entries A k = entries A l) :
    A.native.defining.data.rep k = A.native.defining.data.rep l := by
  have e : (A.native.defining.data.rep k⁻¹).val.toLinearMap =
      (A.native.defining.data.rep l⁻¹).val.toLinearMap :=
    (Module.evalEquiv ℂ (Module.End ℂ A.V)).injective (LinearMap.ext fun i ↦ congrFun h i)
  have H : A.native.defining.data.rep k⁻¹ = A.native.defining.data.rep l⁻¹ :=
    Subtype.ext (LinearEquiv.toLinearMap_injective e)
  rw [map_inv,map_inv] at H
  exact inv_injective H

end CompactOccurrence
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
