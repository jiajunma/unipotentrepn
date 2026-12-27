import CombUnipotent.Analysis.OpenCellCompactTenFiltered

/-! # Kernels of the defining representations in the doubling family -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open Symplectic.Two
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Coordinates for the defining complex space regarded as a real vector space. -/
structure MatrixCoordinates (S : ClassicalGroup) (T : S.G →* (D →L[ℝ] D)) where
  e : S.V ≃ₗ[ℝ] D
  action : ∀ g x, T g (e x) = e ((S.native.defining.data.rep g).val x)

namespace MatrixCoordinates

variable {T : S.G →* (D →L[ℝ] D)} (c : MatrixCoordinates S T)

include c in
theorem same (g h : S.G) : T g = T h ↔ S.native.defining.data.rep g = S.native.defining.data.rep h := by
  constructor
  · intro he
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    apply c.e.injective
    exact (c.action g x).symm.trans ((congrArg (fun t : D →L[ℝ] D ↦ t (c.e x)) he).trans
      (c.action h x))
  · intro he
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := c.e.surjective x
    rw [c.action,c.action,he]

include c in
theorem kernel (g : S.G) : T g = 1 ↔ S.native.defining.data.rep g = 1 := by
  simpa only [map_one] using c.same g 1

include c in
theorem faithful (d : CoverData S) (hs : S.sig.kind ≠ .M) : Function.Injective T :=
  fun _ _ he ↦ d.standard.faithful hs ((c.same _ _).mp he)

include c in
theorem small (d : CoverData S) : ∃ z, ∀ g, T g = 1 → g = 1 ∨ g = z := by
  by_cases h : ∀ g, T g = 1 → g = 1
  · exact ⟨1,fun g hg ↦ Or.inl (h g hg)⟩
  push Not at h
  obtain ⟨z,hz,hn⟩ := h
  have hs : S.sig.kind = .M := by
    by_contra h'
    exact hn (c.faithful d h' (hz.trans (map_one T).symm))
  let a := d.standard.mp hs
  have hu (g : S.G) (hg : T g = 1) (he : g ≠ 1) : a.root g = -1 :=
    (a.line d.standard.matched hs).deck hs ((c.kernel g).mp hg) he
  refine ⟨z,fun g hg ↦ or_iff_not_imp_left.mpr (fun he ↦ ?_)⟩
  let u := fun t (ht : T t = 1) ↦
    (⟨t,ker_compact ((c.kernel t).mp ht)⟩ : Kernel.compact S.native.defining.data.rep)
  suffices u g hg = u z hz from congrArg Subtype.val this
  apply a.equiv.injective
  apply Subtype.ext
  apply Prod.ext
  · rw [a.over,a.over]
    exact (c.same _ _).mp (hg.trans hz.symm)
  · apply Units.ext
    exact (a.root_apply g (u g hg).prop).symm.trans
      ((hu g hg he).trans ((hu z hz hn).symm.trans (a.root_apply z (u z hz).prop)))

include c in
theorem finite (d : CoverData S) : {g | T g = 1}.Finite := by
  obtain ⟨z,hz⟩ := c.small d
  exact ((Set.finite_singleton z).insert 1).subset (fun g hg ↦ hz g hg)

end MatrixCoordinates

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
