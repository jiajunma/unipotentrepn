import CombUnipotent.Howe.OneKernel

/-!
# A one-dimensional defining space

The defining action on a line is its determinant. Faithfulness
therefore identifies every nonidentity element with the negative
identity and makes the group a group of order at most two.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters

open Module
variable {A : ClassicalGroup} (hd : A.sig.dim = 1)

include hd

theorem action_on_line (g : A.G) (x : A.V) :
    (A.native.defining.data.rep g).val x = fullDet A g • x := by
  have hr : finrank ℂ A.V = 1 := (defining_dim A).trans hd
  let f : Module.End ℂ A.V := (A.native.defining.data.rep g).val.toLinearMap
  obtain ⟨c,hc,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hr f
  have he : fullDet A g = c := by
    change LinearMap.det f = _
    rw [hc,LinearMap.det_smul,hr,pow_one,LinearMap.det_id,mul_one]
  rw [he]
  exact LinearMap.congr_fun hc x

variable (d : A.CoverData) (h : A.sig.kind ≠ .M)
include d h

theorem line_faithful : Function.Injective (fullDet A) := by
  intro g k e
  apply d.standard.faithful h
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  exact (action_on_line hd g x).trans ((congrArg (· • (x : A.V)) e).trans
    (action_on_line hd k x).symm)

theorem line_involution (g : A.G) : g * g = 1 := by
  apply line_faithful hd d h
  rw [map_mul,map_one,fullDet_square]

theorem line_negative {g : A.G} (hg : g ≠ 1) : fullDet A g = -1 := by
  have e : (fullDet A g)^2 = 1 := by rw [pow_two,fullDet_square]
  exact (sq_eq_one_iff.mp e).resolve_left
    (fun u ↦ hg (line_faithful hd d h (u.trans (map_one _).symm)))

theorem line_cases {g : A.G} (hg : g ≠ 1) (k : A.G) : k = 1 ∨ k = g := by
  by_cases e : k = 1
  · exact Or.inl e
  exact Or.inr (line_faithful hd d h ((line_negative hd d h e).trans
    (line_negative hd d h hg).symm))

end BMSZ.Howe.SmoothTower
