import CombUnipotent.AC.SliceEquivariant
import CombUnipotent.Howe.FiniteFiltration
import CombUnipotent.Howe.FiniteClass

/-!
# Comparison with the given extension on all compact sheets

The filtration map is polynomial-linear. On its source it carries
the rational graded action from the pair module. Its target already
has an extension supplied by the analytic cycle, so density applies.
-/

noncomputable section
namespace BMSZ.AC.RealizesFinite
open Module Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.SectionTen.Moment Cycle.Stabilizer.SquareRoot PolynomialImage

variable {S : ClassicalGroup} {E X : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup X] [Module ℂ X]
  {π : S.G →* (E →L[ℂ] E)} {n : ℤ} {d : S.CoverData}
  {M : HC (cover S.space S.sig.kind n) X} {j : X →ₗ[ℂ] E}
  {F : Layers S.V E} (hj : RealizesFinite d π M j)
  (f : Layers.Good (S.native.paths d.finite) S.native.K.subtype (⇑π) F)

include hj f

theorem graded_equivalence [SeparatingDual ℂ E]
    (hs : ClassicalCover (cover S.space S.sig.kind n))
    {v : ClassicalLift.Points S → F.Gr →+ F.Gr}
    (he : v ∘ ClassicalLift.compactLift d.standard.line = f.compact)
    {a : OrbitFibre.Polarized.Compatible (cover S.space S.sig.kind n) v} (ha : a.Algebraic) :
    ∃ (U : HC.Filtration M) (e : U.levels.Gr ≃ₗ[Poly S.V] F.Gr),
      (∀ i, U.levels.space i = (F.space i).comap j) ∧
      (∃ m : Layers.Maps U.levels F j, e.toLinearMap = m.induced) ∧
      ∀ g x, e (U.good.graded g x) = v g (e x) := by
  obtain ⟨U,m,hU,hb,hk⟩ := hj.finite_filtration f hs
  let e := LinearEquiv.ofBijective m.induced hb
  refine ⟨U,e,hU,⟨m,rfl⟩,?_⟩
  refine Rational.intertwines (r := Affine.rep (M.compatible U.good U.agrees)) (t := Affine.rep a)
    (M.regular U.good) (Joint.rational_of_algebraic ha)
    hs.sheets (e.toLinearMap.restrictScalars ℂ) ?_
  intro g x
  obtain ⟨k,hkg⟩ := lift_onto d n g
  change m.induced (U.good.graded g.val x) = v g.val (m.induced x)
  rw [← hkg,hk]
  exact DFunLike.congr_fun (congrFun he k).symm _

open Orbit OrbitFibre OrbitFibre.Polarized Cycle Cayley.KS
open scoped Fibres

theorem graded_reading [SeparatingDual ℂ E]
    (hs : ClassicalCover (cover S.space S.sig.kind n))
    (hc : Covers (cover S.space S.sig.kind n) (ClassicalLift.compactLift d.standard.line))
    {xs : DualPart}
    (hv : Cycle.Valid (cover S.space S.sig.kind n) (ClassicalLift.compactLift d.standard.line)
      xs f.compact) (U : HC.Filtration M) :
    let s := cover S.space S.sig.kind n
    let J := (orbitRanks_placed S.space xs).index s
    (Mixed.classes s xs).valid U.good.graded ∧
      (Mixed.classes s xs).value U.good.graded =
        (Stabilizer.associated J hc).value f.compact := by
  obtain ⟨_,_,v,he,a,ha⟩ := Cycle.valid_iff.mp hv
  obtain ⟨T,e,_,_,hg⟩ := hj.graded_equivalence f hs he ha
  rw [← he] at hv ⊢
  obtain ⟨hv',hval⟩ := Mixed.compact_reading hc ha hv
  have heq (g y) : e.symm (v g y) = T.good.graded g (e.symm y) := by
    apply e.injective
    rw [e.apply_symm_apply,hg,e.apply_symm_apply]
  obtain ⟨hT,hT'⟩ := Mixed.value_equiv hv' e.symm heq
  have hp := ((Mixed.domain _ _ _).mp hT).2.1
  obtain ⟨_,_,hU,he'⟩ := Mixed.independent M T.good U.good T.agrees U.agrees hp
  exact ⟨hU,he'.symm.trans (hT'.symm.trans hval)⟩

end BMSZ.AC.RealizesFinite
