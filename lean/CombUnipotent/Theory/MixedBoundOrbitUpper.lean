import CombUnipotent.Theory.MixedBoundOrbitClassical

/-! # Recovering one point of sufficient dimension on the compact-finite support -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module
open GoodOscillator Analysis.Polar.Lie Analysis.OpenCell.Compact
open ClassicalSpace.PolarOrbit.Infinitesimal
open MvPolynomial

variable {D : LocalData} [LocalAssumptions D] {S : Stage}
  (v : Realization S.toClassicalGroup S.dirs) (u : OrbitFrame S)
  (P : Central.Parameters D S) (Y : Smooth S) (L : Layers S.V Y.E)


theorem support_upper (h : OrbitBounds S)
    (ht : Nontrivial Y.E) (hf : Layers.Good u.P S.native.K.subtype Y.π L)
    (hs : Saturated v Y L) : SupportDimension v Y L := by
  let U := Weak.matrices (A := S.toClassicalGroup) L
  have hu : U ⊆ S.space.g := fun x hx ↦ (Weak.supported_in_p (d := v.cover) hf hx).1
  by_cases hn : ∀ x ∈ U, IsNilpotent x
  · have one : (1:S.R) ∉ Annihilator.ideal Y.d := by
      intro h
      have ht : Y.d 1 = 0 := LinearMap.ext (Annihilator.mem.mp h)
      exact one_ne_zero ((map_one Y.d).symm.trans ht)
    obtain ⟨a,ha⟩ := top_projection v (Annihilator.ideal Y.d) one
    obtain ⟨x,hx,hp⟩ := dense_orbit U hu hn (transfer_projection hs ha)
    exact ⟨x,hx,fun ys hy ↦ h.upper x (hu hx) ys hy _ ⟨a,hp⟩⟩
  push Not at hn
  obtain ⟨x,hx,hn⟩ := hn
  exact ⟨x,hx,fun _ hy ↦ (hn hy.nilpotent).elim⟩

def SaturationTheorem : Prop :=
  ∀ Y : Smooth S, @CompleteSpace Y.E (IsTopologicalAddGroup.rightUniformSpace _) →
    Genuine S.native.defining Y.π → Nontrivial Y.E →
    Analysis.Positive.Irreducible (fun g ↦ (Y.π g).toLinearMap) →
    Infinitesimal Y.d S.center.incl (S.center.character S.rows) →
    ∀ L : Layers S.V Y.E, Layers.Good u.P S.native.K.subtype Y.π L → Saturated v Y L

theorem estimates_of_orbits (h : OrbitBounds S)
    (hb : ContainsDual v u P) (hs : SaturationTheorem v u) : Estimates u P := by
  apply (estimates_matrix v u P).mpr
  refine ⟨maximal_lower v u P h hb,?_⟩
  intro X hc hg ht hi hz F hf
  exact support_upper v u X F h ht hf (hs X hc hg ht hi hz F hf)

end BMSZ.Theory.MixedBound
