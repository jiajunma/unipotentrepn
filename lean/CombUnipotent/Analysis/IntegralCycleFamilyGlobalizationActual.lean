import CombUnipotent.Analysis.IntegralCycleFamilyGlobalizationClosed

/-! # Closed images on the actual bounded cycle domain -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Globalization
open StarExact StarExact.Decay

section

variable {V K G X I : Type} [Group G] [Group K]
  [AddCommGroup V] [Module ℂ V] [Fintype I] {P : Paths V G I} {i : K →* G}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  {t : G →* (X →L[ℂ] X)} {F : Layers V X}

/-- The compact and infinitesimal relations used in full faithfulness
act on all compact finite vectors. -/
theorem relations [SeparatingDual ℂ X] (h : Layers.Good P i t F)
    (D : Moment.Differential P t) (x : finiteSpace i t) :
    (∀ k, t (i k) x.val ∈ finiteSpace i t) ∧
      ∀ a, D.act a x.val ∈ finiteSpace i t := by
  obtain ⟨n,hn⟩ := h.exhaustive x.val x.prop
  refine ⟨fun k ↦ (h.exhausts _).mpr ⟨n,h.stable n k _ hn⟩,fun a ↦ ?_⟩
  obtain ⟨D',hD⟩ := h.differential
  have he : D.act a x.val = F.act a x.val := by
    rw [← hD]
    exact D.intertwines_act (.id ℂ X) (fun _ _ ↦ rfl) D' a x.val
  rw [he]
  exact (h.exhausts _).mpr ⟨n+1,F.step a n _ hn⟩

end

variable {A : ClassicalGroup} {d : A.CoverData} {xs : DualPart}
  {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  {t : A.G → X →L[ℂ] X} {r : A.G →* (Y →L[ℂ] Y)} {a b : SYD.Cycle}
  {s : A.G → Z →L[ℂ] Z} {M : Pairing Y Z}

/-- The action in a test is stored pointwise. Apply the extension
theorem to its underlying representation. -/
def Extends (d : A.CoverData) (t : A.G → X →L[ℂ] X) (r : A.G →* (Y →L[ℂ] Y)) :=
  ∀ u : A.G →* (X →L[ℂ] X), ⇑u = t →
    OnLayers (A.native.paths d.finite) A.native.K.subtype u r

theorem closed (hx : (Weak.actual d xs).has t a) (hy : (Weak.actual d xs).has r b)
    (c : CompactSource A.dk A.native.K.subtype r s M) (h : Extends d t r) :
    ClosedImages t r := by
  obtain ⟨u,v,rfl,hv,_⟩ := hx
  obtain ⟨r',w,hr,hw,_⟩ := hy
  have hr' : r' = r := MonoidHom.ext (congrFun hr)
  subst r'
  have := hv.2.1.poly
  have := hw.2.1.poly
  have := hw.2.1.separated
  obtain ⟨_,hF,_⟩ := hv.2.2
  obtain ⟨_,hG,_⟩ := hw.2.2
  obtain ⟨D,_⟩ := hF.differential
  obtain ⟨E,_⟩ := hG.differential
  intro p he
  apply closed_of_finite (h u rfl) D E hw.2.1 p he
  intro y hy hf
  have hc : Continuous fun k ↦ r (A.native.K.subtype k) y := by
    simpa only [Function.comp_def,map_inv,inv_inv] using (c.inverse y).comp continuous_inv
  exact reproduced_mem_range c.paired c.finite hv.2.1.average c.weak he hy
    (reproduced_inverse (finite_reproduced A.dk A.native.K.subtype r y hc hf))

end Globalization

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
