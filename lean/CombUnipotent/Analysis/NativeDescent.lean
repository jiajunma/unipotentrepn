import CombUnipotent.Analysis.NativeLinear

/-! # Descent of the doubled oscillator and its Haar integral to the matrix group -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory RootDensity ActualExtension Symplectic Heisenberg
open Symplectic.Two Positive.ClassicalRoots

variable {S A U R : ClassicalGroup} {l m n : ℕ}

/-- A lift of a matrix, used only in expressions independent of the lift. -/
def matrixLift (S : ClassicalGroup) (x : S.H) : S.G := (S.native.cover.onto x).choose

@[simp] theorem proj_matrixLift (S : ClassicalGroup) (x : S.H) :
    S.native.cover.proj (S.matrixLift x) = x := (S.native.cover.onto x).choose_spec

namespace Diagram
variable (d : Diagram S A U R l m n) (p : Block.StandardDiagram d)

include p in
theorem ambient_kernel (z : S.G) (hz : S.native.cover.proj z = 1) (u : Model n) :
    (d.ambient.atPoint (1,z)).op u = u := by
  have he : S.native.defining.data.rep z = 1 := by
    rw [← S.linear_rep, hz]
    exact map_one S.linearPart.native.defining.data.rep
  have hh : ∀ x, (d.ambient.atPoint (1,z)).sym x = (d.ambient.atPoint 1).sym x := by
    rintro ⟨v,q,c⟩
    rw [← point_join, d.D₀.implements, d.D₀.implements]
    simp only [Prod.fst_one, Prod.snd_one, he, map_one]
  obtain ⟨ζ, _, hζ⟩ := (d.ambient.atPoint (1,z)).projective (d.ambient.atPoint 1) hh
  have hv := (d.ambient.atPoint (1,z)).value_smul _ hζ
  have hone : (d.ambient.atPoint 1).value = 1 := by
    rw [Implementer.value, d.ambient.one, Heisenberg.unit]
  rw [hone, mul_one] at hv
  have hc := p.normalization.doubled.value
    (ker_compact (map_one R.native.defining.data.rep)) (ker_compact he)
  change d.ambient.vacuum (1,z) =
    zeta p.large.standard.line p.middle.standard.line 1 z at hc
  rw [← d.linear_zeta p.middle p.large _ _ (ker_compact he), hz, zeta,
    p.large.standard.line.one, S.linear_cover.standard.line.one, one_zpow, one_zpow,
    one_mul, Oscillator.vacuum_eq] at hc
  rw [hζ, hv.symm.trans hc, one_smul, d.ambient.one]

include p in
theorem ambient_fibre (x : R.G) {g h : S.G}
    (e : S.native.cover.proj g = S.native.cover.proj h) (u : Model n) :
    (d.ambient.atPoint (x,g)).op u = (d.ambient.atPoint (x,h)).op u := by
  have hz : S.native.cover.proj (h⁻¹ * g) = 1 := by rw [map_mul, map_inv, e, inv_mul_cancel]
  rw [show (x,g) = (x,h) * (1,h⁻¹ * g) by simp, d.ambient.mul, d.ambient_kernel p _ hz]

def linearOscillator : Oscillator (R.G × S.linearPart.G) n where
  atPoint a := d.ambient.atPoint (a.1, S.matrixLift a.2)
  one u := (d.ambient_fibre p 1 (g := S.matrixLift 1) (h := 1) (by simp) u).trans
    (d.ambient.one u)
  mul a b u := (d.ambient_fibre p (a.1 * b.1)
    (g := S.matrixLift (a.2 * b.2)) (h := S.matrixLift a.2 * S.matrixLift b.2)
    (by simp) u).trans (d.ambient.mul (a.1, S.matrixLift a.2) (b.1, S.matrixLift b.2) u)
  strong u := by
    have hq : Topology.IsQuotientMap (Prod.map (id : R.G → R.G) S.native.cover.proj) :=
      (IsOpenMap.id.prodMap S.native.cover.openMap).isQuotientMap
        (continuous_id.prodMap S.native.cover.cont)
        (Function.Surjective.prodMap Function.surjective_id S.native.cover.onto)
    apply hq.continuous_iff.mpr
    exact (d.ambient.strong u).congr fun a ↦
      d.ambient_fibre p a.1 (S.proj_matrixLift _).symm u

theorem linear_op (x : R.G) (g : S.G) (u : Model n) :
    ((d.linearOscillator p).atPoint (x,S.native.cover.proj g)).op u =
      (d.ambient.atPoint (x,g)).op u :=
  d.ambient_fibre p x (S.proj_matrixLift _) u

/-- The descended action implements the same Heisenberg automorphisms. -/
def linear_model :
    DualPair R.native.defining S.linearPart.native.defining (d.linearOscillator p) where
  howe := d.D₀.howe
  basis := d.D₀.basis
  implements := by
    rintro ⟨x,h⟩ y a
    have e := d.D₀.implements (x,S.matrixLift h) y a
    simp only [← S.linear_rep (S.matrixLift h), S.proj_matrixLift] at e
    exact e

theorem linear_normalized :
    Normalized (d.linearOscillator p) p.large.standard.line S.linear_cover.standard.line := by
  intro x hx h hh
  obtain ⟨g,rfl⟩ := S.native.cover.onto h
  have hg : g ∈ Kernel.compact S.native.defining.data.rep := hh
  rw [d.linear_op, d.linear_zeta _ _ _ _ hg]
  exact p.normalization.doubled _ hx _ hg

theorem linear_coeff (x : R.G) (g : S.G) (u v : Model n) :
    (d.linearOscillator p).coeff (x,S.native.cover.proj g) u v =
      d.ambient.coeff (x,g) u v := by
  rw [Oscillator.coeff, Implementer.coeff_apply, d.linear_op]
  rfl

theorem linear_integral (x : R.G) (u v : Model n) :
    (∫ h, (d.linearOscillator p).coeff (x,h) u v ∂S.linearPart.dg) =
      ∫ g, d.ambient.coeff (x,g) u v ∂S.dg := by
  have hm : Continuous fun h : S.H ↦ (d.linearOscillator p).coeff (x,h) u v :=
    ((d.linearOscillator p).coeff_continuous u v).comp (continuous_const.prodMk continuous_id)
  rw [show S.linearPart.dg = S.dg.map S.native.cover.proj from rfl,
    integral_map S.native.cover.cont.measurable.aemeasurable hm.aestronglyMeasurable]
  simp only [d.linear_coeff]

end Diagram
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
