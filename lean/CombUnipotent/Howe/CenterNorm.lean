import CombUnipotent.Howe.CenterProduct
import CombUnipotent.Theory.GoodOscillatorCatalog

/-!
# Separation on the whole center from the indexed evaluations

Multiply a central element by its image under the diagram
involution. The product lies in the indexed subalgebra. Evaluation
there and cancellation in the enveloping algebra give separation
without presupposing the full Harish-Chandra isomorphism.
-/

noncomputable section
namespace BMSZ.Howe.CenterIndex
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.RootDensity
open Theory Theory.GoodOscillator Theory.Paper.Howe BMSZ.Howe.CenterTransfer
open Theory.GoodCoinvariant Theory.GoodParameter Theory.GoodTower
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open BMSZ.Howe.CenterIndex
variable {D : LocalData} {M : Models} {s : Kind} {z : Orbit.Signs} {f : RealForm D M s z}
  (u : AtGroup f)

theorem swap_twice (x : Subalgebra.center ℂ f.R) :
    f.F.swap (f.F.swap x.val) = x.val := by
  obtain ⟨a,ha,b,hb,rfl⟩ := split_center f.F x
  simp only [Subalgebra.coe_add,Subalgebra.coe_mul,map_add,map_mul,
    invariant_fixed f.F ha,invariant_fixed f.F hb,f.F.negative,map_neg,neg_neg]

theorem norm_indexed (x : Subalgebra.center ℂ f.R) :
    x * Central.onCenter f.F.swap x ∈ Theory.GoodOscillator.invariant f.F := by
  apply fixed_invariant
  change f.F.swap (x.val * f.F.swap x.val) = x.val * f.F.swap x.val
  rw [map_mul,swap_twice,Subalgebra.mem_center_iff.mp x.prop]

include u in
theorem vanishes_on_indices (x : Subalgebra.center ℂ f.R) (hx : x ∈ Theory.GoodOscillator.invariant f.F)
    (h : ∀ (l : List ℂ) (e : l.length = f.base.sig.dim/2), f.hc l e x = 0) :
    x.val = 0 := by
  obtain ⟨a,ha⟩ := u.indexes x hx
  obtain ⟨b,hb⟩ := u.indexes 0 (Theory.GoodOscillator.invariant f.F).zero_mem
  have he : f.center.incl a = f.center.incl b := by
    apply f.center.separates
    intro l hl
    change f.center.eval l a = f.center.eval l b
    rw [← f.eval l hl,← f.eval l hl,ha,hb,h,map_zero]
  rw [← f.input,← f.input,ha,hb] at he
  exact he

theorem whole_separation (x : Subalgebra.center ℂ f.R)
    (h : ∀ (l : List ℂ) (_ : l.length = f.base.sig.dim/2) (F : Module.Dual ℂ f.R),
      Highest u.roots l F → F x.val = 0) : x.val = 0 := by
  let y := Central.onCenter f.F.swap x
  have he : (x*y).val = 0 := by
    apply vanishes_on_indices u _ (norm_indexed x)
    intro l hl
    obtain ⟨i,hi⟩ := u.indexes _ (norm_indexed x)
    obtain ⟨E,hf,_⟩ := u.evaluations l hl
    have hu : Highest u.roots l E.forward := highest_of_projection E
    rw [← show f.F.inv i = x*y from hi,← hf,hi]
    exact (highest_product hu y x.val).trans (by rw [h l hl E.forward hu,zero_mul])
  let := chart_domain u.realization
  rcases eq_zero_or_eq_zero_of_mul_eq_zero (show x.val * f.F.swap x.val = 0 from he) with e|e
  · exact e
  exact f.F.swap.injective (e.trans (map_zero _).symm)

end BMSZ.Howe.CenterIndex
