import CombUnipotent.Theory.GoodIntegralOscillatorCWAmbient
import CombUnipotent.Theory.WavefrontGermActions

/-! # The generated ambient actions and their actual Hausdorff subquotients -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}

abbrev Stable (A : Theory.Action R.G) (N : Submodule ℂ A.V) :=
  ∀ g x, x ∈ N → A.act g x ∈ N

def cut (A : Theory.Action R.G) (N : Submodule ℂ A.V) (e : Stable A N) :
    Theory.Action R.G :=
  WavefrontRow.Incidence.Germs.action (restricted (operators A) N e)

def out (A : Theory.Action R.G) (N : Submodule ℂ A.V)
    (c : IsClosed (N : Set A.V)) (e : Stable A N) : Theory.Action R.G :=
  WavefrontRow.Incidence.Germs.action (Globalization.quotient (operators A) N e)

/-- Start with the actual representations, then take closed subspaces
and Hausdorff quotients with their own topologies. -/
inductive Object (R : ClassicalGroup) : Theory.Action R.G → Prop
  | base (A : Theory.Action R.G) (h : ModuleOf R (operators A)) : Object R A
  | sub {A : Theory.Action R.G} (h : Object R A) (N : Submodule ℂ A.V)
      (c : IsClosed (N : Set A.V)) (e : Stable A N) : Object R (cut A N e)
  | quotient {A : Theory.Action R.G} (h : Object R A) (N : Submodule ℂ A.V)
      (c : IsClosed (N : Set A.V)) (e : Stable A N) : Object R (out A N c e)

def category (R : ClassicalGroup) : GoodCoinvariant.Category := ⟨R.G,{A | Object R A}⟩

theorem Object.frechet (h : Object R A) : CW.Frechet A.V := by
  induction h with
  | base A ha => exact ha.frechet
  | sub _ N c _ ih => exact ih.sub N c
  | @quotient A _ N c e ih =>
    let : UniformSpace A.V := IsTopologicalAddGroup.rightUniformSpace _
    have : IsUniformAddGroup A.V := isUniformAddGroup_of_addCommGroup
    obtain ⟨_,_,_,_⟩ := ih
    change CW.Frechet (A.V ⧸ N)
    exact ⟨inferInstance,first_quotient N,polynormable_quotient N,
      QuotientAddGroup.completeSpace_right A.V N.toAddSubgroup⟩

theorem Object.inverse (h : Object R A) (x : A.V) :
    Continuous fun k ↦ operators A (R.native.K.subtype k)⁻¹ x := by
  induction h with
  | base A ha => exact ha.inverse x
  | sub _ _ _ _ ih => exact (ih x.val).subtype_mk _
  | @quotient A _ N _ _ ih =>
    obtain ⟨y,rfl⟩ := N.mkQ_surjective x
    exact N.continuous_mkQ.comp (ih y)

theorem Object.compact (h : Object R A) (x : A.V) :
    Continuous fun k ↦ operators A (R.native.K.subtype k) x := by
  simpa only [Function.comp_def,map_inv,inv_inv] using (h.inverse x).comp continuous_inv

theorem Object.accepts (h : Object R A) :
    Accepts R.dk (fun k ↦ (R.native.K.subtype k)⁻¹) (operators A) {κ | Continuous κ} := by
  let : UniformSpace A.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup A.V := isUniformAddGroup_of_addCommGroup
  obtain ⟨_,_,_,_⟩ := h.frechet
  exact accepts_compact h.inverse

theorem Object.dual (h : Object R A) : SeparatingDual ℂ A.V := by
  have := h.frechet.poly
  exact separating

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
