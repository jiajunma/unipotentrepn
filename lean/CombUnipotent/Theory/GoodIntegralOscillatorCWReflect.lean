import CombUnipotent.Theory.GoodIntegralOscillatorCWClassical
import CombUnipotent.Analysis.StarGenerationTransfer
import CombUnipotent.Analysis.QuotientDualDescent

/-! # An injective intertwiner reflects inclusions of closed images -/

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
open SiegelResidual
variable (a : Object R A) (b : Object R B) (m : LiftMultiplicity R)
    (f : A.V →L[ℂ] B.V) (e : A.Intertwines B f) (hi : Function.Injective f)

include a b m e in
theorem finite_in_closure (y : B.V) (hy : FiniteOrbit R.native.K.subtype (operators B) y)
    (h : y ∈ closure (Set.range f)) : y ∈ Set.range f := by
  let M := f.range.topologicalClosure
  have hc : IsClosed (M : Set B.V) := f.range.isClosed_topologicalClosure
  have hs : Stable B M := Globalization.stable (t := operators A) (r := operators B) e
  let u : A.V →L[ℂ] M := f.codRestrict M fun x ↦ f.range.le_topologicalClosure ⟨x,rfl⟩
  have hu : A.Intertwines (cut B M hs) u := fun g x ↦ Subtype.ext (e g x)
  have hd : DenseRange u := by
    intro z
    apply closure_subtype.mpr
    refine closure_mono (s := Set.range f) ?_ z.prop
    rintro _ ⟨x,rfl⟩
    exact ⟨u x,⟨x,rfl⟩,rfl⟩
  have hv : FiniteOrbit R.native.K.subtype (operators (cut B M hs)) (⟨y,h⟩ : M) :=
    finiteOrbit_reflect (p := M.subtypeL) (r := operators B)
      (fun _ _ he ↦ Subtype.ext he) (fun _ _ ↦ rfl) hy
  obtain ⟨x,hx⟩ := finite_in_image a (b.sub M hc hs) m u hu hd _ hv
  exact ⟨x,congrArg Subtype.val hx⟩

def push (N : Submodule ℂ A.V) : Submodule ℂ B.V :=
  (N.map f.toLinearMap).topologicalClosure

variable {M N : Submodule ℂ A.V}

include e in
theorem push_sub (h : Subrepresentation (operators A) M) :
    Subrepresentation (operators B) (push f M) := by
  refine ⟨Submodule.isClosed_topologicalClosure _,fun g _ hx ↦ ?_⟩
  have ht : Set.MapsTo (B.act g) (M.map f.toLinearMap : Set B.V) (M.map f.toLinearMap) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,h.2 g x hx,e g x⟩
  exact ht.closure (operators B g).continuous hx

include a b m e hi in
theorem reflects (hM : Subrepresentation (operators A) M)
    (hN : Subrepresentation (operators A) N)
    (h : push f M ≤ push f N) : M ≤ N := by
  have := a.frechet.poly
  let U : Invariant (operators A) := ⟨M,hM⟩
  let V : Invariant (operators A) := ⟨N,hN⟩
  refine closed_span a.inverse R.native.separates a.accepts U V ?_
  intro x hx hfin
  let t := f.comp N.subtypeL
  have et : (cut A N hN.2).Intertwines B t := fun g z ↦ e g z.val
  have hy := FiniteOrbit.map (σ := operators A) (ρ := operators B) f e hfin
  have hh : f x ∈ closure (Set.range t) := by
    refine closure_mono (s := (N.map f.toLinearMap : Set B.V)) ?_
      (h ((M.map f.toLinearMap).le_topologicalClosure ⟨x,hx,rfl⟩))
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,rfl⟩
  obtain ⟨z,hz⟩ := finite_in_closure (a.sub N hN.1 hN.2) b m t et _ hy hh
  exact show x ∈ N from hi (show f z.val = f x from hz) ▸ z.prop

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
