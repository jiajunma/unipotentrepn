import CombUnipotent.Theory.InductionFactors

/-! # Normalized induction in the ambient smooth category -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open _root_.ILS FinalTwist MeasureTheory
open Analysis.StarExact Analysis.QuotientDual Topology

variable {D : LocalData} {xs : DualPart} {s : Kind}
  {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}

/-- Normalized induction into the ambient smooth category, with a
single infinitesimal and geometric frame on the target. -/
structure AmbientInduction (D : LocalData) (C : Charts T)
    (h : DualOrbit xs (root s)) (z : Signs) (L : A.Linear) where
  bad : BadModel D h L
  linear : GLUnitary.Family L
  registered : linear ∈ D.linearFamilies L
  stage : Stage
  rows : stage.rows = xs
  pos : Position C stage s z
  block : pos.SmoothBlock
  ind : L.model.U × C.Residual xs s z → T.A
  cw : ∀ a, ind a ∈ T.cw s z
  normalized : ∀ a, FromLevi s linear a.1
    (T.rep s (reduced xs s z) a.2.val) (T.rep s z (ind a))

namespace AmbientInduction
variable (b : AmbientInduction D C h z L)

def Tested : Prop := ∀ a, b.pos.BoundedClass (b.block.reg _ (b.cw a))

variable (e : b.Tested)

include e in
theorem supported (a : L.model.U × C.Residual xs s z) :
    ∃ w : C.Unip xs s z →₀ ℕ,
      T.Factors s z (T.rep s z (b.ind a)) (Finsupp.mapDomain Subtype.val w) ∧
      C.ac xs s z (b.ind a) = w.sum (fun x n ↦ n • C.ac xs s z x.val) := by
  have H := b.block.factors (b.cw a) (e a)
  rwa [b.rows] at H

def multiplicity (e : b.Tested) (a : L.model.U × C.Residual xs s z) : C.Unip xs s z →₀ ℕ :=
  (b.supported e a).choose

theorem series (a : L.model.U × C.Residual xs s z) :
    T.Factors s z (T.rep s z (b.ind a)) (Finsupp.mapDomain Subtype.val (b.multiplicity e a)) :=
  (b.supported e a).choose_spec.1

theorem cycle (a : L.model.U × C.Residual xs s z) :
    C.ac xs s z (b.ind a) = (b.multiplicity e a).sum (fun x n ↦ n • C.ac xs s z x.val) :=
  (b.supported e a).choose_spec.2

def mixed [Fact (LocalData.CliffordOn D)] (r : ReductionIdentity b.bad z (b.multiplicity e)) : MixedModel D C h z L where
  bad := b.bad
  linear := b.linear
  registered := b.registered
  induction a := T.rep s z (b.ind a)
  normalized := b.normalized
  mult := b.multiplicity e
  series := b.series e
  comparison := r

end AmbientInduction

end BMSZ.Theory
