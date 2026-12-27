import CombUnipotent.Theory.LocalRows
import CombUnipotent.CountingProof.InductionVariety

/-! # Classical inputs for the parabolic step, on the actual smooth action -/

noncomputable section
namespace BMSZ.Theory
open Orbit Counting ClassicalSpace
open Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.Polar.Lie

variable {S : Stage}

/-- A registered induction uses its actual isotropic space, an ambient
smooth representation and the orbit shapes and Harish-Chandra parameters
on its two Levi factors. Shapes are columns. Parameters are not doubled. -/
structure InductionFrame (S : Stage) where
  tests : OrbitFrame S
  X : Smooth S
  P : Submodule ℂ S.V
  iso : Isotropic S.space P
  linear : DualPart
  smaller : DualPart
  νb : List ℂ
  νg : List ℂ

namespace InductionFrame
variable (r : InductionFrame S)

/-- Center of normalized induction in the joined Harish-Chandra coordinates. -/
def CenterFormula : Prop :=
  Infinitesimal r.X.d S.center.incl (S.center.eval (r.νb ++ r.νg))

/-- Support at closed points of the actual associated graded module. -/
def variety (F : Layers S.V r.X.E) :=
  {T : Module.End ℂ S.V | point T ∈ Module.support (Poly S.V) F.Gr}

/-- The upper containment for parabolic induction. No computation of
the induced nilpotent orbit or of its orientation is included. -/
def SupportInduction : Prop :=
  ∃ F : Layers S.V r.X.E, Layers.Good r.tests.P S.native.K.subtype r.X.π F ∧
    r.variety F ⊆ inducedVariety S.space S.sig.kind r.P r.smaller r.linear

/-- On this registered model the cycle relation is defined on the
category with the indicated support. Its value is not specified. -/
def CycleDomain : Prop :=
  ∀ F : Layers S.V r.X.E, Layers.Good r.tests.P S.native.K.subtype r.X.π F →
    r.variety F ⊆ expectedVariety S.space S.rows S.sig.kind → ∃ v, S.cycles.has r.X.π v

theorem row_type (S : Stage) : RowType S.space S.sig.kind 0 := by
  have h := S.native.matched
  constructor <;> simp only [h.d,h.eps,pow_zero,mul_one]
  · cases e : S.sig.kind <;> norm_num [grading,e,oddFree]
  · cases e : S.sig.kind <;> norm_num [grading,sign,Analysis.Polar.Lie.diagonal,e,quaternionic]

theorem bounded (h : DualOrbit S.rows (root S.sig.kind))
    (hz : Form S.rows S.sig.kind S.signs)
    (ha : r.SupportInduction) (hc : r.CycleDomain)
    (hg : r.smaller = goodBV S.rows S.sig.kind)
    (hb : r.linear = bad S.rows S.sig.kind)
    (hd : Module.finrank ℂ r.P = nb S.rows S.sig.kind) :
    ∃ v, S.cycles.has r.X.π v := by
  have hf : Form S.rows S.sig.kind S.space.gradingSignature := by
    rw [S.native.matched.signature]
    exact hz
  obtain ⟨F,hF,hu⟩ := ha
  apply hc F hF
  rwa [hg,hb,induction_variety h (row_type S) hf r.iso hd] at hu

end InductionFrame
end BMSZ.Theory
