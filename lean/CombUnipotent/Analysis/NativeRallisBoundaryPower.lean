import CombUnipotent.Analysis.NativeRallisBoundarySections

/-! # The global support statement underlying the quaternionic comparison -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Boundary
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds
open Symplectic Symplectic.Two Module Heisenberg MeasureTheory Topology
open BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open QuotientDual BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal StarExact.Decay BMSZ.Orbit.MYD _root_.ILS
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded PolynomialImage Moment.Cycle Moment.Cycle.Stabilizer
open Moment.Cycle.Stabilizer.SquareRoot
open StarExact StarExact.IntegralTests Theory.GoodIntegral
open scoped Classical Fibres

attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient StarExact.full_smul StarExact.full_t2

variable {U : ClassicalGroup} {ys : DualPart} {u : U.CoverData} {Y : Sections U}

theorem of_reading {w : SYD.Cycle} (h : (Weak.actual u ys).has Y.τ w) :
    Supported u ys Y.τ := by
  obtain ⟨π,v,e,hv,_⟩ := h
  obtain ⟨L,f,m,hm,_⟩ := ranks u hv
  rw [e] at f
  exact ⟨L,f,m,hm⟩

/-- Support is global and does not depend on which good filtration
of the compact-finite vectors is used. -/
theorem every_filtration {w : SYD.Cycle} (h : (Weak.actual u ys).has Y.τ w)
    {F : Layers U.V Y.X} (g : Layers.Good (U.native.paths u.finite) U.native.K.subtype Y.τ F) :
    ∃ n, power F.Gr (Polarized.output U.space ys) n = ⊥ := by
  have : SeparatingDual ℂ Y.X := separating
  exact Supported.all u (of_reading (Y := Y) h) g

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Boundary
