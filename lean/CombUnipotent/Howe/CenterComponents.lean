import CombUnipotent.Howe.CenterReflect

/-!
# Isometries of the original presentation

Transport centrality and the determinant argument through the
matrix chart. On an even orthogonal row, any isometry detected
by an anti-invariant element accounts for the second component.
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
open BMSZ.Howe.JointTest
variable {D : LocalData} {M : Models} {s : Kind} {z : Orbit.Signs} {f : RealForm D M s z}
  (u : AtGroup f)

open BMSZ.AC

def mappedCenter (x : Subalgebra.center ℂ f.R) :
    Subalgebra.center ℂ (Symbols.algebra f.base.space) :=
  ⟨complexChart u.realization x.val,Subalgebra.mem_center_iff.mpr fun y ↦ by
    obtain ⟨b,rfl⟩ := (complexChart u.realization).surjective y
    rw [← map_mul,← map_mul,Subalgebra.mem_center_iff.mp x.prop]⟩

theorem twist_fixed (g : f.base.space.isometryGroup) (x : Subalgebra.center ℂ f.R) :
    chartTwist u.realization g x.val = x.val ↔
      AC.Isometry.twist g (mappedCenter u x).val = (mappedCenter u x).val :=
  (complexChart u.realization).symm_apply_eq

theorem chart_oriented (g : f.base.space.isometryGroup) (h : orientation g = 1)
    (x : Subalgebra.center ℂ f.R) : chartTwist u.realization g x.val = x.val :=
  (twist_fixed u g x).mpr (even_center g (fun _ ↦ h) _)

theorem chart_by_reflection (g : f.base.space.isometryGroup)
    (hw : chartTwist u.realization g f.F.w.val ≠ f.F.w.val)
    (x : Subalgebra.center ℂ f.R)
    (hx : chartTwist u.realization g x.val = x.val) :
    x.val ∈ realInvariants u.realization := by
  have hs : orientation g = -1 :=
    (orientation_sign g).resolve_left (fun h ↦ hw (chart_oriented u g h _))
  exact (realInvariants_mem u.realization _).mpr
    (generated_center hs (mappedCenter u x) ((twist_fixed u _ x).mp hx))

theorem chart_inactive (h : f.base.space.ε = 1 →
    Odd (finrank ℂ f.base.V) ∨ finrank ℂ f.base.V = 0)
    (x : Subalgebra.center ℂ f.R) :
    x.val ∈ realInvariants u.realization := by
  apply (realInvariants_mem u.realization _).mpr
  intro g
  by_cases he : f.base.space.ε = 1
  · rcases h he with ho|hz
    · exact odd_center ho (mappedCenter u x) g
    exact empty_center hz (mappedCenter u x) g
  exact even_center g (fun e ↦ (he e).elim) (mappedCenter u x)

end BMSZ.Howe.CenterIndex
