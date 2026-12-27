import CombUnipotent.Analysis.PrincipalWittUnimodular

/-!
# The two concrete quaternionic groups at the wall of Proposition 7.4

All group, measure, root and spherical data in the radial assertion
are constructed here. Only the use of oscillators needs the additional
Schrödinger realization.
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open MeasureTheory MeasureTheory.Measure Real Plane QuaternionicBoundary
open scoped ENNReal

def dk (s : Form) : Measure (K s) := haarMeasure
  ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

instance (s : Form) : (dk s).IsHaarMeasure := by unfold dk; infer_instance
instance (s : Form) : IsProbabilityMeasure (dk s) where
  measure_univ := haarMeasure_self

abbrev Sp := Iso .symplectic
abbrev Ostar := Iso .orthogonal
abbrev sp : Data (B .symplectic) (K .symplectic) 3 := (matrices .symplectic).plane
abbrev orth : Data (B .orthogonal) (K .orthogonal) 1 := (matrices .orthogonal).plane

def ds : Measure Sp := haar
def dh : Measure Ostar := haar

instance : ds.IsHaarMeasure := by unfold ds; infer_instance
instance : dh.IsHaarMeasure := by unfold dh; infer_instance

def spCoord := sp.inner (dk .symplectic) ds
def orthCoord := orth.outer (dk .orthogonal) dh
def spHC := sp.middleHC (dk .symplectic) ds
def orthHC := orth.outsideHC (dk .orthogonal) dh

theorem top :
    (∫⁻ p, ENNReal.ofReal (profile (sp.radial p.1,orth.radial p.2)) ∂ds.prod dh) = ⊤ :=
  haar_top spCoord orthCoord (sp.scale_pos _ _) (orth.scale_pos _ _)
    (sp.inner_meas _ _) (orth.outer_meas _ _)

theorem diverges {V : Type*} [NormedAddCommGroup V] (F : Sp × Ostar → V)
    (hF : ∀ g y, ‖F (g,y)‖ = profile (sp.radial g,orth.radial y)) :
    ¬ Integrable F (ds.prod dh) :=
  Plane.diverges sp orth (dk .symplectic) (dk .orthogonal) ds dh F hF

theorem both_orders :
    (∀ t, Integrable (firstTerm orthCoord t) dh) ∧
    (∀ y, Integrable (fun g ↦ oppositeTerm spCoord orthCoord (g,y)) ds) ∧
    ¬ Integrable (outer spCoord orthCoord) ds ∧
    ¬ Integrable (oppositeLift spCoord orthCoord) dh :=
  Plane.both_orders sp orth (dk .symplectic) (dk .orthogonal) ds dh

theorem no_growth {η : ℝ} (he : -1 < η)
    {V : Coord 1 → ℝ} (hv : IsBounded 2 η (sp.xi (dk .symplectic)) V)
    {b : ℝ} (hb : 0 ≤ b) :
    ¬ ∀ g, firstLift orthCoord (sp.radial g) ≤ b * V (spCoord.coord g) :=
  QuaternionicBoundary.no_growth spCoord orthCoord (sp.scale_pos _ _) (orth.scale_pos _ _)
    (sp.inner_meas _ _) (orth.outer_meas _ _) spHC he hv hb

end BMSZ.Analysis.Principal.Model.QMat
