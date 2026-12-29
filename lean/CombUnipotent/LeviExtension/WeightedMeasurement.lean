import CombUnipotent.LeviExtension.WeightedComparison
import CombUnipotent.Analysis.NativeRallisDenseMeasured

/-! # The scalar lower bound for measured triples -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen BMSZ.Orbit BMSZ.Orbit.SYD
open scoped Classical

open BMSZ.Orbit.MYD _root_.ILS BMSZ.Cayley.KS
open scoped Fibres

variable {s : Kind} {xs : DualPart} {q : Signs} {v : MarkedCycle}
variable {W : Type} [CommRing W] [LinearOrder W] [IsStrictOrderedRing W]
open _root_.ACResult

/-- The two measured triples need only satisfy their coefficientwise
bounds and one scalar lower estimate. The signed diagram formula
supplies the predicted total with the corrected determinant choices. -/
theorem weighted_measurement (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (a b : Signs × Bool → Three)
    (u : ∀ i ∈ tests s xs.sum, (a i).bounded (formula s xs q i.1 (SectionTen.source v i.2)) ∧
      (b i).bounded (secondMap s xs q i.1 (a i).integral))
    (w : SYD.Point → W) (hw : ∀ p, 0 < w p)
    (e : orbit_weight w (doubleFactor s • InducedWeak s xs q v) ≤
      orbit_weight w (∑ i : Cases s xs, MYD.forget (b i.val).integral)) :
    Total s xs q v b := by
  have he : orbit_weight w (doubleFactor s • InducedWeak s xs q v) ≤
      orbit_weight w (∑ i ∈ tests s xs.sum, MYD.forget (b i).integral) := by
    rw [← Finset.sum_attach]
    exact e
  exact weighted_weak_total h hv (fun i ↦ (a i).integral)
    (fun i ↦ MYD.forget (b i).integral)
    (fun i hi ↦ ⟨(u i hi).1.effective,(u i hi).1.le⟩)
    (fun i hi ↦ Finsupp.mapDomain_mono (f := forgetPoint) (u i hi).2.le) w hw he

end BMSZ.Theory.LeviExtension
