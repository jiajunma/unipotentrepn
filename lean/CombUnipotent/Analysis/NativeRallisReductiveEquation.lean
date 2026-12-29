import CombUnipotent.Analysis.NativeRallisReductiveDerived
import CombUnipotent.Analysis.NativeRallisReductiveCentral
import CombUnipotent.Howe.TraceEquation

/-! # Finite equations on the representation and their leading symbols -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep QuotientDual StarExact.Decay
open Symplectic.RadialGrowth Compact MeasureTheory Filter Topology
open LinearMap Polynomial
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R]
  {c : Frame V n} {M : Model G R c} {K : Subgroup G} {d : Geometry M K}
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E] [FirstCountableTopology E] [CompleteSpace E]
  {π : G →* (E →L[ℂ] E)}
  [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace K]
  {D : Fin n → E →L[ℂ] E} [FiniteDimensional ℝ R]

def traceFunction (c : Frame V n) (m : ℕ) (ξ : Fin n → ℂ) : ℂ :=
  traceWords (fun i ↦ (c.axisDual i).val) ξ m 1

theorem CW.trace_central (a : CW d π) (hd : ∀ i, Generates π (M.chart.d i) (D i)) (m : ℕ) :
    ∃ p : ℂ[X], p.Monic ∧ 0 < p.natDegree ∧
      aeval (traces c (lieAction c D) m 1) p = 0 := by
  have := Moment.separating (X := E)
  let T := traces c (lieAction c D) m 1
  have hc : Continuous T := traces_continuous _ lie_continuous _ _
  have he (g : G) : Commute T (π g).toLinearMap :=
    traces_commute M g _ _ (covariance a.strong hd g) m
  obtain ⟨p,hp,hz⟩ := a.central_polynomial hc he
  refine ⟨p * X,hp.mul monic_X,?_,?_⟩
  · rw [natDegree_mul_X hp.ne_zero]
    exact Nat.succ_pos _
  change aeval T (p * X) = 0
  rw [map_mul,hz,zero_mul]

theorem CW.trace_equation (a : CW d π) (hd : ∀ i, Generates π (M.chart.d i) (D i))
    {m : ℕ} (hm : 0 < m) :
    ∃ r : ℕ, 0 < r ∧ Expansion (fun i ↦ (D i).toLinearMap) (m*r) 0
      ((traceFunction c m)^r) := by
  obtain ⟨p,hp,hr,hz⟩ := a.trace_central hd m
  refine ⟨p.natDegree,hr,?_⟩
  rw [← hz,show (fun i ↦ (D i).toLinearMap) = (fun i ↦ lieAction c D (c.a i)) from
    funext fun i ↦ (lie_axis i).symm]
  exact (trace_expansion (fun i ↦ (c.axisDual i).val)
    (fun i ↦ lieAction c D (c.a i)) m 1).monic hm hp

end BMSZ.Analysis.OpenCell.Reductive
