import CombUnipotent.Analysis.NativeRallisReductiveVolume
import CombUnipotent.Analysis.NativeAdmissible
import CombUnipotent.Howe.FixedBound

/-! # Real reductive groups and their finite-length smooth representations -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep QuotientDual StarExact.Decay
open Symplectic.RadialGrowth Compact MeasureTheory Filter Topology
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R]
  {c : Frame V n} {M : Model G R c} {K : Subgroup G}

/-- Cartan data at a compact subgroup. The length is measured on the
symmetric space and compact axes lift to the specified subgroup. -/
structure Geometry (M : Model G R c) (K : Subgroup G) where
  radius : Length G
  fixed : ∀ k : K, radius.l k.val = 0
  lifts : ∀ i, c.compact i = true → ∀ t, M.chart.d i t ∈ K
  speed : ∀ i, ∃ L : ℝ, ∀ t, radius.l (M.chart.d i t) ≤ L * |t|

/-- The Harish-Chandra module uses all basis directions. The complex
coefficient of a covector is its value on the trace-dual axis. -/
def Model.paths (M : Model G R c) : Paths V G (Fin n) where
  line := M.chart.d
  coeff f i := f (c.axisDual i).val

variable {E H : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
  [IsTopologicalAddGroup H]

/-- The ambient Fréchet hypotheses are imposed on the two spaces
at each use. Smoothness is tested on all one-parameter subgroups. -/
structure CW (d : Geometry M K) (π : G →* (E →L[ℂ] E)) : Prop where
  strong : ∀ x, Continuous fun g ↦ π g x
  smooth : ∀ p : ℝ → G, Direction p → ∀ x (L : E →L[ℂ] ℂ),
    ContDiff ℝ ∞ (fun t ↦ L (π (p t) x))
  growth : Uniform d.radius.cost π
  length : ∃ D : Differential M.paths π, HarishChandra.FiniteLength (π := π) K.subtype D

structure PairedCW (d : Geometry M K) (π : G →* (E →L[ℂ] E)) (σ : G →* (H →L[ℂ] H))
    (B : Pairing E H) : Prop where
  left : CW d π
  right : CW d σ
  pairing : QuotientDual.Paired (⇑π) (⇑σ) B

variable {d : Geometry M K} {π : G →* (E →L[ℂ] E)}

theorem CW.weak_on {U : Type} [AddCommGroup U] [Module ℂ U] [UniformSpace U]
    [IsUniformAddGroup U] {ρ : G →* (U →L[ℂ] U)} (a : CW d ρ) :
    Closure.WeakOn (⇑ρ) {p | Direction p} :=
  fun p hp x L ↦ (a.smooth p hp x L).of_le (by simp)

theorem CW.controlled (a : CW d π) (p : Seminorm ℂ E) (hp : Continuous p) :
    ∃ t : BMSZ.Howe.Scale.Controlled π, p ≤ t.p := by
  obtain ⟨m,q,hq,h⟩ := a.growth p hp
  exact BMSZ.Howe.Scale.envelope (w := fun g ↦ d.radius.cost g ^ m) (b := fun g ↦ d.radius.cost g ^ m)
    (fun g ↦ pow_pos (d.radius.pos _) _) (fun g ↦ pow_pos (d.radius.pos _) _)
    (d.radius.continuous_cost.pow m)
    (fun g h ↦ by rw [← mul_pow]; exact pow_le_pow_left₀ (d.radius.pos _).le (d.radius.mul _ _) _)
    p q hq h

theorem CW.axis_generators [PolynormableSpace ℂ E] [T2Space E] [FirstCountableTopology E]
    (hc : @CompleteSpace E (IsTopologicalAddGroup.rightUniformSpace _)) (a : CW d π) :
    ∃ D : Fin n → E →L[ℂ] E, ∀ i, Generates π (M.chart.d i) (D i) := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  exact Classical.axiomOfChoice fun i ↦ generator (π := π) (M.chart.dir (axis i))
    (a.weak_on _ (M.chart.dir (axis i)))

end BMSZ.Analysis.OpenCell.Reductive
