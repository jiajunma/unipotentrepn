import CombUnipotent.Analysis.OpenCellClosureModel
import CombUnipotent.Analysis.StarExactComparison
import CombUnipotent.Analysis.OpenCellInductionQuotient
import CombUnipotent.Analysis.QuotientDualGenerated

/-! # Descent from the full space without a priori quotient regularity -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Closure
open scoped InnerProductSpace
open StarExact

variable {H D A X Y E F : Type*} [Group H]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
  [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  {π : H → D →L[ℂ] D} {σ : H → A →L[ℂ] A} {ρ : H → X →L[ℂ] X}
  {B : Pairing D A} {T : Pairing E F} {M : Pairing X Y}
  {l : E →L[ℂ] X} {r : F →L[ℂ] Y} {L : E →L[ℂ] A} {R : F →L[ℂ] D}

/-- Adjointness is tested only against open-cell sections. -/
def Invariant (M : Pairing X Y) (r : F →L[ℂ] Y)
    (ρ : H → X →L[ℂ] X) (τ : H → F →L[ℂ] F) : Prop :=
  ∀ g x y, M (ρ g x) (r y) = M x (r (τ g⁻¹ y))

namespace Invariant
variable {τ : H → F →L[ℂ] F}
  (h : Invariant M r ρ τ) (t : Tests T M l.toLinearMap r.toLinearMap)
include h t

omit [IsUniformAddGroup X] [IsTopologicalAddGroup Y] in
theorem carries (g : H) : Carries M M (ρ g).toLinearMap := by
  intro x hx
  apply (mem_radical _ _).mpr
  exact t.left _ fun y ↦ (h g x y).trans ((mem_radical M x).mp hx _)

def action (g : H) : Star M →L[ℂ] Star M :=
  ⟨(h.carries t g).map,(h.carries t g).continuous (ρ g).continuous⟩

omit [IsUniformAddGroup X] [IsTopologicalAddGroup Y] in
theorem action_mk (g x) : h.action t g (M.ker.mkQ x) = M.ker.mkQ (ρ g x) := rfl

omit [IsUniformAddGroup X] [IsTopologicalAddGroup Y] in
theorem weak {V : Set (ℝ → H)} (hρ : WeakOn ρ V) : ∀ p ∈ V,
    ∀ u (f : Star M →L[ℂ] ℂ), ContDiff ℝ 2 fun z ↦ f (h.action t (p z) u) := by
  intro p hp u f
  obtain ⟨x,rfl⟩ := M.ker.mkQ_surjective u
  let q : X →L[ℂ] Star M := ⟨M.ker.mkQ,M.ker.continuous_mkQ⟩
  exact hρ p hp x (f.comp q)

omit [IsUniformAddGroup X] [IsTopologicalAddGroup Y] in
theorem orbit {K : Type*} [TopologicalSpace K] {i : K → H}
    (hρ : ∀ x, Continuous fun k ↦ ρ (i k) x) (u) :
    Continuous fun k ↦ h.action t (i k) u := by
  obtain ⟨x,rfl⟩ := M.ker.mkQ_surjective u
  exact M.ker.continuous_mkQ.comp (hρ x)

omit [IsUniformAddGroup X] [IsTopologicalAddGroup Y] in
theorem identity {g : H} (hg : ∀ x, ρ g x = x) (u) : h.action t g u = u := by
  obtain ⟨x,rfl⟩ := M.ker.mkQ_surjective u
  rw [action_mk,hg]

end Invariant

end Closure
end BMSZ.Analysis.OpenCell
