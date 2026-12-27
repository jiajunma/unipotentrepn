import CombUnipotent.Analysis.OpenCellCompactViewMultiplier

/-! # Recovering the compact model from translated section values -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
variable {J K Ω : Type*} [Group J] [Group K] [TopologicalSpace J] [TopologicalSpace K]
  [TopologicalSpace Ω] [MeasurableSpace K]
  {P : Subgroup J} {p : J → Ω} {i : K →* J} {δ : J → ℝ≥0} {dk : Measure K}

namespace Shift
variable [MeasurableSpace J] (b : Shift P i dk)
  [IsTopologicalGroup J] [BorelSpace J] [SecondCountableTopology J]
  [BorelSpace K] (hi : Continuous i)
  {c : P →* ℂ} (hc : Continuous c)

variable [CompactSpace K] [IsFiniteMeasure dk]
  {G H : Type*} [Group G] [Group H] {a : G →* J} {d : H →* J}
  {F V : Type*}
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {l : F →L[ℂ] C(K,ℂ)} {r : V →L[ℂ] C(K,ℂ)}
  {f : F → H → ℂ} {π : J →* (F →L[ℂ] F)}
  (L : Values P i d l f)
  (hs : ∀ t : P, L.scalar t = c t) (hP : IsClosed (P : Set J))
  (hπ : ∀ g x t, L.value (π g x) t = L.value x (t*g))

def coefficients (l : F →L[ℂ] C(K,ℂ)) (r : V →L[ℂ] C(K,ℂ))
    (π : J →* (F →L[ℂ] F)) (a : G →* J) (g : G) : Pairing F V :=
  (((Cutoff.form dk).comp (l.comp (π (a g))).toLinearMap).flip.comp r.toLinearMap).flip

def view (hi : Continuous i) (hc : Continuous c) (L : Values P i d l f)
    (hs : ∀ t : P, L.scalar t = c t) (hP : IsClosed (P : Set J))
    (hπ : ∀ g x t, L.value (π g x) t = L.value x (t*g))
    (a : G →* J) (r : V →L[ℂ] C(K,ℂ)) :
    View dk (coefficients (dk := dk) l r π a) where
  action g := b.action (a g)
  ρ g k := c (b.factor (a g) k)
  int g := b.integrable hi hc hP (a g)
  left := l
  dual := r
  formula g x y := by
    change pairing dk (l (π (a g) x)) (r y) =
      pairing dk (fun k ↦ c (b.factor (a g) k) * l x ((b.action (a g)).move k)) (r y)
    congr 1
    funext k
    rw [← L.compact,hπ,← b.factorization (a g) k,L.left _ (b.factor (a g) k).prop,
      L.compact,hs]

end Shift

end Compact
end BMSZ.Analysis.OpenCell
