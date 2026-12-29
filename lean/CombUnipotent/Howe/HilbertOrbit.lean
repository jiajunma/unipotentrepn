import CombUnipotent.Howe.PrescribedDual
import CombUnipotent.Howe.CompactJetDirections

/-!
# Extending a representation to a prescribed Hilbert completion

Bound each translation in the given norm before extending it.
Multiplication and uniqueness are tested on the dense image.
-/

noncomputable section
namespace BMSZ.Howe.HilbertOrbit
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Analysis.OpenCell.Closure Filter Topology RallisRange.SourceNorms
open scoped Classical InnerProductSpace ComplexConjugate

variable {G E Q : Type} [Group G]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

def Extends (π : G →* (E →L[ℂ] E)) (j : E →L[ℂ] Q) (U : G →* (Q →L[ℂ] Q)) : Prop :=
  ∀ g x, U g (j x) = j (π g x)

variable {π : G →* (E →L[ℂ] E)} {j : E →L[ℂ] Q} {U V : G →* (Q →L[ℂ] Q)}
  (hd : DenseRange j) (hu : Extends π j U)

include hd hu

theorem Extends.unique (hv : Extends π j V) : U = V := by
  ext g y
  exact hd.induction_on y (isClosed_eq (U g).continuous (V g).continuous)
    (fun x ↦ (hu g x).trans (hv g x).symm)

theorem Extends.bound (g : G) {C : ℝ} (h : ∀ x, ‖j (π g x)‖ ≤ C * ‖j x‖) (z : Q) :
    ‖U g z‖ ≤ C * ‖z‖ := by
  refine hd.induction_on z (isClosed_le (U g).continuous.norm
    (continuous_const.mul continuous_id.norm)) ?_
  intro x
  rw [hu g x]
  exact h x

theorem Extends.inner (g : G) (h : ∀ x, ‖j (π g x)‖ = ‖j x‖) (y z : Q) :
    ⟪U g y,U g z⟫_ℂ = ⟪y,z⟫_ℂ := by
  have hm (x : Q) : ‖U g x‖ = ‖x‖ := by
    refine hd.induction_on x (isClosed_eq (U g).continuous.norm continuous_id.norm) ?_
    intro w
    rw [hu g w,h]
  let f : Q →ₗᵢ[ℂ] Q := ⟨(U g).toLinearMap,hm⟩
  exact f.inner_map_map y z

omit hu in
theorem exists_extension [CompleteSpace Q]
    (hb : ∀ g, ∃ C : ℝ, ∀ x, ‖j (π g x)‖ ≤ C * ‖j x‖) :
    ∃! U : G →* (Q →L[ℂ] Q), Extends π j U := by
  let T (g : G) := (j.comp (π g)).toLinearMap.extendOfNorm j.toLinearMap
  have he (g : G) (x : E) : T g (j x) = j (π g x) :=
    LinearMap.extendOfNorm_eq (e := j.toLinearMap) (f := (j.comp (π g)).toLinearMap)
      hd (hb g) x
  have h₁ : T 1 = 1 := by
    ext z
    refine hd.induction_on z (isClosed_eq (T 1).continuous (1 : Q →L[ℂ] Q).continuous) ?_
    intro x
    rw [he,map_one]
    rfl
  have h₂ (g k : G) : T (g*k) = T g * T k := by
    ext z
    refine hd.induction_on z (isClosed_eq (T (g*k)).continuous (T g * T k).continuous) ?_
    intro x
    change T (g*k) (j x) = T g (T k (j x))
    rw [he,he,he,map_mul]
    rfl
  let V : G →* (Q →L[ℂ] Q) := ⟨⟨T,h₁⟩,h₂⟩
  exact ⟨V,he,fun _ h ↦ Extends.unique hd h (show Extends π j V from he)⟩

end BMSZ.Howe.HilbertOrbit
