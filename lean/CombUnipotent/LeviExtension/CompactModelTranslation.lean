import CombUnipotent.LeviExtension.CompactModelOrbit
import CombUnipotent.LeviExtension.CompactModelTensorChart
import CombUnipotent.Analysis.NativeAscending

/-! # Compact translation on the first tensor factor -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open Analysis Analysis.StarExact.Decay Analysis.SectionTen.HarishChandra
open scoped TensorProduct

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [AddCommGroup V] [Module ℂ V]

/-- Translation acts on the compact coefficient functions themselves. -/
def coefficientTranslation (k : K) : Module.End ℂ (compactCoefficients K ℂ) :=
  (vectorRight k).restrict (p := compactCoefficients K ℂ) (q := compactCoefficients K ℂ)
    (by
      rintro f ⟨hc,P,hP,h⟩
      refine ⟨hc.comp (continuous_id.mul continuous_const),P,hP,fun j ↦ ?_⟩
      change (fun x ↦ f (x*j*k)) ∈ P
      simpa only [mul_assoc] using h (j*k))

/-- The compact action does not operate on the fibre in these coordinates. -/
def tensorTranslation (V : Type) [AddCommGroup V] [Module ℂ V] (k : K) :
    Module.End ℂ (compactCoefficients K ℂ ⊗[ℂ] V) :=
  TensorProduct.map (coefficientTranslation k) LinearMap.id

theorem tensorTranslation_apply (k : K) (t : compactCoefficients K ℂ ⊗[ℂ] V) (l : K) :
    compactTensor K V (tensorTranslation V k t) l = compactTensor K V t (l*k) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,Pi.add_apply,hx,hy]
  | tmul f v => rfl

variable {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W]

omit [TopologicalSpace K] [IsTopologicalGroup K] in
/-- The given compact action restricted to the compact-finite vectors. -/
def compactPart (i : K →* G) (r : G →* (W →L[ℂ] W)) :
    K →* Module.End ℂ (finiteSpace i r) where
  toFun k := (r (i k)).toLinearMap.restrict (fun x h ↦ compact_stable k x h)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change r (i 1) x.val = x.val
    rw [map_one,map_one]
    rfl
  map_mul' k l := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change r (i (k*l)) x.val = r (i k) (r (i l) x.val)
    rw [map_mul,map_mul]
    rfl

end BMSZ.Theory.LeviExtension
