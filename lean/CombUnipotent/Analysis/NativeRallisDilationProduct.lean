import CombUnipotent.Analysis.NativeRallisDilationScalar
import CombUnipotent.Analysis.NativeRallisDenseScalar

/-! # Finite products of scalar targets with concentrating sections -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open RootDensity Symplectic StarExact StarExact.Dilation QuotientDual
open Filter Topology MeasureTheory
open scoped Classical


attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv

variable {R : ClassicalGroup}
open StarExact.IntegralTests Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open OpenCell OpenCell.Compact Family Theory.GoodIntegral
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds

variable {X : Type} [AddCommGroup X] [Module ℂ X] [UniformSpace X]
  [IsUniformAddGroup X] [PolynormableSpace ℂ X] [CompleteSpace X]
    [FirstCountableTopology X] [T2Space X] {t : R.G → X →L[ℂ] X}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {J : Type} [Fintype J] {ψ : J → u.frame.native.large →* ℂ}
  {Y : J → Sections R} (B : ∀ j, ScalarSection u (ψ j) (Y j))
  {d : X →L[ℂ] (∀ j, (Y j).X)}

theorem onto_of_concentration
    (hc : ∀ x, Continuous fun g ↦ t g x)
    (ht : Moderate (RadialGrowth.weight R.native.coord) t)
    (he : ∀ g x, d (t g x) = Globalization.sumAction (fun j ↦ (Y j).τ) g (d x))
    (hf : ∀ y, FiniteOrbit R.native.K.subtype
      (Globalization.sumAction (fun j ↦ (Y j).τ)) y → y ∈ Set.range d)
    (hp : ∀ j, Concentrates (B j)) :
    Function.Surjective d := by
  let W := J → C(R.native.K,ℂ)
  let C₀ : (∀ j, (Y j).X) →L[ℂ] W :=
    ContinuousLinearMap.pi fun i ↦ (B i).compact.comp (ContinuousLinearMap.proj i)
  have hi : Function.Injective C₀ :=
    fun _ _ h ↦ funext fun i ↦ (B i).inj (congrFun h i)
  let r := Globalization.sumAction (fun j ↦ (Y j).τ)
  have hs (j : J) (v : (Y j).X) : Pi.single j v ∈ d.range := by
    let ι := ContinuousLinearMap.single ℂ (fun i ↦ (Y i).X) j
    let ι' := ContinuousLinearMap.single ℂ (fun _ : J ↦ C(R.native.K,ℂ)) j
    have hι (g : R.G) (w : (Y j).X) : ι ((Y j).τ g w) = r g (ι w) := by
      funext i
      change ι ((Y j).τ g w) i = (Y i).τ g (ι w i)
      simp only [ι,ContinuousLinearMap.single_apply]
      by_cases h : i = j
      · subst i
        simp
      simp [h]
    have hu (w : (Y j).X) : C₀ (ι w) = ι' ((B j).compact w) := by
      funext i
      change (B i).compact (ι w i) = ι' ((B j).compact w) i
      simp only [ι,ι',ContinuousLinearMap.single_apply]
      by_cases h : i = j
      · subst i
        simp
      simp [h]
    have hh (w : (Y j).X) (hw : FiniteOrbit R.native.K.subtype (Y j).τ w) :
        ∃ x, ∀ g, (C₀.comp d) (t g x) = ι' ((B j).compact ((Y j).τ g w)) := by
      obtain ⟨x,hx⟩ := hf _ (FiniteOrbit.map ι hι hw)
      refine ⟨x,fun g ↦ ?_⟩
      rw [ContinuousLinearMap.comp_apply,he,hx,← hu,hι]
    obtain ⟨x,hx⟩ := lift_scalar (B j) (hp j) hc ht hh v
    exact ⟨x,hi (hx.trans (hu v).symm)⟩
  intro y
  change y ∈ d.range
  rw [← Finset.univ_sum_single y]
  exact Submodule.sum_mem _ fun j _ ↦ hs j (y j)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
