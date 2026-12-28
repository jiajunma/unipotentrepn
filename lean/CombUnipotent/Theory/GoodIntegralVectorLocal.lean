import CombUnipotent.Theory.GoodIntegralVectorCharacter
import CombUnipotent.Theory.GoodIntegralSchwartzNative

/-! # Realizing each scalar coordinate of a vector section in the average -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

open Analysis.OpenCell.Kernel Analysis.Positive
open scoped InnerProductSpace ContDiff
attribute [local instance] dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

namespace VectorGraph

attribute [local instance] uniform

variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E]
  {D : Set (ℝ → U.G)} {v : Schwartz.Tangent u → U.G}
  (hv : Extension.Product {d | Direction d} v)
  (c : Extension.MatrixFrame (NativeCoordinates.action u.second.e) v)
  (hd : CompactJet.Detects D)
  {ds : Measure u.frame.native.W.small} [ds.IsHaarMeasure]
  {θ : u.frame.native.W.small → ℂ}
  {I Y₀ : Type} [TopologicalSpace Y₀] [T2Space Y₀]
  {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
  [FiniteDimensional ℝ V₀] {pr : U.G → Y₀} {C : Bundle pr I V₀}
  (hpr : Continuous pr) (Q : Cosets C u.frame.native.W.small.subtype θ)
  (T : SmoothCharts C (NativeCoordinates.action u.second.e) (fun y t ↦ y * v t))
  (L : Schwartz.Space (size (NativeCoordinates.action u.second.e)))

variable (J : Schwartz.ScalarImage (NativeCoordinates.action u.second.e)
  u.frame.native.W.small.subtype ds θ (fun y t ↦ y * v t) L.e)

include hv c hd Q T in
omit [T2Space E] [T2Space Y₀] [FiniteDimensional ℝ V₀] in
theorem bundle (z : graph E D u.frame.native.W.small θ) (l : E →L[ℂ] ℂ) :
    C.Smooth (fun y ↦ l (z.val [] y)) := by
  refine ⟨fun x y hxy ↦ ?_,fun i ↦ ?_⟩
  · obtain ⟨s,rfl⟩ := (Q.quotient x y).mp hxy
    have hn := Q.normalized s⁻¹ y
    have hx := z.prop.1 s⁻¹ y
    rw [inv_inv] at hn hx
    have hl := congrArg l hx
    rw [map_smul,smul_eq_mul] at hl
    simp only [← hl]
    rw [← mul_assoc,mul_comm _ (θ s⁻¹),hn,one_mul]
  · exact regular hv c u.C₂.cont hd z [] l _ _ (Q.lift i) (T.lift i).fst

include hv c hd hpr Q T in
omit [T2Space E] in
theorem localizes {ρ : A.G → E →L[ℂ] E}
    (M : Induction.Model U.G U.G J.F (graph E D u.frame.native.W.small θ) 1 ρ)
    (he : ∀ y w, M.fib.ev y w = w.val [] y) (hj : M.value = J.value) : Localizes M := by
  have hp : IsProperMap u.frame.native.W.small.subtype :=
    u.frame.native.closed.isProperMap_subtypeVal
  intro z l K hK
  obtain ⟨f,hf⟩ := J.local_values (model_proper u) hp Q T hpr (bundle u hv c hd Q T z l) hK
  exact ⟨f,fun y hy ↦ by rw [hj,he]; exact hf y hy⟩

include Q in
omit [T2Space Y₀] [FiniteDimensional ℝ V₀] in
theorem scalar_values (ht : ScalarBound u θ) : ScalarValues θ J.value := by
  let : SecondCountableTopology u.frame.native.W.small :=
    inferInstanceAs (SecondCountableTopology (u.frame.native.W.small : Set U.G))
  have hp : IsProperMap u.frame.native.W.small.subtype :=
    u.frame.native.closed.isProperMap_subtypeVal
  exact fun f ↦ ⟨J.smooth L.full (model_proper u) hp ht.2 ht.1 f,
    fun s y ↦ averaged_character J.source Q s f y⟩

end VectorGraph
end Directional

end BMSZ.Theory.GoodIntegral
