import CombUnipotent.LeviExtension.CompactModelJet
import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzCompact

/-! # Lifting compactly supported tests to the weighted Schwartz space -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Induction.Packing
open WavefrontRow.Incidence.Germs.Column GoodIntegral.Directional
open BoundedContinuousFunction
open scoped Classical

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] {D : Set (ℝ → G)} {f : G → ℂ}

omit [T2Space G] in
theorem chart_jet_test (hf : f ∈ testFunctions G) {d : ℝ → G} (hd : Direction d) :
    (fun x ↦ deriv (fun t ↦ f (x*d t)) 0) ∈ testFunctions G := by
  refine ⟨compact_derivative hf.1 hd (chart_jet_value hf hd), ?_⟩
  intro n
  obtain ⟨g, hg, he⟩ := (hf.2 (n + 1)).2 d hd
  have h : (fun x ↦ deriv (fun t ↦ f (x*d t)) 0) = g :=
    funext fun x ↦ (he x).deriv
  rw [h]
  exact hg

/-- Right derivatives of a compactly supported test. -/
def chartWord (D : Set (ℝ → G)) (f : G → ℂ) : List D → G → ℂ
  | [] => f
  | d :: w => fun g ↦ deriv (fun t ↦ chartWord D f w (g * d.val t)) 0

omit [T2Space G] in
theorem chartWord_test (hd : ∀ d ∈ D, Direction d) (hf : f ∈ testFunctions G)
    (w : List D) : chartWord D f w ∈ testFunctions G := by
  induction w with
  | nil => exact hf
  | cons d w ih => exact chart_jet_test ih (hd _ d.prop)

theorem chartWord_jets {r : G → ℝ} (hr : Continuous r)
    (hd : ∀ d ∈ D, Direction d) (hf : (fun g ↦ f g⁻¹) ∈ testFunctions G) :
    ∃ x : Schwartz.jets r D, ∀ g, Schwartz.read r D g x = f g := by
  let u := chartWord D (fun g ↦ f g⁻¹)
  have ht (w : List D) : u w ∈ testFunctions G := chartWord_test hd hf w
  have hc (n : ℕ) : Continuous fun a ↦ (r a⁻¹ : ℂ)^n :=
    (Complex.continuous_ofReal.comp (hr.comp continuous_inv)).pow n
  choose z he using fun w n ↦ chart_weighted_test (ht w) (hc n)
  have h₀ (w : List D) (a) : z w 0 a = u w a := by rw [he,pow_zero,one_mul]
  apply chart_jet_read z
  · intro w n a
    rw [h₀,he]
  · intro w d a
    simp only [h₀]
    exact chart_jet_value (ht w) (hd _ d.prop) a
  · exact h₀ []

variable {W V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {B : G →* (W →L[ℝ] W)} {u : V → G}

/-- The compact test uses its own sheet of the cover. Passing to the
weighted realization does not impose invariance under the kernel. -/
theorem chart_test_rapid (hu : Extension.Product {d | Direction d} u)
    (c : Extension.MatrixFrame B u) (hp : IsProperMap (graph B)) (hf : f ∈ testFunctions G) :
    Schwartz.Rapid (size B) f := by
  have hb : Continuous B := hp.continuous.fst
  exact chart_rapid_of_jet hu c hb
    (chartWord_jets (size_continuous hp) (fun _ hd ↦ hd) (chart_inverse_test hu c hb hf))

end BMSZ.Theory.LeviExtension
