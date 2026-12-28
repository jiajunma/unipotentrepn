import CombUnipotent.Theory.GoodIntegralVectorMatrix

/-! # Fullness of the vector graph for the weakly smooth sections -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ContDiff

namespace Directional.VectorGraph

variable {H E : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E]
  {D : Set (ℝ → H)} {S : Subgroup H} {θ : S → ℂ}
  {V A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {B : H →* A} {u : V → H} {f : H → E}
  (hu : Extension.Product {d | Direction d} u)
  (c : Extension.MatrixFrame B u) (hc : Continuous B)

def Equivariant (S : Subgroup H) (θ : S → ℂ) (f : H → E) : Prop :=
  ∀ s y, θ s • f (S.subtype s⁻¹ * y) = f y

include hu c hc in
omit [T2Space E] in
theorem regular (hd : CompactJet.Detects D) (z : graph E D S θ) (w : List ↥D) :
    Regular B (z.val w) := by
  have := FiniteDimensional.completeSpace ℝ V
  intro l X _ _ x hx hm
  let q : C(H,ℂ) := ⟨_,l.continuous.comp (z.val w).continuous⟩
  have hf : q ∈ Extension.smooth D := order z w l
  rw [hd.2.2,Extension.smooth_eq_ordinary hu c hc (fun _ e ↦ e)
    (fun _ e ↦ line_regular hc e)] at hf
  obtain ⟨v,_,hv,he⟩ := c.retract hc hu.continuous hu.zero (word_regular hc hu)
  exact Extension.ordinary_in_matrix hv he (f := q) hf hx hm

include hu c hc in
omit [T2Space E] in
theorem full [CompleteSpace E] (hd : CompactJet.Detects D)
    (hf : Regular B f) (he : Equivariant S θ f) :
    ∃ z : graph E D S θ, ∀ y, z.val [] y = f y := by
  let M := {g : H → E // Regular B g}
  have derivatives (d : D) (g : M) : ∃ a : M, ∀ (l : E →L[ℂ] ℂ) y,
      HasDerivAt (fun t ↦ l (g.val (y*d.val t))) (l (a.val y)) 0 := by
    obtain ⟨a,ha,hg⟩ := g.prop.derivative hc (hd.2.1 _ d.prop)
    exact ⟨⟨a,ha⟩,hg⟩
  choose derive hn using derivatives
  let v (w : List ↥D) : M := w.foldr derive ⟨f,hf⟩
  let z : List ↥D → C(H,E) := fun w ↦ ⟨(v w).val,(v w).prop.continuous hu c hc⟩
  have hz : z ∈ graph E D S θ := ⟨he,fun w d ↦ hn d (v w)⟩
  exact ⟨⟨z,hz⟩,fun _ ↦ rfl⟩

include hu c hc in
omit [T2Space E] in
theorem full_iff [CompleteSpace E] (hd : CompactJet.Detects D) :
    (∃ z : graph E D S θ, ∀ y, z.val [] y = f y) ↔
      Regular B f ∧ Equivariant S θ f := by
  constructor
  · rintro ⟨z,hz⟩
    rw [← funext hz]
    exact ⟨regular hu c hc hd z [],z.prop.1⟩
  · exact fun h ↦ full hu c hc hd h.1 h.2

end Directional.VectorGraph

end BMSZ.Theory.GoodIntegral
