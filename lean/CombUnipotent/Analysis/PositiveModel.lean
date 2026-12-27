import CombUnipotent.Analysis.PositiveTest
import CombUnipotent.Analysis.Double

/-!
# The one-group oscillator estimates used in Lemmas 6.13, 6.16 and 7.10

Restrict the joint Cartan formula to one group. The right-hand Cartan tuple
is empty. Only the normal form is used, without a product estimate in both groups.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory

variable {G : Type*} {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {n d N l : ℕ} {s : Kind} {μ c m r : ℝ}

/-- The same compact family acts on both test vectors. -/
theorem normal (A : K → Model l →ₗ[ℝ] Model l)
    (hc : Continuous fun p : Model l × K ↦ A p.2 p.1) (u v : Model l)
    {t : G → Coord n} {f : G → ℂ}
    (hf : ∀ g, InModel A u v c r m (t g) (0 : Coord 0) (f g)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖f g‖ ≤ C * Real.exp (-(c / 2) * m * mass (t g)) := by
  obtain ⟨P,Q,_,_,h⟩ := oscillator_bound (n := n) (m := 0) A hc
  refine ⟨P u * Q v, by positivity, fun g ↦ ?_⟩
  obtain ⟨w,z,k,j,hw,hz,he⟩ := hf g
  have hb := h (t g) (0 : Coord 0) w hw z hz k j u v
  rw [joint_right_zero] at hb
  rw [he]
  exact hb.trans_eq (by ring)

variable [MeasurableSpace G] {dg : Measure G} (D : Data dg s n d N μ)

theorem Data.last_model (A : K → Model l →ₗ[ℝ] Model l)
    (hc : Continuous fun p : Model l × K ↦ A p.2 p.1) (u v : Model l)
    {f : G → ℂ} (hm : Measurable f)
    (hf : ∀ g, InModel A u v s.mult d (cut s d) (D.T.coord g) (0 : Coord 0) (f g)) :
    D.Last f :=
  ⟨hm,normal A hc u v hf⟩

/-- The first factor also contains the coefficient of the original input. -/
theorem Data.first_model (A : K → Model l →ₗ[ℝ] Model l)
    (hc : Continuous fun p : Model l × K ↦ A p.2 p.1) (u v : Model l)
    {f π ω : G → ℂ} (hm : Measurable f) (he : ∀ g, f g = π g * ω g)
    {B : ℝ} (hB : 0 ≤ B) (hp : ∀ g, ‖π g‖ ≤ B * D.U (D.T.coord g))
    (hw : ∀ g, InModel A u v s.mult d (N - cut s d) (D.T.coord g) (0 : Coord 0) (ω g)) :
    D.First f := by
  obtain ⟨C,hC,hω⟩ := normal A hc u v hw
  refine ⟨hm,C * B,mul_nonneg hC hB,fun g ↦ ?_⟩
  rw [he,norm_mul]
  exact (mul_le_mul (hp g) (hω g) (norm_nonneg _) ((norm_nonneg _).trans (hp g))).trans_eq
    (by ring)

end BMSZ.Analysis.Positive
