import CombUnipotent.Analysis.ThetaHomAction
import CombUnipotent.Analysis.ThetaDetect

/-! # Low compact Laplacian eigenvectors are detected by a common finite kernel -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra

open Module MeasureTheory OpenCell.Compact Filter Topology BMSZ.Analysis.Positive QuotientDual

variable {I K X : Type} [Group K] [TopologicalSpace K] [AddCommGroup X] [Module ℂ X]
  {line : I → ℝ → K} {r : K →* Module.End ℂ X} {Q : Form X} {b : I → Module.End ℂ X}

def Controlled (line : I → ℝ → K) (f : K → ℂ) (c : ℝ) : Prop :=
  ∀ i k t, ‖f (k * line i t) - f k‖ ≤ c * ‖t‖

/-- A local coordinate condition on the compact group alone. -/
def SmallWords (line : I → ℝ → K) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 (1:K), ∀ f : K → ℂ, ∀ c : ℝ, 0 ≤ c →
    Controlled line f c → ∀ k ∈ U, ‖f k - f 1‖ ≤ c*ε

omit [TopologicalSpace K] in
theorem InvariantEnergy.bound (h : InvariantEnergy r Q) (x : X) (k : K) :
    ‖Q x (r k x)‖ ≤ (Q x x).re := by
  have he := h.norm_bound x (r k x)
  rw [h.unitary,← sq] at he
  exact le_of_sq_le_sq he (h.sign x).1

variable [Fintype I]

theorem InvariantEnergy.control (h : InvariantEnergy r Q) (hp : ∀ i, Direction (line i))
    (hd : ∀ i, velocity r (line i) (b i)) {R : ℝ} (hr : 0 ≤ R)
    {z : ℂ} {x : X} (hx : laplace b x = z • x) (hz : z.re ≤ R) :
    Controlled line (fun k ↦ Q x (r k x)) ((R+1)*(Q x x).re) := by
  intro i k t
  have e := (hd i).full (hp i) x (Q x) k
  have hm (g : K) : ‖Q x (r g (b i x))‖ ≤ (R+1)*(Q x x).re := by
    have hb : (Q (b i x) (b i x)).re ≤ R * (Q x x).re := by
      have he := h.sum hp hd hx
      refine (Finset.single_le_sum (f := fun j ↦ (Q (b j x) (b j x)).re)
        (fun j _ ↦ (h.sign _).1) (Finset.mem_univ i)).trans ?_
      rw [he]
      exact mul_le_mul_of_nonneg_right hz (h.sign _).1
    have h₀ := (h.sign x).1
    have H := h.norm_bound x (r g (b i x))
    rw [h.unitary] at H
    apply le_of_sq_le_sq _ (by positivity)
    exact H.trans ((mul_le_mul_of_nonneg_left hb h₀).trans (by
      nlinarith [mul_nonneg (sq_nonneg (Q x x).re)
        (show 0 ≤ (R+1)^2-R by nlinarith [sq_nonneg R])]))
  have he := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s _ ↦ (e s).differentiableAt) (fun s _ ↦ (e s).deriv ▸ hm (k*line i s))
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ 0) (Set.mem_univ t)
  simpa only [(hp i).zero,mul_one,sub_zero] using he

theorem common_kernel [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] (dk : Measure K) [IsFiniteMeasure dk]
    [dk.IsMulRightInvariant] [dk.IsOpenPosMeasure] (hp : ∀ i, Direction (line i))
    (hs : SmallWords line) {R : ℝ} (hr : 0 ≤ R) :
    ∃ κ : K → ℂ, Continuous κ ∧ FiniteKernel κ ∧
    ∀ {X : Type} [AddCommGroup X] [Module ℂ X] (r : K →* Module.End ℂ X)
      (b : I → Module.End ℂ X), weakContinuous r → (∀ i, velocity r (line i) (b i)) →
        ∀ z : ℂ, (laplace b).HasEigenvalue z → z.re ≤ R →
          ∃ (x : X) (L : Dual ℂ X), (∫ k, κ k * L (r k x) ∂dk) ≠ 0 := by
  have ht : 0 < R+1 := by positivity
  obtain ⟨U,hu,hU⟩ := hs (1/2/(R+1)) (by positivity)
  obtain ⟨κ,hc,hf,hκ⟩ := compact_detect dk hu
  refine ⟨κ,hc,hf,?_⟩
  intro X _ _ r b hg hd z hz hR
  obtain ⟨x,hx,hn⟩ := hz.exists_hasEigenvector
  obtain ⟨Q,h,hq⟩ := energy_exists dk hg hn
  refine ⟨x,Q x,hκ _ (hg x _) _ hq (h.bound x) ?_⟩
  intro k hk
  have hv := hU _ _ (mul_nonneg ht.le hq.le)
    (h.control hp hd hr (Module.End.mem_eigenspace_iff.mp hx) hR) k hk
  rw [map_one,one_apply_eq_self] at hv
  have e : (R+1)*(Q x x).re*(1/2/(R+1)) = (Q x x).re/2 := by
    field_simp
  rw [e] at hv
  have he := (Complex.re_le_norm (Q x x - Q x (r k x))).trans
    ((norm_sub_rev _ _).trans_le hv)
  rw [Complex.sub_re] at he
  linarith

end BMSZ.Analysis.SectionTen.HarishChandra
