import CombUnipotent.Theory.SiegelRotationNeighborhood

/-! # Local smooth extensions from the compact homogeneous space -/

noncomputable section

namespace BMSZ.Theory.SiegelRotation
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator
open SiegelGraph
open SiegelBlock
open SiegelLength
open SiegelWitt

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} {S : ScalarSection u ψ L}
  {Q : Form ι b} {n : ℕ}

variable (E : SiegelWitt.Basis u Q)

open GoodIntegral.Directional Filter Topology ContDiff

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  (e : R.V ≃ₗ[ℝ] Y)

def Local (S : ScalarSection u ψ L) : Prop :=
  ∀ a v, ∃ f : (ι → ι → ℂ) → ℂ, ContDiffAt ℝ ∞ f (matrix (E.Z a)) ∧
    ∀ᶠ z in 𝓝 (matrix (E.Z a)), ∀ c, matrix (E.Z c) = z → S.compact v c = f z

variable (r : R.CoverData) (hn : Model.Normalized S n)
include r hn

theorem local_of_chart {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {w : W → R.native.K} (hc : Continuous (native e))
    (hw : Extension.Product {d | Direction d} w) (m : Extension.MatrixFrame (native e) w) :
    Local E S := by
  have hd : ∀ d : ℝ → R.native.K, Direction d → ContDiff ℝ ∞ (native e ∘ d) :=
    fun _ h ↦ line_regular hc h
  obtain ⟨j,_,hj,hk⟩ := m.retract hc hw.continuous hw.zero (word_regular hc hw)
  have hp := near E e r hc hk
  intro a v
  have hs := ((S.full _).mp (Set.mem_range_self v)).1
  rw [Extension.smooth_eq_ordinary hw m hc (fun _ e ↦ e) hd] at hs
  let A := affine E e ∘ shift (E.Z a)ᴴ
  have hA : ContDiff ℝ ∞ A := (smooth E e).comp (shift_smooth _)
  have h₀ : A (matrix (E.Z a)) = 1 := at_base E e a
  refine ⟨fun z ↦ S.compact v (a * w (j (A z))),?_,?_⟩
  · have hb : ContDiffAt ℝ ∞ j (A (matrix (E.Z a))) := by rw [h₀]; exact hj
    exact (hs a).contDiffAt.comp _ (hb.comp _ hA.contDiffAt)
  filter_upwards [(hA.continuous.tendsto' _ _ h₀).eventually hp] with z hz c he
  subst z
  let t := compact E ((E.real a).adjoint.mul (E.real c))
  have ht : native e t = A (matrix (E.Z c)) := lift_matrix E e _
  have h₁ : w (j (A (matrix (E.Z c)))) = t := by rw [← ht]; exact hz t ht
  rw [h₁]
  exact (evaluation E hn a c v).symm

set_option maxHeartbeats 950000 in
theorem local_smooth : Local E S := by
  let p := u.frame.native
  have hd := (F.d i).defining u.C₀ u.C₃ (F.phase i)
  obtain ⟨v,hv,⟨hv'⟩⟩ := p.forms.compact_chart p.space p.form p.splitCoordinates.image
    u.C₃.cont continuous_subtypeVal (hd.finite.preimage Subtype.val_injective.injOn)
    p.splitCoordinates.orthogonal
  have := FiniteDimensional.completeSpace ℝ ↥(p.forms.compactTangent p.space)
  exact local_of_chart E u.sum r hn (u.C₃.cont.comp continuous_subtypeVal) hv hv'

theorem regular (a : E.Actions S) (hr : Fintype.card ι = if b then 2*n else 2*n+1) :
    Regular (E.chart a hr) := by
  intro k v
  obtain ⟨f,hf,he⟩ := local_smooth E r hn k v
  exact ⟨f,hf.differentiableAt (by simp),he⟩

end BMSZ.Theory.SiegelRotation
