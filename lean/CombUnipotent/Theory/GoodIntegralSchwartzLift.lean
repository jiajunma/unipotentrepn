import CombUnipotent.Theory.GoodIntegralSchwartzCompact
import CombUnipotent.Theory.GoodIntegralSchwartzDerivative

/-! # Continuous lifting of scalar paths by the closed graph theorem -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Schwartz

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {r : G → ℝ} {f : G → ℂ} {d : ℝ → G}

set_option maxHeartbeats 600000 in
theorem Rapid.recover (h : Rapid r f) (hd : Direction d) (g : G) {t : ℝ} (ht : t ∈ Segment) :
    primitive t (path (h.first hd) hd g) = f (d t * g) - f g := by
  rw [primitive_apply]
  trans ∫ s in (0:ℝ)..t, Schwartz.first d f (d s * g)
  · apply intervalIntegral.integral_congr
    intro s hs
    have h₀ : s ∈ Segment := by
      obtain ⟨h₁,h₂⟩ := ht
      rcases Set.mem_uIcc.mp hs with hs | hs <;> constructor <;> linarith
    have e : clamp s = ⟨s,h₀⟩ := Set.projIcc_of_mem _ h₀
    simp only [e]
    rfl
  · have hc : Continuous (fun s ↦ Schwartz.first d f (d s * g)) :=
      (h.first hd).continuous.comp (hd.cont.mul continuous_const)
    have eu := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
      (fun s _ ↦ h.derivative_at hd g s) (hc.intervalIntegrable _ _)
    simpa only [hd.zero,one_mul] using eu

variable {L : Type} [AddCommGroup L] [Module ℂ L] [UniformSpace L] [IsUniformAddGroup L]
  {e : G → L →L[ℂ] ℂ}

/-- A realization of the full weighted test space. No action, orbit
continuity or derivative lift is part of the data. -/
structure Full (r : G → ℝ) (e : G → L →L[ℂ] ℂ) : Prop where
  locally_convex : PolynormableSpace ℂ L
  separates : ∀ x y : L, (∀ g, e g x = e g y) → x = y
  rapid : ∀ x, Rapid r (fun g ↦ e g x)
  realizes : ∀ f, Rapid r f → ∃ x, ∀ g, e g x = f g

variable [FirstCountableTopology L] [CompleteSpace L]

theorem Full.lifted (a : Full r e) (h : Rapid r f) (hd : Direction d) :
    ∃ T : Test →L[ℂ] L, ∀ H g, e g (T H) = H (path h hd g) := by
  let : PolynormableSpace ℂ L := a.locally_convex
  exact lift_tests e _ a.separates fun H ↦ a.realizes _ (h.pair hd H)

theorem Full.at_zero (a : Full r e) (h : Rapid r f) (hd : Direction d)
    {z : ℝ → L} (hz : ∀ s g, e g (z s) = f (d s * g)) : ContinuousAt z 0 := by
  obtain ⟨T,hT⟩ := a.lifted (h.first hd) hd
  have hv : Tendsto (fun t ↦ T (primitive t)) (𝓝 0) (𝓝 0) :=
    (T.continuous.tendsto' _ _ (map_zero T)).comp primitive_zero
  have he : Tendsto (fun t ↦ T (primitive t) + z 0) (𝓝 0) (𝓝 (z 0)) := by
    simpa only [zero_add] using hv.add (tendsto_const_nhds (x := z 0))
  apply he.congr'
  have hm : Segment ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hm] with t ht
  exact a.separates _ _ fun g ↦ by
    rw [map_add,hT,h.recover hd g ht,hz,hz,hd.zero,one_mul,sub_add_cancel]

theorem Full.continuous (a : Full r e) (h : Rapid r f) (hd : Direction d)
    {z : ℝ → L} (hz : ∀ s g, e g (z s) = f (d s * g)) : Continuous z := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hc := a.at_zero (h.shift (d t)) hd (z := fun s ↦ z (t+s))
    (fun s g ↦ by rw [hz,hd.add,mul_assoc])
  have h₀ := hc.comp_of_eq (continuous_id.sub (continuous_const (y := t))).continuousAt (sub_self t)
  simpa only [Function.comp_def,Pi.sub_apply,id_eq,add_sub_cancel] using h₀

end Schwartz

end BMSZ.Theory.GoodIntegral.Directional
