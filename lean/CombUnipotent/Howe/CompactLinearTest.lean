import CombUnipotent.Howe.CompactLinearVelocity
import CombUnipotent.Howe.LieRealExtension
import CombUnipotent.Analysis.CartanLiePositive

/-!
# Real compact tests determine the derivative on the compact complex algebra

The two real components of a compact matrix are compact because the
Cartan involution preserves the real form. Test a scalar coefficient on
those two components before recombining them.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit ClassicalSpace.PolarOrbit.Infinitesimal
open Analysis.Polar.Lie Filter Topology

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {f : G → ℂ}

theorem compact_split (b : Q.k) :
    ∃ x y : real Q, Q.theta x.val = x.val ∧ Q.theta y.val = y.val ∧
      (⟨b.val,(Q.mem_k.mp b.prop).1⟩ : Q.g) =
        realInclusion Q x + Complex.I • realInclusion Q y := by
  obtain ⟨x,y,he⟩ := real_split (⟨b.val,(Q.mem_k.mp b.prop).1⟩ : Q.g)
  have e : b.val = x.val + Complex.I • y.val := congrArg Subtype.val he
  let t (z : real Q) : real Q := ⟨Q.theta z.val,theta_real z.prop⟩
  have ht : realMix Q (t x,t y) = realMix Q (x,y) := by
    apply Subtype.ext
    change Q.theta x.val + Complex.I • Q.theta y.val = x.val + Complex.I • y.val
    rw [← map_smul,← map_add,← e]
    exact (Q.mem_k.mp b.prop).2
  have hi := (realMix_bijective Q).1 ht
  exact ⟨x,y,congrArg (fun z : real Q × real Q ↦ z.1.val) hi,
    congrArg (fun z : real Q × real Q ↦ z.2.val) hi,he⟩

variable [FiniteDimensional ℂ V]

theorem MatrixDifferential.real_test (hs : ClassicalCover s) (hf : SheetCoefficient s f)
    {L : Coordinate V}
    (hl : ∀ (a : Module.End ℂ V) (c : ℂ → G), Curve s 0 a c →
      ContinuousAt (fun z ↦ s.vacuum (c z)) 0 → HasDerivAt (fun z ↦ f (c z)) (L a) 0)
    (b : Q.k) {p : ℝ → G} (hp : p 0 = 1) (hv : ContinuousAt (fun t ↦ s.vacuum (p t)) 0)
    (hu : ∀ u : Coordinate V,
      HasDerivAt (fun t ↦ u (s.rep (p t)).toLinearMap) (u b.val) 0) :
    HasDerivAt (fun t ↦ f (p t)) (L b.val) 0 := by
  obtain ⟨c,hc,hw⟩ := compact_curve hs b
  have h₀ : c ((0:ℝ):ℂ) = 1 := by rw [Complex.ofReal_zero,hc.origin]
  have h₁ : ContinuousAt (fun t : ℝ ↦ s.vacuum (c t)) 0 := by
    have h' : ContinuousAt (fun z ↦ s.vacuum (c z)) ((0:ℝ):ℂ) := by simpa only [Complex.ofReal_zero]
    exact h'.comp Complex.continuous_ofReal.continuousAt
  have h₂ (u : Coordinate V) : SameVelocity (fun t ↦ u (s.rep (c t)).toLinearMap)
      (fun t ↦ u (s.rep (p t)).toLinearMap) :=
    ⟨by simp only [h₀,hp],u b.val,
      HasDerivAt.comp_ofReal (e := fun z ↦ u (s.rep (c z)).toLinearMap)
        (by simpa only [Complex.ofReal_zero] using curve_entry hc u),hu u⟩
  obtain ⟨_,z,hk,hp'⟩ := hf.same_velocity hs (c := fun t ↦ c t) (d := p) h₀ hp h₁ hv h₂
  have h₃ : HasDerivAt (fun t : ℝ ↦ f (c t)) (L b.val) 0 :=
    HasDerivAt.comp_ofReal (e := fun z ↦ f (c z))
      (by simpa only [Complex.ofReal_zero] using hl _ _ hc hw)
  exact (hk.unique h₃) ▸ hp'

end BMSZ.AC
