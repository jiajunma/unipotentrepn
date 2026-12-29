import CombUnipotent.Howe.BalancedAxes

/-! # A complex derivative on an arbitrary lifted compact path -/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit Analysis.SectionTen.HarishChandra
open Filter Topology

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q}

set_option maxHeartbeats 600000 in
/-- A continuous choice of sheet at one determines a differentiable
square root of the matrix polynomial there. -/
theorem SheetCoefficient.differentiable {f : G → ℂ} (hf : SheetCoefficient s f)
    (hs : ClassicalCover s) {c : ℂ → G} (hc : c 0 = 1)
    (hv : ContinuousAt (fun z ↦ s.vacuum (c z)) 0)
    (hm : ∀ u : Coordinate V, DifferentiableAt ℂ (fun z ↦ u (s.rep (c z)).toLinearMap) 0) :
    DifferentiableAt ℂ (fun z ↦ f (c z)) 0 := by
  have h (p : Poly V) :
      DifferentiableAt ℂ (fun z ↦ ev (s.rep (c z)).toLinearMap p) 0 := by
    induction p using MvPolynomial.induction_on with
    | C x =>
      simp only [ev,MvPolynomial.eval_C]
      exact differentiableAt_const _
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p u hp =>
      simp only [map_mul,ev,MvPolynomial.eval_X]
      exact hp.mul (hm u)
  have ht : DifferentiableAt ℂ (fun z ↦ s.vacuum (c z)) 0 := by
    obtain ⟨p,hp⟩ := hs.square
    have h₂ : DifferentiableAt ℂ (fun z ↦ s.vacuum (c z) ^ 2) 0 := by
      simpa only [hp] using h p
    have he : (fun z ↦ s.vacuum (c z)) =ᶠ[𝓝 0]
        fun z ↦ Complex.sqrt (s.vacuum (c z) ^ 2) := by
      have h₀ : 0 < (s.vacuum (c 0)).re := by simp [hc]
      filter_upwards [hv.re.eventually (lt_mem_nhds h₀)] with z hz
      exact (Complex.sq_cpow_two_inv hz).symm
    have hd := HasDerivAt.scomp (h := fun z : ℂ ↦ s.vacuum (c z) ^ 2) (0 : ℂ)
      (Complex.hasDerivAt_sqrt (z := s.vacuum (c 0) ^ 2) (by simp [hc])) h₂.hasDerivAt
    exact hd.differentiableAt.congr_of_eventuallyEq he
  obtain ⟨p,q,he⟩ := hf
  have hd : DifferentiableAt ℂ (fun z ↦ (ev (s.rep (c z)).toLinearMap p +
      s.vacuum (c z) * ev (s.rep (c z)).toLinearMap q) / s.vacuum (c z)) 0 :=
    ((h p).add (ht.mul (h q))).div ht (s.vacuum_ne (c 0))
  simpa only [← he,mul_div_cancel_left₀ _ (s.vacuum_ne _)] using hd

/-- The comparison along the real line fixes the derivative of the
complex differentiable coefficient. -/
theorem HC.complex_velocity (M : HC s X) (hs : ClassicalCover s)
    (A : Q.k) (c : ℂ → G) (hc : c 0 = 1) (hv : ContinuousAt (fun z ↦ s.vacuum (c z)) 0)
    (hm : ∀ u : Coordinate V, HasDerivAt (fun z ↦ u (s.rep (c z)).toLinearMap) (u A.val) 0)
    (x : X) (L : Dual ℂ X) :
    HasDerivAt (fun t : ℂ ↦ L (M.K (c t) x)) (L (M.D ⟨A.val,(Q.mem_k.mp A.prop).1⟩ x)) 0 := by
  have h := ((M.reg.coefficient x L).differentiable hs hc hv
    (fun u ↦ (hm u).differentiableAt)).hasDerivAt
  have hr := M.velocity_along hs A c hc hv hm x L
  have h' : HasDerivAt (fun z : ℝ ↦ L (M.K (c z) x))
      (deriv (fun z : ℂ ↦ L (M.K (c z) x)) 0) 0 :=
    HasDerivAt.comp_ofReal (e := fun z ↦ L (M.K (c z) x))
    (by simpa only [Complex.ofReal_zero] using h)
  exact h'.unique hr ▸ h

end BMSZ.AC
