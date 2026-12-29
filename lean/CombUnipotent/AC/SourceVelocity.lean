import CombUnipotent.Howe.BalancedPolynomial
import CombUnipotent.AC.ComplexVelocity

/-! # The compact derivative in the source and the scalar on the chosen vacuum -/

noncomputable section

namespace BMSZ.AC
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.HarishChandra OrbitFibre
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)

namespace Model

theorem source_one (A : Q.k) :
    Z.omega (compactAxis A) 1 =
      -(LinearMap.trace ℂ _ (P.sourceAction Q Z.chart.dual A) / 2) • (1 : Pol ι) := by
  let T := Fock.lie (0 : Module.End ℂ W) A.val
  let D := P.sourceAction Q Z.chart.dual A
  have he (x : P.polarization Q) : T x = (D x).val := by
    ext v
    change Fock.lie (0 : Module.End ℂ W) A.val x v = _
    rw [lie_apply,LinearMap.comp_zero,sub_zero]
    rfl
  have hs : ∀ x ∈ P.polarization Q, T x ∈ P.polarization Q := by
    intro x hx
    rw [show T x = _ from he ⟨x,hx⟩]
    exact (D ⟨x,hx⟩).prop
  have hD : T.restrict hs = D := LinearMap.ext fun x ↦ Subtype.ext (he x)
  have hz (f) (hf : f ∈ P.polarization Q) : Z.oscillator.op f 1 = 0 := by
    rw [← Z.onto] at hf
    obtain ⟨x,rfl⟩ := hf
    simp [Z.oscillator.lower]
  have h := (Z.oscillator.ccr Z.chart.dual Z.onto).vacuum rfl
    (P.isCompl_polarization_creation Q Z.chart.dual)
    (fun f hf g hg ↦ (P.orthogonal_polarization Q Z.chart.dual _).mpr hg _ hf)
    (fun f hf g hg ↦ (P.orthogonal_creation Q Z.chart.dual _).mpr hg _ hf) hs hz
  rw [hD] at h
  exact h

theorem source_scalar (A : Q.k) :
    Z.omega (compactAxis A) 1 =
      ((((P.gradingSignature.1 : ℂ) - P.gradingSignature.2) *
        LinearMap.trace ℂ _ (Q.positiveAction A)) / 2) • (1 : Pol ι) := by
  rw [Z.source_one,P.trace_sourceAction]
  congr 1
  ring

variable (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)

include hv in
theorem source_velocity (hs : ClassicalCover s) (A : Q.k)
    (c : ℂ → G) (hc : c 0 = 1) (ht : ContinuousAt (fun z ↦ s.vacuum (c z)) 0)
    (hm : ∀ u : Coordinate V, HasDerivAt (fun z ↦ u (s.rep (c z)).toLinearMap) (u A.val) 0)
    (p : Pol ι) (L : Dual ℂ (Pol ι)) :
    HasDerivAt (fun z ↦ L (a (c z) p)) (L (Z.omega (compactAxis A) p)) 0 := by
  have h := (Z.sourceHC hs hv).complex_velocity hs A c hc ht hm p L
  rw [Z.sourceHC_lie hv hs] at h
  exact h

include hv in
theorem source_inverse (hs : ClassicalCover s) (A : Q.k)
    (c : ℂ → G) (hc : c 0 = 1) (ht : ContinuousAt (fun z ↦ s.vacuum (c z)) 0)
    (hm : ∀ u : Coordinate V, HasDerivAt (fun z ↦ u (s.rep (c z)).toLinearMap) (u A.val) 0)
    (p : Pol ι) (L : Dual ℂ (Pol ι)) :
    HasDerivAt (fun z ↦ L (a (c z)⁻¹ p)) (L (Z.omega (compactAxis (-A)) p)) 0 := by
  apply Z.source_velocity hv hs (-A) (fun z ↦ (c z)⁻¹) (by rw [hc,inv_one]) _ _ p L
  · have h (g) : s.vacuum g⁻¹ = (s.vacuum g)⁻¹ := by
      apply mul_left_cancel₀ (s.vacuum_ne g)
      rw [mul_inv_cancel₀ (s.vacuum_ne _),← map_mul,mul_inv_cancel,map_one]
    simp_rw [h]
    exact ht.inv₀ (s.vacuum_ne _)
  intro u
  have h := hm (u.comp (Q.bilAdjoint Q))
  have he : Q.bilAdjoint Q A.val = (-A).val := by
    simpa only [Submodule.coe_neg,neg_neg] using HC.inverse_velocity (-A)
  simp only [LinearMap.comp_apply,he] at h
  simp only [OrbitFibre.Regular.inv_rep]
  exact h

include hv in
theorem source_balance (hs : ClassicalCover s) (M : HC s X) (f : Pol ι →ₗ[ℂ] X →ₗ[ℂ] ℂ)
    (hk : ∀ g p x, f (a g p) (M.K g x) = f p x) (A : Q.k) (p : Pol ι) (x : X) :
    f (Z.omega (compactAxis A) p) x + f p (M.D (compactAxis A) x) = 0 := by
  rw [← Z.sourceHC_lie hv hs]
  exact (Z.sourceHC hs hv).compact_balance M hs f hk A p x

end Model

end BMSZ.AC
