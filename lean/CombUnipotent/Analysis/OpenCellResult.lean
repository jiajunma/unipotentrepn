import CombUnipotent.Analysis.OpenCellMeasure

/-!
# The open-cell quotient with integral data on pure tensors

The two forms are specified separately on pure tensors. The source formula
uses only the original matrix coefficient and the disintegration of the
induced pairing. The target formula uses the weak averages and integration
on the compact factor.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory MeasureTheory.Measure

variable {G X E F : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X]

/-- Input for one pair of pure tensors. The functions a,b majorize the two
sections after including the growth of the respective orbit vectors. -/
structure Pure (μ : Measure G) (ν : Measure X) (χ : G →* ℂ) (B : E → F → ℂ) where
  f : G → X → ℂ
  f' : G → X → ℂ
  u : G → E
  v : G → F
  inv : ∀ h g, B (u (h * g)) (v h) = B (u g) (v 1)
  sectionCoeff : G → ℂ
  cell : ∀ᵐ g ∂μ, sectionCoeff g = sectionPair χ f f' μ ν g
  left : X → E
  right : X → F
  hleft : WeakAverage μ B (scalar χ f) u left
  hright : WeakAverage μ (flip B) (scalar χ f') v right
  hm : AEStronglyMeasurable (paired χ f f' B u v) (ν.prod (μ.prod μ))
  e : G → ℝ
  e' : G → ℝ
  growth : ∀ g h, ‖B (u g) (v h)‖ ≤ e g * e' h
  a : G → ℝ
  b : G → ℝ
  ha : Integrable a μ
  hb : Integrable b μ
  bound : ∀ x g, ‖f g⁻¹ x‖ * e g ≤ a g
  bound' : ∀ x h, ‖f' h⁻¹ x‖ * e' h ≤ b h
  nonneg : ∀ g, 0 ≤ e g
  nonneg' : ∀ h, 0 ≤ e' h

variable {μ : Measure G} {ν : Measure X} {χ : G →* ℂ} {B : E → F → ℂ}

theorem Pure.majorant (d : Pure μ ν χ B) (hχ : ∀ g, χ g * χ g = 1) (x : X) (g h : G) :
    ‖paired χ d.f d.f' B d.u d.v (x,g,h)‖ ≤ d.a g * d.b h := by
  simp only [paired,scalar,norm_mul,norm_chi hχ,one_mul]
  calc
    _ ≤ ‖d.f g⁻¹ x‖ * (‖d.f' h⁻¹ x‖ * (d.e g * d.e' h)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (d.growth g h) (norm_nonneg _)) (norm_nonneg _)
    _ = ‖d.f g⁻¹ x‖ * d.e g * (‖d.f' h⁻¹ x‖ * d.e' h) := by ring
    _ ≤ _ := mul_le_mul (d.bound x g) (d.bound' x h) (mul_nonneg (norm_nonneg _) (d.nonneg' h))
      ((mul_nonneg (norm_nonneg _) (d.nonneg g)).trans (d.bound x g))

variable [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ] [IsFiniteMeasure ν]
  [IsMulLeftInvariant μ] [IsInvInvariant μ]

theorem Pure.integrals (d : Pure μ ν χ B) (hχ : ∀ g, χ g * χ g = 1) :
    Integrable (original χ d.f d.f' B d.u d.v) (μ.prod (ν.prod μ)) ∧
    Integrable (fun g ↦ B (d.u g) (d.v 1) * d.sectionCoeff g) μ ∧
    Integrable (fun x ↦ B (d.left x) (d.right x)) ν ∧
    (∫ g, B (d.u g) (d.v 1) * d.sectionCoeff g ∂μ) = ∫ x, B (d.left x) (d.right x) ∂ν :=
  weak_pairing_of_bound _ _ _ _ _ _ hχ d.inv d.hm d.ha d.hb (d.majorant hχ)
    d.hleft d.hright d.cell

variable {U V A D : Type*} [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
  [AddCommGroup D] [Module ℂ D] [TopologicalSpace D]
  {P : U →ₗ[ℂ] V →ₗ[ℂ] ℂ} {Q : A →ₗ[ℂ] D →ₗ[ℂ] ℂ}
  {L : U →L[ℂ] A} {R : V →L[ℂ] D}

/-- The topological quotient is obtained without assuming the pairing identity. -/
theorem open_cell_quotient {s : Set U} {t : Set V}
    (hs : Dense (Submodule.span ℂ s : Set U)) (ht : Dense (Submodule.span ℂ t : Set V))
    (hp : Continuous (fun p : U × V ↦ P p.1 p.2))
    (hq : Continuous (fun p : A × D ↦ Q p.1 p.2))
    (hχ : ∀ g, χ g * χ g = 1) (data : s → t → Pure μ ν χ B)
    (h₁ : ∀ i j, let d := data i j
                 P i.val j.val = ∫ g, B (d.u g) (d.v 1) * d.sectionCoeff g ∂μ)
    (h₂ : ∀ i j, let d := data i j
                 Q (L i.val) (R j.val) = ∫ x, B (d.left x) (d.right x) ∂ν)
    (hr : Function.Surjective R) (hn : ∀ a, (∀ d, Q a d = 0) → a = 0)
    (hl : Function.Surjective L) (ho : IsOpenMap L) :
    ∃ e : (U ⧸ P.ker) ≃L[ℂ] A, ∀ u, e (P.ker.mkQ u) = L u := by
  apply quotient_of_generators hs ht hp hq _ hr hn hl ho
  intro i hi j hj
  exact (h₁ ⟨i,hi⟩ ⟨j,hj⟩).trans (((data ⟨i,hi⟩ ⟨j,hj⟩).integrals hχ).2.2.2.trans
    (h₂ ⟨i,hi⟩ ⟨j,hj⟩).symm)

end BMSZ.Analysis.OpenCell
