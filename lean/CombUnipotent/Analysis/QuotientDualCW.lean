import CombUnipotent.Analysis.QuotientDualBound

/-! # Casselman–Wallach data for an arbitrary left and right radical quotient -/

noncomputable section
namespace BMSZ.Analysis.QuotientDual
open Filter Topology MeasureTheory

variable {H V U W : Type*} [Group H] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W]
  {π : H → V →L[ℂ] V} {σ : H → U →L[ℂ] U} {ρ : H → W →L[ℂ] W}
  {B : Pairing V U} {C : Pairing V W}

variable [MeasurableSpace H]

/-- External ingredients for the canonical smooth pairing C of the left
representation and the right candidate. The smoothing assertions concern
only the canonical pairing. -/
structure CW (π : H → V →L[ℂ] V) (σ : H → U →L[ℂ] U)
    (ρ : H → W →L[ℂ] W) (C : Pairing V W)
    (μ : Measure H) (test : Set (H → ℂ)) : Prop where
  canonical : Paired π ρ C
  factor : OpenCell.Factorization μ test (fun g ↦ σ g)
  smooth : OpenCell.Smoothing μ test (fun g ↦ π g) C.flip
  inverse : OpenCell.Factorization μ test (fun g ↦ ρ g⁻¹)
  smooth_dual : OpenCell.Smoothing μ test (fun g ↦ ρ g) C
  closed : ClosedImages σ ρ

variable {μ : Measure H} {test : Set (H → ℂ)}
  [IsUniformAddGroup W] [ContinuousSMul ℂ W] [CompleteSpace W] [FirstCountableTopology W]
  [Module ℝ W] [IsScalarTower ℝ ℂ W] [LocallyConvexSpace ℝ W]
  {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [FirstCountableTopology F] [CompleteSpace F] [ContinuousSMul ℂ F]
  {D : Pairing E F} {L : H → E →L[ℂ] E}
  {a : H → (E ⧸ D.ker) →L[ℂ] (E ⧸ D.ker)}
  {r : H → (F ⧸ D.flip.ker) →L[ℂ] (F ⧸ D.flip.ker)}
  {J : Pairing (E ⧸ D.ker) W} {n : ℕ} {α : Type*} {t : H → Coord n}
  {c η : ℝ} {Ξ : Coord n → ℝ}

theorem CW.identify (X : CW a r ρ J μ test)
    (b : Paired a r (Pairing.reduce D)) :
    ∃ e : (F ⧸ D.flip.ker) ≃L[ℂ] W,
      (∀ x y, J x (e y) = Pairing.reduce D x y) ∧
      (∀ g y, e (r g y) = ρ g (e y)) ∧
      ∀ w, ∃! y, ∀ x, Pairing.reduce D x y = J x w := by
  have := first_quotient D.flip.ker
  exact b.identify X.canonical
    (QuotientAddGroup.completeSpace_right _ D.flip.ker.toAddSubgroup)
    (by rw [IsUniformAddGroup.rightUniformSpace_eq]; infer_instance)
    X.factor X.smooth X.inverse X.smooth_dual X.closed

theorem CW.bounded_iff (X : CW a r ρ J μ test) (b : Paired a r (Pairing.reduce D))
    (hl : ∀ g x, a g (D.ker.mkQ x) = D.ker.mkQ (L g x))
    (d : RadialPolynomial.Geometry t α) (hΞ : ∀ u, 0 < Ξ u) :
    Bounded d c η Ξ a J ↔ Nonempty (ReducedBound D L t c η Ξ) := by
  obtain ⟨e,he,_⟩ := X.identify b
  exact QuotientDual.bounded_iff d hΞ hl e he

theorem CW.greatest_iff (X : CW a r ρ J μ test) (b : Paired a r (Pairing.reduce D))
    (hl : ∀ g x, a g (D.ker.mkQ x) = D.ker.mkQ (L g x))
    (d : RadialPolynomial.Geometry t α) (hΞ : ∀ u, 0 < Ξ u) :
    IsGreatest {z : ℝ | Bounded d c z Ξ a J} η ↔
      IsGreatest {z : ℝ | Nonempty (ReducedBound D L t c z Ξ)} η := by
  simp_rw [X.bounded_iff b hl d hΞ]

end BMSZ.Analysis.QuotientDual
