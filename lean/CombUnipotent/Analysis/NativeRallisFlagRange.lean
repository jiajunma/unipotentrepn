import CombUnipotent.Analysis.NativeRallisFlagSmooth

/-! # Transporting the entire range of scalar sections -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup ClassicalGroup.Family Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

variable {R : ClassicalGroup}

namespace Move
variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  {l : E →L[ℂ] C(K,ℂ)} {P Q : Subgroup K}
  {φ : P → ℂ} {ψ : Q → ℂ} {Z : Set (ℝ → K)}

theorem shift_full (k : K) (h : FullScalar l Q ψ (Extension.smooth Z))
    (e : ∀ a b : K, k * a = b * k → (a ∈ P ↔ b ∈ Q) ∧
      ∀ ha hb, φ ⟨a,ha⟩ = ψ ⟨b,hb⟩) :
    FullScalar ((shift k).comp l) P φ (Extension.smooth Z) := by
  intro f
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨hs,he⟩ := (h (l x)).mp ⟨x,rfl⟩
    refine ⟨shift_smooth k hs,?_⟩
    intro a t
    let b := k * a.val * k⁻¹
    have hb : k * a.val = b * k := (inv_mul_cancel_right _ _).symm
    obtain ⟨hi,hj⟩ := e _ _ hb
    change l x (k * (a.val*t)) = φ a * l x (k*t)
    rw [← mul_assoc,hb,mul_assoc]
    exact (he ⟨b,hi.mp a.prop⟩ (k*t)).trans (congrArg (· * l x (k*t)) (hj _ _).symm)
  · rintro ⟨hs,he⟩
    have eq : shift k⁻¹ f ∈ Set.range l := by
      refine (h _).mpr ⟨shift_smooth _ hs,?_⟩
      intro b t
      let a := k⁻¹ * b.val * k
      have ha : k * a = b.val * k := by unfold a; group
      obtain ⟨hi,hj⟩ := e _ _ ha
      rw [shift_apply,shift_apply,show k⁻¹ * (b.val * t) = a * (k⁻¹ * t) by unfold a; group]
      exact (he ⟨a,hi.mpr b.prop⟩ (k⁻¹*t)).trans (congrArg (· * f (k⁻¹*t)) (hj _ _))
    obtain ⟨x,hx⟩ := eq
    exact ⟨x,shift_injective k⁻¹ (by
      change shift k⁻¹ (shift k (l x)) = shift k⁻¹ f
      rwa [undo])⟩

end Move

end BMSZ.Theory.SiegelSeed
