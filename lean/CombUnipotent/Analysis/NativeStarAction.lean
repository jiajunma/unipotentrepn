import CombUnipotent.Analysis.NativeUnit
import CombUnipotent.Analysis.StarCompactIso

/-! # The remaining block action on the star integral -/

noncomputable section
namespace BMSZ.Analysis.QuotientDual
open Symplectic StarExact

variable {G H R : Type*} [Group G] [Group H] [Group R]
  {U V W Z : Type*}
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
  {α : R →* (U →L[ℂ] U)} {β : R →* (V →L[ℂ] V)} {B : Pairing U V}
  {ρ : R →* (W →L[ℂ] W)} {σ : R →* (Z →L[ℂ] Z)} {C : Pairing W Z}

/-- The two block homomorphisms act on the given representation of
the ambient group. The second one preserves every coefficient in the
integral over the first. -/
def Paired.starTarget (b : Paired ρ σ C) (j : G →* R) (ι : H →* R)
    (hc : ∀ g k, Commute (j g) (ι k)) :
    Positive.Target H (fun g ↦ coefficients ρ C (j g)) where
  act := ρ.comp ι
  dual k := σ (ι k)
  covariant k g w z := by
    change C (ρ (j g) (ρ (ι k) w)) (σ (ι k) z) = C (ρ (j g) w) z
    rw [b.adjoint]
    have he : (ι k)⁻¹ * (j g * ι k) = j g := by rw [(hc g k).eq, inv_mul_cancel_left]
    exact congrArg (fun t ↦ C (t w) z) (show ρ (ι k)⁻¹ * (ρ (j g) * ρ (ι k)) = ρ (j g)
      by rw [← map_mul,← map_mul,he])

theorem PairedEquiv.exhausts (e : PairedEquiv α β B ρ σ C) :
    Exhausts e.left.toContinuousLinearMap B C where
  first _ h v := h v (e.right v) fun x ↦ (e.value x v).symm
  last _ h z := by
    obtain ⟨v,rfl⟩ := e.right.surjective z
    exact h v (e.right v) fun x ↦ (e.value x v).symm

end BMSZ.Analysis.QuotientDual
