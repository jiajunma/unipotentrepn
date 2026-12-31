import CombUnipotent.Annihilator.DualCoroot
import CombUnipotent.Annihilator.InnerReflection
import CombUnipotent.Annihilator.RootImages
import CombUnipotent.Annihilator.RootSpanFixed

/-! # Finiteness on the full Cartan dual

Bound the coroot evaluations by a finite collection of signed evaluations.
The averaging argument on root tuples ensures that they detect Weyl
displacements even for weights with a nontrivial central restriction.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots

open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem dual_coroot (a b : R.positive) :
    ∃ c : R.positive, R.dualReflect a (R.coroot b.val) = R.coroot c.val ∨
      R.dualReflect a (R.coroot b.val) = -R.coroot c.val := by
  obtain ⟨_, _, w, _, _, _, hw⟩ := R.inner_reflection a
  exact R.dual_coroot_of_lift a b w hw

theorem weyl_coroot (w : R.weyl) (a : R.positive) :
    ∃ k : R.positive × Bool, ∀ μ : B.Weight,
      w.val μ (R.coroot a.val) =
        if k.2 then -μ (R.coroot k.1.val) else μ (R.coroot k.1.val) := by
  let p := fun u : B.Weight ≃ₗ[ℂ] B.Weight ↦
    ∀ b : R.positive, ∃ k : R.positive × Bool, ∀ μ : B.Weight,
      u μ (R.coroot b.val) =
        if k.2 then -μ (R.coroot k.1.val) else μ (R.coroot k.1.val)
  have base (α : R.positive) : p (R.reflect α) := by
    intro b
    obtain ⟨c, h|h⟩ := R.dual_coroot α b
    · exact ⟨(c,false), fun μ ↦ by rw [R.dual_eval, h]; rfl⟩
    · exact ⟨(c,true), fun μ ↦ by rw [R.dual_eval, h, map_neg]; rfl⟩
  have one : p 1 := fun b ↦ ⟨(b,false), fun _ ↦ rfl⟩
  have mul (u v : B.Weight ≃ₗ[ℂ] B.Weight) (hu : p u) (hv : p v) : p (u*v) := by
    intro b
    obtain ⟨⟨c, s⟩, hc⟩ := hu b
    obtain ⟨⟨d, t⟩, hd⟩ := hv c
    refine ⟨(d, s != t), fun μ ↦ ?_⟩
    change u (v μ) (R.coroot b.val) = _
    rw [hc]
    cases s <;> cases t <;> simp [hd]
  have both : p w.val ∧ p w.val⁻¹ := by
    refine Subgroup.closure_induction (motive := fun u _ ↦ p u ∧ p u⁻¹)
      ?_ ⟨one, by rw [inv_one]; exact one⟩ ?_ ?_ w.prop
    · rintro _ ⟨α, rfl⟩
      exact ⟨base α, base α⟩
    · intro u v _ _ hu hv
      rw [mul_inv_rev]
      exact ⟨mul _ _ hu.1 hv.1, mul _ _ hv.2 hu.2⟩
    · intro u _ hu
      rw [inv_inv]
      exact hu.symm
  exact both.1 a

theorem finite_weyl : Finite R.weyl := by
  haveI : Finite R.rootTuples := R.finite_rootTuples R.root_images
  choose k hk using R.weyl_coroot
  apply Finite.of_injective k
  intro u v e
  apply R.coroot_action_injective
  funext a μ
  change u.val μ (R.coroot a.val) = v.val μ (R.coroot a.val)
  rw [hk, hk, e]

end BMSZ.Counting.Continuation.AV.Flag.Roots
