import CombUnipotent.Cartans.RealMatrixPacketCharacters

/-! # Recovering normalized Langlands parameters from a regular character -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable.Atom
open Module Representation
open scoped Classical ComplexConjugate Real

variable {L H : Type} [AddCommGroup L] [Group H]

/-- Choose one origin in the lattice coset. A reference imaginary
shift is fixed on this Cartan. The correction translates a parameter
to the reference shift before comparing characters. -/
structure Weights (L H : Type) [AddCommGroup L] [Group H] where
  E : Type
  [add : AddCommGroup E]
  W : Type
  [group : Group W]
  [action : MulAction W E]
  μ : E
  regular : ∀ w : W, w • μ = μ → w = 1
  reference : E
  differential : (H →* ℂ) → E → Prop
  unique : ∀ χ x y, differential χ x → differential χ y → x = y
  twist : W → L → H →* ℂ
  correction : W → H →* ℂ

attribute [instance] Weights.add Weights.group Weights.action

structure Parameter (D : Weights L H) where
  frame : D.W
  gamma : L → H →* ℂ
  translated (ν β : L) : gamma (ν + β) = gamma ν * D.twist frame β
  regular : D.differential (gamma 0 * D.correction frame) (frame • D.μ + D.reference)

namespace Parameter

variable {D : Weights L H}

def atOrigin (p : Parameter D) : H →* ℂ := p.gamma 0 * D.correction p.frame

theorem recover_frame {p q : Parameter D} (he : p.atOrigin = q.atOrigin) :
    p.frame = q.frame := by
  have hp : D.differential q.atOrigin (p.frame • D.μ + D.reference) := he ▸
    (show D.differential p.atOrigin _ from p.regular)
  have hm : p.frame • D.μ = q.frame • D.μ := add_right_cancel (D.unique _ _ _ hp q.regular)
  have h := D.regular (q.frame⁻¹ * p.frame) (by rw [mul_smul,hm,inv_smul_smul])
  exact inv_mul_eq_one.mp h |>.symm

theorem atOrigin_injective : Function.Injective (atOrigin (D := D)) := by
  rintro ⟨u,f,hf,hf'⟩ ⟨v,g,hg,hg'⟩ he
  have h := recover_frame he
  change u = v at h
  subst v
  have hz : f 0 = g 0 := by
    apply MonoidHom.ext
    intro x
    apply mul_right_cancel₀ (IsUnit.ne_zero ((Group.isUnit x).map (D.correction u)))
    exact DFunLike.congr_fun he x
  have hfg : f = g := by
    funext β
    exact (congrArg f (zero_add β).symm).trans ((hf 0 β).trans
      ((congrArg (· * D.twist u β) hz).trans ((hg 0 β).symm.trans (congrArg g (zero_add β)))))
  subst g
  rfl

end Parameter

end BMSZ.Counting.Cartans.OrbitTable.Atom
