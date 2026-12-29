import CombUnipotent.Symmetric.MarkedIrrepTwist

/-! # Reading and reconstructing irreducible action classes in group coordinates -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep

variable {G H : Type} [Group G] [Group H] [IsMulCommutative H] (e : H ≃* G)

def transport : (G →* ℂ) ≃ (H →* ℂ) where
  toFun χ := χ.comp e.toMonoidHom
  invFun χ := χ.comp e.symm.toMonoidHom
  left_inv χ := MonoidHom.ext fun g ↦ congrArg χ (e.apply_symm_apply g)
  right_inv χ := MonoidHom.ext fun g ↦ congrArg χ (e.symm_apply_apply g)

def coordinates : IrrepClasses G ≃ (H →* ℂ) :=
  letI := e.isMulCommutative.mp inferInstance
  (characterEquiv G).trans (transport e)

theorem coordinates_apply (P : FiniteIrrep G) (g : H) (v : P.V) :
    P.act (e g) v = coordinates e P.classOf g • v := by
  have := e.isMulCommutative.mp inferInstance
  exact P.character_apply (e g) v

theorem coordinates_at (P : FiniteIrrep G) (g : H) (z : ℂ) :
    coordinates e P.classOf g = z ↔ ∀ v, P.act (e g) v = z • v := by
  have := e.isMulCommutative.mp inferInstance
  exact P.character_at (e g) z

theorem coordinates_symm (χ : H →* ℂ) :
    (coordinates e).symm χ = (line (χ.comp e.symm.toMonoidHom)).classOf := rfl

theorem coordinates_twist (P Q : FiniteIrrep G) (χ : G →* ℂ) :
    Nonempty ((P.act.tprod (characterLine χ)).Equiv Q.act) ↔
      coordinates e Q.classOf = coordinates e P.classOf * χ.comp e.toMonoidHom := by
  have := e.isMulCommutative.mp inferInstance
  exact (P.class_twist χ Q).trans (transport e).injective.eq_iff.symm

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
