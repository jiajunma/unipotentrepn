import CombUnipotent.Annihilator.Pairing

/-! # Equivariant extension in both variables by Maschke's theorem -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV

open Module Flag.Roots
open scoped Classical

variable {G E F : Type} [Group G] [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F]
    {ρ : Representation ℂ G E} {τ : Representation ℂ G F}
    {U : Submodule ℂ E} {V : Submodule ℂ F}

namespace Detects

variable {P Q' : Type} [AddCommGroup P] [Module ℂ P]
    [AddCommGroup Q'] [Module ℂ Q']
    {σ : Representation ℂ G P} {π : Representation ℂ G Q'}

/-- Pull back a pairing along two genuine equivariant maps. -/
def pullback (a : ρ.IntertwiningMap σ) (b : τ.IntertwiningMap π)
    (f : σ.IntertwiningMap π.dual) : ρ.IntertwiningMap τ.dual where
  toLinearMap :=
    ((Module.Dual.transpose (R := ℂ) b.toLinearMap).comp f.toLinearMap).comp a.toLinearMap
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change f (a (ρ g x)) (b y) = f (a x) (b (τ g⁻¹ y))
    rw [a.isIntertwining ρ σ g x,b.isIntertwining τ π _ y,invariant]

variable (hu : Preserves ρ U) (hv : Preserves τ V)

/-- Invariant detection agrees with a nonzero homomorphism to the dual
of the actual subrepresentation. Finite dimensionality is not needed. -/
theorem iff_hom [Finite G] :
    Detects ρ τ U V ↔
      ∃ f : (ρ.subrepresentation U hu).IntertwiningMap (τ.subrepresentation V hv).dual, f ≠ 0 := by
  refine ⟨nonzero hu hv,?_⟩
  rintro ⟨f,hf⟩
  obtain ⟨a,ha⟩ := JInduction.retract (inclusion hu) (fun _ _ e ↦ Subtype.ext e)
  obtain ⟨b,hb⟩ := JInduction.retract (inclusion hv) (fun _ _ e ↦ Subtype.ext e)
  by_contra he
  apply hf
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  have hz : pullback a b f x.val y.val = 0 := by
    by_contra h
    exact he ⟨_,x.val,x.prop,y.val,y.prop,h⟩
  change f (a (inclusion hu x)) (b (inclusion hv y)) = 0 at hz
  rw [ha,hb] at hz
  exact hz

end Detects

end BMSZ.Counting.Continuation.AV
