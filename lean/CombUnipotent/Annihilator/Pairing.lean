import CombUnipotent.Annihilator.SpringerSpace
import CombUnipotent.JInduction.Passage

/-!
# Invariant pairings on subrepresentations of a finite group

An ambient intertwiner is useful for evaluating at a Verma family
outside the chosen span. The restriction is nonzero precisely when
the two actual subrepresentations admit a nonzero pairing.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV

open Module Flag.Roots
open scoped Classical

variable {G E F : Type} [Group G] [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F]
    {ρ : Representation ℂ G E} {τ : Representation ℂ G F}
    {U : Submodule ℂ E} {V : Submodule ℂ F}

/-- Detection by an invariant bilinear form. -/
def Detects (ρ : Representation ℂ G E) (τ : Representation ℂ G F)
    (U : Submodule ℂ E) (V : Submodule ℂ F) : Prop :=
  ∃ f : ρ.IntertwiningMap τ.dual, ∃ x ∈ U, ∃ y ∈ V, f x y ≠ 0

namespace Detects

theorem invariant (f : ρ.IntertwiningMap τ.dual) (g : G) (x : E) (y : F) :
    f (ρ g x) y = f x (τ g⁻¹ y) := by
  rw [f.isIntertwining ρ τ.dual g x]
  rfl

theorem mono (h : Detects ρ τ U V) {S : Submodule ℂ E} {T : Submodule ℂ F}
    (hs : U ≤ S) (ht : V ≤ T) : Detects ρ τ S T := by
  obtain ⟨f,x,hx,y,hy,he⟩ := h
  exact ⟨f,x,hs hx,y,ht hy,he⟩

variable (hu : Preserves ρ U) (hv : Preserves τ V)

/-- Inclusion of the invariant subspace. -/
def inclusion : (ρ.subrepresentation U hu).IntertwiningMap ρ :=
  ⟨U.subtype,fun _ ↦ rfl⟩

def restrict (f : ρ.IntertwiningMap τ.dual) :
    (ρ.subrepresentation U hu).IntertwiningMap (τ.subrepresentation V hv).dual where
  toLinearMap := ((Module.Dual.transpose (R := ℂ) V.subtype).comp f.toLinearMap).comp U.subtype
  isIntertwining' g := LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ invariant f g x.val y.val

theorem nonzero (h : Detects ρ τ U V) :
    ∃ f : (ρ.subrepresentation U hu).IntertwiningMap (τ.subrepresentation V hv).dual, f ≠ 0 := by
  obtain ⟨f,x,hx,y,hy,he⟩ := h
  refine ⟨restrict hu hv f,fun hz ↦ ?_⟩
  exact he (congrArg (fun r : (ρ.subrepresentation U hu).IntertwiningMap
    (τ.subrepresentation V hv).dual ↦ r ⟨x,hx⟩ ⟨y,hy⟩) hz)

end Detects

end BMSZ.Counting.Continuation.AV
