import CombUnipotent.Cartans.RealFrameQOrientation

/-! # Reading the returning Weyl element and the original tensor identity -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open RealMatrix Standard Regular
open CartanB.Langlands.Chamber (Plane)
variable {t s r n : ℕ} {T K L B G : Type} [Group L]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {M : Model T K L t s r} {e : B ⊕ G ≃ Axis T K} {o : I t s r ≃ Fin n}

local instance : DecidableEq (Fin 0) := fun _ _ ↦ Classical.propDecidable _

namespace Marked
variable (x y : Marked C M e o) (u : CartanSp.Cross B G)
  {f : V ≃ₗ[ℂ] V} {g : H T × L}

open RealTorus (twice algebraic)

theorem tensor_rule {z : M.family e o} (hz : Cross u x.param z) (ν : B ⊕ G → ℤ) :
    ∃ β, differentialAt z ν - differentialAt x.param ν = twice β ∧
      ∀ h : x.group, z.family.atWeight ν (x.place.torus h) =
        x.character ν h * algebraic β (x.place.torus h) := by
  obtain ⟨β,hb,he⟩ := hz.2 ν
  exact ⟨β,hb,fun h ↦ congrArg (fun χ ↦ χ (x.place.torus h)) he⟩

theorem unique_return (h : y.read * block e u = realMap _ M.φ g * x.read) (hf : x.Via y u f) :
    Carries (x.place.through y.place f) (M.W.lines (move M.a g)) := by
  obtain ⟨z,hz,_⟩ := x.read_via y u hf
  have he := (M.transport e _ _ _ g).mpr h
  have he' := (M.transport e _ _ _ z).mpr ((x.via_iff y u hf.1 hz).mp hf)
  rw [M.W.injective (mul_right_cancel (he.symm.trans he'))]
  exact hz

theorem returned (h : x.read = 1) (hr : block e u = realMap _ M.φ g) :
    (∃ f, x.Via x u f ∧ f ∈ C.compactGroup) ∧
    ∀ f, x.Via x u f → Carries (x.place.through x.place f) (M.W.lines (move M.a g)) := by
  have he : x.read * block e u = realMap _ M.φ g * x.read := by
    rw [h,one_mul,mul_one,hr]
  obtain ⟨z,hz,hk,_⟩ := x.compact_via x u he
  exact ⟨⟨z,hz,hk⟩,fun _ hf ↦ x.unique_return x u he hf⟩

end Marked

end BMSZ.Counting.CartanQ.Langlands
