import CombUnipotent.Cartans.RealFrameQSource

/-! # All character families transport to the common set of source letters -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open RealMatrix Standard Regular
open CartanB.Langlands.Chamber (Plane)
variable {t s r n : ℕ} {T K L B G : Type} [Group L]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {M : Model T K L t s r} {e : B ⊕ G ≃ Axis T K} {o : I t s r ≃ Fin n}

namespace Marked
variable {m : ℕ} {J : Type} (j : J ≃ G) (σ : SignedPerm G) (p : I t s r ≃ Fin m)

def reindex (x : Marked C M e o) : Marked C M (order e j) p :=
  make x.place p (x.read * change e σ) (by rw [change_colors]; exact x.good)

theorem read_reindex (x : Marked C M e o) :
    (x.reindex j σ p).read = x.read * change e σ := read_make _ _ _ _

theorem reindex_onto :
    Function.Surjective (reindex (C := C) (M := M) (e := e) (o := o) j σ p) := by
  intro y
  let v := y.read * (change e σ)⁻¹
  have hv : v * change e σ = y.read := inv_mul_cancel_right _ _
  have hg : Good (colors e v) := by
    rw [← change_colors e j σ v,hv]
    exact y.good
  let x := make (M := M) y.place o v hg
  refine ⟨x,?_⟩
  have hm : x.read * change e σ = y.read := (congrArg (· * change e σ)
    (read_make (M := M) y.place o v hg)).trans hv
  refine Eq.trans ?_ y.full
  exact congrArg (Marked.mk y.group y.place) (Param.ext (congrArg (chart M.a M.b) hm))

end Marked

end BMSZ.Counting.CartanQ.Langlands
