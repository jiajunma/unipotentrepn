import CombUnipotent.Cartans.RealFrameQPullback

/-! # The transporter criterion and real returns at a marked point -/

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

def Related : Prop := ∃ f, x.Via y u f

theorem read_via (h : x.Via y u f) :
    ∃! g : H T × L, Carries (x.place.through y.place f) (M.W.lines (move M.a g)) := by
  obtain ⟨z,hz,hu⟩ := M.W.read x.place y.place h.1
  obtain ⟨i,rfl⟩ := (move M.a (L := L)).surjective z
  exact ⟨i,hz,fun _ hj ↦ (move _).injective (hu _ hj)⟩

theorem compact_via (h : y.read * block e u = realMap _ M.φ g * x.read) :
    ∃ f, x.Via y u f ∧ f ∈ C.compactGroup ∧
      Carries (x.place.through y.place f) (M.W.lines (move M.a g)) := by
  obtain ⟨f,hf,hm,hc⟩ := M.W.compact x.place y.place (move M.a g)
  exact ⟨f,(x.via_iff y u hf hc).mpr h,hm,hc⟩

theorem related_iff : x.Related y u ↔ ∃ g, y.read * block e u = realMap _ M.φ g * x.read := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨g,hc,_⟩ := x.read_via y u hf
    exact ⟨g,(x.via_iff y u hf.1 hc).mp hf⟩
  · rintro ⟨g,hg⟩
    obtain ⟨f,hf,_⟩ := x.compact_via y u hg
    exact ⟨f,hf⟩

theorem criterion (h : x.read = 1) :
    x.Related x u ↔ block e u ∈ (realMap _ M.φ).range := by
  rw [related_iff,MonoidHom.mem_range]
  simp only [h,one_mul,mul_one,eq_comm]

theorem transitive (h : x.read = 1) (p : H T) (hp : y.read * block e u = pairMove _ p) :
    x.Related y u := by
  rw [related_iff]
  refine ⟨((reorder _).symm p,1),?_⟩
  rw [h,mul_one,hp,pairMove]
  change _ = Roots.blocks ((reorder _ ((reorder _).symm p)).val,M.φ 1)
  rw [MulEquiv.apply_symm_apply,map_one]

end Marked

end BMSZ.Counting.CartanQ.Langlands
