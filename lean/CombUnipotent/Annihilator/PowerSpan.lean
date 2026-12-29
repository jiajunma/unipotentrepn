import CombUnipotent.Annihilator.Powers

/-! # Passing from an additive group of directions to its complex span -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Powers
open Module
open scoped Classical

variable {E : Type} [AddCommGroup E] [Module ℂ E] (G : AddSubgroup (Dual ℂ E))
    (V : Submodule ℂ (E → ℂ)) (d : ℕ)

/-- All scalar multiples of an additive direction may be used. The base
point is allowed to move at each step of the span induction. -/
theorem move {β : Dual ℂ E} (h : β ∈ Submodule.span ℂ (G : Set (Dual ℂ E))) :
    ∀ a : ℂ, ∀ x : Dual ℂ E, (∀ q ∈ G, (⇑(x+q) : E → ℂ)^d ∈ V) →
      ∀ q ∈ G, (⇑(x + a • β + q) : E → ℂ)^d ∈ V := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    intro a x hx q hq
    rw [add_right_comm]
    change (⇑(x+q) + a • ⇑y : E → ℂ)^d ∈ V
    refine line V ?_ a
    intro n
    have he := hx _ (G.add_mem hq (G.nsmul_mem hy n))
    rw [← add_assoc] at he
    exact he
  | zero => intro a x hx q hq; simpa using hx q hq
  | add b c _ _ hb hc =>
    intro a x hx q hq
    rw [smul_add,← add_assoc]
    exact hc a _ (hb a x hx) q hq
  | smul c b _ hb =>
    intro a x hx
    rw [smul_smul]
    exact hb _ x hx

theorem span_le (h : ∀ β ∈ G, (⇑β : E → ℂ)^d ∈ V) :
    space (Submodule.span ℂ (G : Set (Dual ℂ E))) d ≤ V := by
  apply Submodule.span_le.mpr
  rintro _ ⟨μ,hμ,rfl⟩
  simpa using move G V d hμ 1 0 (fun q hq ↦ by simpa using h q hq) 0 G.zero_mem

theorem affine (x : Dual ℂ E) (h : ∀ q ∈ G, (⇑(x+q) : E → ℂ)^d ∈ V) :
    space (Submodule.span ℂ (G : Set (Dual ℂ E))) d ≤ V := by
  apply span_le
  intro β hβ
  exact direction V (x := ⇑x) (y := ⇑β) fun n ↦ h _ (G.nsmul_mem hβ n)

end BMSZ.Counting.Continuation.AV.Powers
