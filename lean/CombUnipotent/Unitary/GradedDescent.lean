import CombUnipotent.Unitary.GradedEdge

/-! # The ordinary-tensor compact moment and the contragredient sign -/

noncomputable section

namespace BMSZ.TypeA.Induction.Graded
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {T : Module.End ℂ V} {N : Module.End ℂ W} {F E : SYD} {xs : DualPart}

variable {C : Sides V} {D : Sides W} {A : W →ₗ[ℂ] V} {B : V →ₗ[ℂ] W}

variable [FiniteDimensional ℂ W]
namespace Edge
variable (h : Edge C D A B) (k : Label C (A.comp B) F)
  (hd : finrank ℂ (range (A.comp B)) = finrank ℂ W)

include h k hd

theorem descend : Label D (B.comp A) F.tail := by
  have he (i : ℕ) : powers F.tail i = ranks D (B.comp A) i := by
    rw [← powers_succ,k.powers,h.ranks_step hd]
  refine ⟨h.odd_right,?_,funext he⟩
  intro i
  rw [← h.odd_right.total,← he,powers_total]
  rfl

theorem transpose_source :
    Label D.dual (B.comp A).dualMap (oppose F.tail) := (h.descend k hd).dual

theorem input_signature : sig F.tail = signature D := (h.descend k hd).sig

theorem forced {E : SYD} (he : Label D.dual (B.comp A).dualMap E)
    (hc : E.cols = cols F.tail) : E = oppose F.tail :=
  he.unique (h.transpose_source k hd) (hc.trans (oppose_cols _).symm) rfl

theorem corrected {E : SYD} (he : Label D.dual (B.comp A).dualMap (oppose E))
    (hc : E.cols = cols F.tail) : E = F.tail := by
  have hx := h.forced k hd he ((oppose_cols _).trans hc)
  simpa using congrArg oppose hx

end Edge

end BMSZ.TypeA.Induction.Graded
