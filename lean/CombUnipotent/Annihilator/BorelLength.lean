import CombUnipotent.Annihilator.FiniteExtension

/-! # From Verma modules to locally finite Borel actions -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D}
variable {X : Type} [AddCommGroup X] [Module ℂ X] [Module D.U X] [tower : IsScalarTower ℂ D.U X]

namespace Flag.Roots
variable (R : B.Roots)

/-- Enlarge the finite length submodule until it contains the
whole prescribed Borel-stable space. Only intersections with
that space are used to choose a maximal element. -/
theorem enclose_finite (ho : CentreOrbits R) (W : Submodule ℂ X)
    (hf : FiniteDimensional ℂ W) (hs : B.BorelStable (differentiated D.U X) W) :
    ∃ U : Submodule D.U X, W ≤ U.restrictScalars ℂ ∧ IsFiniteLength D.U U := by
  let g (U : Submodule D.U X) := (U.restrictScalars ℂ).comap W.subtype
  let S := {L | ∃ U : Submodule D.U X, IsFiniteLength D.U U ∧ g U = L}
  have hn : S.Nonempty := ⟨g ⊥,⊥,.of_subsingleton,rfl⟩
  obtain ⟨_,⟨U,hU,rfl⟩,hu⟩ :=
    (set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian ℂ W)) S hn
  refine ⟨U,?_,hU⟩
  by_contra h
  obtain ⟨μ,x,hx,hne,hk⟩ := R.highest_modulo U W hs hf h
  obtain ⟨V,hUV,hVx,hV⟩ := R.extend_finite ho U hU μ x hk
  refine hu (g V) ⟨V,hV,rfl⟩ (lt_of_le_not_ge (fun _ hy ↦ hUV hy) ?_)
  intro hl
  exact hne (hl (show (⟨x,hx⟩ : W) ∈ g V from hVx))

theorem finite_length (ho : CentreOrbits R) (h : B.Rep (differentiated D.U X)) :
    IsFiniteLength D.U X := by
  obtain ⟨s,hgen⟩ := h.1
  obtain ⟨W,hw,hx,hs⟩ := Flag.finite_borel h.2 s
  obtain ⟨U,hWU,hU⟩ := R.enclose_finite (X := X) (tower := tower) ho W hw hs
  have ht : U = ⊤ := by
    have hle : (⊤ : Submodule ℂ (differentiated D.U X).V) ≤ U.restrictScalars ℂ := by
      rw [← hgen]
      apply Submodule.span_le.mpr
      rintro _ ⟨a,v,hv,rfl⟩
      exact U.smul_mem a (hWU (hx v hv))
    exact top_unique fun _ _ ↦ hle Submodule.mem_top
  rw [ht] at hU
  exact Submodule.topEquiv.isFiniteLength hU

end Flag.Roots
end BMSZ.Counting.Continuation.AV
