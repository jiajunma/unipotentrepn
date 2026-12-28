import CombUnipotent.Theory.GoodIntegralOscillatorChange

/-! # Density of compact finite vectors on the Hausdorff Rallis quotient -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.SectionTen.Moment
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

variable {S R : ClassicalGroup} {n : ℕ} {Ω : Oscillator (R.G × S.G) n}

def finite (Ω : Oscillator (R.G × S.G) n) : Submodule ℂ (Space Ω) where
  carrier := {x | FiniteOrbit R.native.K.subtype (residual Ω) x}
  zero_mem' := by
    apply Submodule.finiteDimensional_of_le (S₂ := (⊥ : Submodule ℂ (Space Ω)))
    apply Submodule.span_le.mpr
    rintro _ ⟨_,rfl⟩
    simp
  add_mem' := by
    intro x y hx hy
    let U := Functional.orbitSpan x
    let V := Functional.orbitSpan y
    have hu : Module.Finite ℂ U := hx
    have hv : Module.Finite ℂ V := hy
    have : Module.Finite ℂ ↥(U ⊔ V) := Module.Finite.of_fg
      ((Module.Finite.iff_fg.mp hu).sup (Module.Finite.iff_fg.mp hv))
    apply Submodule.finiteDimensional_of_le (S₂ := U ⊔ V)
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,Submodule.subset_span (Set.mem_range_self k),
      _,Submodule.subset_span (Set.mem_range_self k),(map_add _ _ _).symm⟩
  smul_mem' := by
    intro c x hx
    have : Module.Finite ℂ (Functional.orbitSpan x) := hx
    apply Submodule.finiteDimensional_of_le (S₂ := Functional.orbitSpan x)
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change residual Ω k.val (c • x) ∈ Functional.orbitSpan x
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))

theorem density (Ω : Oscillator (R.G × S.G) n) : Dense (finite Ω : Set (Space Ω)) := by
  let V := (finite Ω).topologicalClosure
  have : IsClosed (V : Set (Space Ω)) := Submodule.isClosed_topologicalClosure _
  have := separating_quotient (S := V) this
  have := separating (X := Space Ω)
  let : UniformSpace (Space Ω) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (Space Ω) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (Space Ω) := complete Ω
  have hw := accepts_compact (dk := R.dk) (i := fun k ↦ (R.native.K.subtype k)⁻¹)
    (inverse_compact Ω)
  intro x
  apply (Submodule.Quotient.mk_eq_zero V).mp
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  rw [map_zero]
  apply finite_detects (inverse_compact Ω) hw R.native.separates (L.comp V.mkQL)
  intro y hy
  have hy' : V.mkQL y = 0 :=
    (Submodule.Quotient.mk_eq_zero V).mpr ((finite Ω).le_topologicalClosure hy)
  rw [ContinuousLinearMap.comp_apply,hy',map_zero]

end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
