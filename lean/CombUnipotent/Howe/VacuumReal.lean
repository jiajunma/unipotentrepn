import CombUnipotent.Howe.VacuumRelations

/-!
# Compact coinvariant relations over the real form

Move a single vacuum scalar to the source module. The two resulting
summands have polynomial and vacuum times polynomial coefficients,
respectively, on the matrix projection.
-/

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']


open OrbitFibre.Regular
variable (Z : Model s t α β b) (M : HC s X)

include Z in
theorem real_balance (hs : Sheet s) (f : Pol ι →ₗ[ℂ] X →ₗ[ℂ] ℂ)
    (hf : ∀ k : s.realCompact, ∀ p x, f (a k.val p) (M.K k.val x) = f p x) :
    ∀ k p x, f (a k p) (M.K k x) = f p x := by
  intro k p x
  obtain ⟨u,hu,h⟩ := Z.actions.polynomial (LinearMap.ker_eq_bot.mpr Z.chart.injective) p
  obtain ⟨A,B,hA,hB,he⟩ := M.reg x
  obtain ⟨c,hc⟩ := ((Expression.pair f hu hA).sub (Expression.constant (f p x))).profile
    (LinearMap.id : Dual ℂ ℂ)
  obtain ⟨d,hd⟩ := (Expression.pair f hu hB).profile (LinearMap.id : Dual ℂ ℂ)
  let R (g : G) := f (a g p) (M.K g x) - f p x
  have hr : SheetCoefficient s (fun g ↦ R g / s.vacuum g) := by
    refine ⟨c,d,fun g ↦ ?_⟩
    rw [mul_div_cancel₀ _ (s.vacuum_ne g)]
    let z := Infinitesimal.point (s.rep g).toLinearMap
    change R g = MvPolynomial.eval z c + s.vacuum g * MvPolynomial.eval z d
    rw [hc z,hd z]
    change f (a g p) (M.K g x) - f p x =
      (f (u z) (A z) - f p x) + s.vacuum g * f (u z) (B z)
    rw [h g,map_smul,LinearMap.smul_apply,← map_smul,he g,map_add,map_smul,smul_eq_mul]
    exact add_sub_right_comm _ _ _
  have H := hr.dense hs (fun g ↦ by unfold R; rw [hf g,sub_self,zero_div]) k
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp H).resolve_right (s.vacuum_ne k))

def realRelations :=
  Submodule.span ℂ {z |
    (∃ A : Q.g, ∃ p x, Z.omega A p ⊗ₜ[ℂ] x + p ⊗ₜ[ℂ] M.D A x = z) ∨
    (∃ k : s.realCompact, ∃ p x, a k.val p ⊗ₜ[ℂ] M.K k.val x - p ⊗ₜ[ℂ] x = z)}

theorem real_relations (hs : Sheet s) : Z.relations M = Z.realRelations M := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ (h|⟨g,p,x,rfl⟩)
    · exact Submodule.subset_span (Or.inl h)
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro l hl
    let f := (TensorProduct.mk ℂ (Pol ι) X).compr₂ l
    have hf : ∀ k : s.realCompact, ∀ u v, f (a k.val u) (M.K k.val v) = f u v := by
      intro k u v
      have H := ((Z.realRelations M).mem_dualAnnihilator l).mp hl _
        (Submodule.subset_span (Or.inr ⟨k,u,v,rfl⟩))
      rw [map_sub] at H
      exact sub_eq_zero.mp H
    rw [map_sub]
    exact sub_eq_zero.mpr (Z.real_balance M hs f hf g p x)
  apply Submodule.span_le.mpr
  rintro _ (h|⟨k,p,x,rfl⟩)
  · exact Submodule.subset_span (Or.inl h)
  exact Submodule.subset_span (Or.inr ⟨k.val,p,x,rfl⟩)

end BMSZ.AC.Model
