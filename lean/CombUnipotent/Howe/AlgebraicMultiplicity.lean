import CombUnipotent.Howe.AlgebraicHowe
import CombUnipotent.Howe.PairedEquivalence

/-!
# Both uniqueness assertions and the exact dimension of paired maps

Use the dual of the source in the coinvariant convention. The scalar
comparison holds for all maps, so the dimension computation includes
finiteness even when the oscillator and both factors are infinite.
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

variable (Z : Model s t α β b) (hs : ClassicalCover s) (ht : ClassicalCover t)
  (M : HC s X) (N : HC t Y)

/-- Existence of a nonzero paired map in the tensor convention. -/
def Matches : Prop := ∃ f : Z.AlgebraicPaired M N, f ≠ 0

include hs ht

theorem unique_algebraic_source (R : HC s U)
    (hm : M.Irreducible) (hn : N.Irreducible) (hr : R.Irreducible)
    (hf : Z.Matches M N) (hg : Z.Matches R N) : M.Isomorphic R := by
  obtain ⟨f,hf⟩ := hf
  obtain ⟨g,hg⟩ := hg
  let E := Z.contract_paired M hs N
  let F := Z.contract_paired R hs N
  apply (HC.isomorphic_dual_iff hs hm.length hr.length).mp
  exact (Z.algebraic_howe hs ht).1 _ _ _ _ _ _ (M.restricted_simple hs hm) hn
    (R.restricted_simple hs hr) (E f) (F g)
    ((map_ne_zero_iff E (Z.contract_injective M hs N)).mpr hf)
    ((map_ne_zero_iff F (Z.contract_injective R hs N)).mpr hg)

theorem unique_algebraic_target (R : HC t U)
    (hm : M.Irreducible) (hn : N.Irreducible) (hr : R.Irreducible)
    (hf : Z.Matches M N) (hg : Z.Matches M R) : N.Isomorphic R := by
  obtain ⟨f,hf⟩ := hf
  obtain ⟨g,hg⟩ := hg
  let E := Z.contract_paired M hs N
  let F := Z.contract_paired M hs R
  obtain ⟨e,he,_⟩ := (Z.algebraic_howe hs ht).2.1 _ _ _ _ _ _
    (M.restricted_simple hs hm) hn hr (E f) (F g)
    ((map_ne_zero_iff E (Z.contract_injective M hs N)).mpr hf)
    ((map_ne_zero_iff F (Z.contract_injective M hs R)).mpr hg)
  exact ⟨e,he⟩

theorem algebraic_proportional (hm : M.Irreducible) (hn : N.Irreducible)
    (f g : Z.AlgebraicPaired M N) (hf : f ≠ 0) : ∃ c : ℂ, c • f = g := by
  let E := Z.contract_paired M hs N
  have hi : Function.Injective E := Z.contract_injective M hs N
  obtain ⟨c,h⟩ := (Z.algebraic_howe hs ht).2.2 _ _ _ _ (M.restricted_simple hs hm) hn
    (E f) (E g) ((map_ne_zero_iff E hi).mpr hf)
  exact ⟨c,hi ((map_smul E c f).trans h.symm)⟩

theorem algebraic_multiplicity (hm : M.Irreducible) (hn : N.Irreducible) :
    FiniteDimensional ℂ (Z.AlgebraicPaired M N) ∧
      (finrank ℂ (Z.AlgebraicPaired M N) = 1 ↔ Z.Matches M N) ∧
      (finrank ℂ (Z.AlgebraicPaired M N) = 0 ↔ ¬Z.Matches M N) := by
  suffices ∀ (E : Type) [AddCommGroup E] [Module ℂ E],
      (∀ f g : E, f ≠ 0 → ∃ c : ℂ, c • f = g) →
      FiniteDimensional ℂ E ∧ (finrank ℂ E = 1 ↔ ∃ f : E, f ≠ 0) ∧
        (finrank ℂ E = 0 ↔ ¬∃ f : E, f ≠ 0) by
    exact this (Z.AlgebraicPaired M N) (Z.algebraic_proportional hs ht M N hm hn)
  intro E _ _ prop
  by_cases h : ∃ f : E, f ≠ 0
  · obtain ⟨f,hf⟩ := h
    have e : finrank ℂ E = 1 := finrank_eq_one_iff'.mpr ⟨f,hf,fun g ↦ prop f g hf⟩
    have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by rw [e]; decide)
    exact ⟨this,iff_of_true e ⟨f,hf⟩,iff_of_false (by rw [e]; decide) (not_not.mpr ⟨f,hf⟩)⟩
  have : Subsingleton E :=
    ⟨fun x y ↦ (show x = 0 from Classical.byContradiction fun he ↦ h ⟨x,he⟩).trans
      (show y = 0 from Classical.byContradiction fun he ↦ h ⟨y,he⟩).symm⟩
  refine ⟨inferInstance,?_⟩
  have he : finrank ℂ E = 0 := Module.finrank_zero_of_subsingleton
  simp [h,he]

end BMSZ.AC.Model
