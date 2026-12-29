import CombUnipotent.AC.Full
import CombUnipotent.Analysis.IntegralFockDirections
import CombUnipotent.Howe.SheetDensity

/-! # Generators on the restricted source and the two compact groups -/

noncomputable section

namespace BMSZ.AC
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open PolynomialActions
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)

namespace Model

/-- Keep every compact relation and only the matrix trace directions. -/
def traceRelations (M : HC s X) : Submodule ℂ (Pol ι ⊗[ℂ] X) :=
  Submodule.span ℂ {z |
    (∃ u p x, Z.omega (HC.direction Q u) p ⊗ₜ[ℂ] x + p ⊗ₜ[ℂ] M.D (HC.direction Q u) x = z) ∨
    (∃ g p x, a g p ⊗ₜ[ℂ] M.K g x - p ⊗ₜ[ℂ] x = z)}

/-- The relation space before extending the compact action by density. -/
def realTraceRelations (M : HC s X) : Submodule ℂ (Pol ι ⊗[ℂ] X) :=
  Submodule.span ℂ {z |
    (∃ u p x, Z.omega (HC.direction Q u) p ⊗ₜ[ℂ] x + p ⊗ₜ[ℂ] M.D (HC.direction Q u) x = z) ∨
    (∃ g : s.realCompact, ∃ p x, a g.val p ⊗ₜ[ℂ] M.K g.val x - p ⊗ₜ[ℂ] x = z)}

theorem trace_le_full (M : HC s X) : Z.traceRelations M ≤ Z.relations M := by
  apply Submodule.span_le.mpr
  rintro _ (⟨u,p,x,rfl⟩|h)
  · exact Submodule.subset_span (.inl ⟨HC.direction Q u,p,x,rfl⟩)
  exact Submodule.subset_span (.inr h)

theorem real_le_trace (M : HC s X) : Z.realTraceRelations M ≤ Z.traceRelations M := by
  apply Submodule.span_le.mpr
  rintro _ (h|⟨g,p,x,rfl⟩)
  · exact Submodule.subset_span (.inl h)
  exact Submodule.subset_span (.inr ⟨g.val,p,x,rfl⟩)

variable [TopologicalSpace X] {K L I : Type} [Group K] [Group L] [Fintype I]
  {F : Layers V X} {Y : Paths V L I} {i : K →* L} {r : L →* (X →L[ℂ] X)}
  (M : HC s (alg F)) (k : K → G) (hF : Layers.Good Y i r F)

/-- The comparison requires a compatible source module on the union of
the original levels. Both sheets of the real compact image are used. -/
theorem trace_generators
    (hk : Set.range k = (s.realCompact : Set G))
    (hm : ∀ z, M.K (k z) = algebraicCompact hF z)
    (hd : ∀ u, M.D (HC.direction Q u) = noncompact F u) :
    Z.realTraceRelations M =
      (Z.actions.traceJoint Z.oscillator Z.chart.dual k hF).relations := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ (⟨u,p,x,rfl⟩|⟨g,p,x,rfl⟩)
    · rw [hd]
      exact Submodule.subset_span (.inl ⟨u,p,x,rfl⟩)
    obtain ⟨z,hz⟩ : g.val ∈ Set.range k := by rw [hk]; exact g.prop
    rw [← hz,hm]
    exact Submodule.subset_span (.inr ⟨z,p,x,rfl⟩)
  apply Submodule.span_le.mpr
  rintro _ (⟨u,p,x,rfl⟩|⟨z,p,x,rfl⟩)
  · apply Submodule.subset_span
    exact .inl ⟨u,p,x,by rw [hd]; rfl⟩
  have hz : k z ∈ s.realCompact := by
    change k z ∈ (s.realCompact : Set G)
    rw [← hk]
    exact Set.mem_range_self z
  apply Submodule.subset_span
  exact .inr ⟨⟨k z,hz⟩,p,x,by dsimp only; rw [hm]; rfl⟩

end Model

end BMSZ.AC
