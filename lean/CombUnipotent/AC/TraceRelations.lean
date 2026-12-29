import CombUnipotent.AC.TraceFiltration
import CombUnipotent.Howe.BalancedPolynomial
import CombUnipotent.Howe.VacuumReal

/-! # The trace presentation and the full polynomial quotient -/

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

variable (M : HC s X)
  (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)

include hv in
/-- Test the omitted Lie relations in the quotient carrying exactly
the trace directions and the full compact relations. -/
theorem trace_relations (hs : ClassicalCover s) : Z.relations M = Z.traceRelations M := by
  apply le_antisymm _ (Z.trace_le_full M)
  let R := Z.traceRelations M
  let f := (TensorProduct.mk ℂ (Pol ι) X).compr₂ R.mkQ
  have hk (g : G) (p : Pol ι) (x : X) : f (a g p) (M.K g x) = f p x := by
    apply sub_eq_zero.mp
    change R.mkQ (a g p ⊗ₜ[ℂ] M.K g x) - R.mkQ (p ⊗ₜ[ℂ] x) = 0
    rw [← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (.inr ⟨g,p,x,rfl⟩))
  have hd (u : Coordinate V) (p : Pol ι) (x : X) :
      f (Z.omega (HC.direction Q u) p) x + f p (M.D (HC.direction Q u) x) = 0 := by
    change R.mkQ (Z.omega (HC.direction Q u) p ⊗ₜ[ℂ] x) +
      R.mkQ (p ⊗ₜ[ℂ] M.D (HC.direction Q u) x) = 0
    rw [← map_add]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (.inl ⟨u,p,x,rfl⟩))
  apply Submodule.span_le.mpr
  rintro _ (⟨A,p,x,rfl⟩|h)
  · apply (Submodule.Quotient.mk_eq_zero R).mp
    rw [← Submodule.mkQ_apply,map_add]
    exact Z.balance_omega hv hs M f hk hd A p x
  exact Submodule.subset_span (.inr h)

/-- The density step only extends the compact relations. -/
theorem real_trace_relations (hs : Sheet s) :
    Z.traceRelations M = Z.realTraceRelations M := by
  apply le_antisymm _ (Z.real_le_trace M)
  apply Submodule.span_le.mpr
  rintro _ (h|⟨g,p,x,rfl⟩)
  · exact Submodule.subset_span (.inl h)
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro l hl
  let f := (TensorProduct.mk ℂ (Pol ι) X).compr₂ l
  have hk (k : s.realCompact) (u : Pol ι) (v : X) :
      f (a k.val u) (M.K k.val v) = f u v := by
    have h := ((Z.realTraceRelations M).mem_dualAnnihilator l).mp hl _
      (Submodule.subset_span (.inr ⟨k,u,v,rfl⟩))
    rw [map_sub] at h
    exact sub_eq_zero.mp h
  rw [map_sub]
  exact sub_eq_zero.mpr (Z.real_balance M hs f hk g p x)

variable [TopologicalSpace X] {K L I : Type} [Group K] [Group L] [Fintype I]
  {F : Layers V X} {Y : Paths V L I} {i : K →* L} {r : L →* (X →L[ℂ] X)}
  (N : HC s (alg F)) (k : K → G) (hF : Layers.Good Y i r F)

include hv in
/-- Identify the two presentations with their maps and weighted levels,
given compatible coordinates on the source. -/
theorem trace_comparison (hs : ClassicalCover s)
    (hk : Set.range k = (s.realCompact : Set G))
    (hm : ∀ z, N.K (k z) = algebraicCompact hF z)
    (hd : ∀ u, N.D (HC.direction Q u) = noncompact F u) :
    Z.JointComparison N (Z.actions.traceJoint Z.oscillator Z.chart.dual k hF) := by
  apply Z.joint_comparison
  exact (Z.trace_relations N hv hs).trans ((Z.real_trace_relations N hs.sheets).trans
    (Z.trace_generators N k hF hk hm hd))

end Model

end BMSZ.AC
