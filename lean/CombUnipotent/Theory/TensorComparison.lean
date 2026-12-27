import CombUnipotent.Theory.CompareQuotient

/-! # Comparing analytic and tower coinvariants on pure tensors -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis (CompletedTensor pureTensor Model)
variable {G H : Type} [Group G] [Group H] {S A : Stage} {x : ℕ} {X : Smooth A}

def Action.operator (Y : Action G) (g : G) : Y.V →L[ℂ] Y.V :=
  ⟨Y.act g,Y.cont g⟩

theorem Action.relations_eq (F : Action (G × H)) :
    F.relations = Analysis.relations (fun h ↦ F.operator (1,h)) := by
  unfold Action.relations Analysis.relations
  congr 2
  ext v
  exact exists_congr (fun _ ↦ exists_congr (fun _ ↦ eq_comm))

/-- The comparison concerns the completed tensor product *before*
coinvariants. Both identities are tested only on pure tensors. -/
structure TensorComparison (R : Theta S X x) (F : Action (G × H))
    (g : S.G ≃* G) (h : A.G ≃* H) where
  i : CompletedTensor X.E (Model R.l) ≃L[ℂ] F.V
  second : ∀ u v w, i (pureTensor (R.input u v) (source R.Ω u w)) = F.act (1,h u) (i (pureTensor v w))
  first : ∀ u v w, i (pureTensor v ((target R.Ω).act u w)) = F.act (g u,1) (i (pureTensor v w))

namespace TensorComparison
variable {R : Theta S X x} {F : Action (G × H)} {g : S.G ≃* G} {h : A.G ≃* H}
  (d : TensorComparison R F g h)

theorem source_act (u : A.G) (z : CompletedTensor X.E (Model R.l)) :
    d.i (CompletedTensor.map (R.input u) (source R.Ω u) z) = F.operator (1,h u) (d.i z) := by
  have he : d.i.toContinuousLinearMap.comp (CompletedTensor.map (R.input u) (source R.Ω u)) =
      (F.operator (1,h u)).comp d.i.toContinuousLinearMap := by
    apply CompletedTensor.ext
    intro v w
    rw [ContinuousLinearMap.comp_apply,CompletedTensor.map_pure]
    exact d.second u v w
  exact DFunLike.congr_fun he z

theorem target_act (u : S.G) (z : CompletedTensor X.E (Model R.l)) :
    d.i ((target R.Ω).onTensor X.E u z) = F.operator (g u,1) (d.i z) := by
  have he : d.i.toContinuousLinearMap.comp ((target R.Ω).onTensor X.E u) =
      (F.operator (g u,1)).comp d.i.toContinuousLinearMap := by
    apply CompletedTensor.ext
    intro v w
    rw [ContinuousLinearMap.comp_apply,Analysis.Positive.Target.onTensor_pure]
    exact d.first u v w
  exact DFunLike.congr_fun he z

include d in
/-- Both definitions yield the same full lift, without using
irreducibility or Howe duality. -/
theorem identifies {Y : Action G} (q : F.Coinvariants Y) :
    ∃ i : R.space ≃L[ℂ] Y.V, ∀ u z, i (full R.Ω R.input u z) = Y.act (g u) (i z) := by
  obtain ⟨p,hp,ho,hk,he⟩ := q
  rw [F.relations_eq] at hk
  obtain ⟨i,hi⟩ := CompareQuotient.transport
    (a := fun u ↦ CompletedTensor.map (R.input u) (source R.Ω u))
    (b := fun u ↦ F.operator (1,u)) d.i h.toEquiv d.source_act p ho hp hk
  refine ⟨i,?_⟩
  intro u z
  obtain ⟨z,rfl⟩ := (differences R.Ω R.input).mkQ_surjective z
  exact (hi ((target R.Ω).onTensor X.E u z)).trans
    ((congrArg p (d.target_act u z)).trans
      ((he (g u) (d.i z)).trans (congrArg (Y.act (g u)) (hi z).symm)))

end TensorComparison

end BMSZ.Theory
