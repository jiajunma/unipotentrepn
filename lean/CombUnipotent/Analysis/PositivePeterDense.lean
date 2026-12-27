import CombUnipotent.Analysis.PositivePeter

/-! # Peter--Weyl density in any strongly continuous unitary representation -/

noncomputable section
namespace BMSZ.Analysis.Positive.PeterWeyl
open MeasureTheory
open scoped InnerProductSpace
variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  {K : Type*} [Group K] (π : Action K P)

def finiteVectors : Submodule ℂ P where
  carrier := {v | ∃ S : Submodule ℂ P, FiniteDimensional ℂ S ∧ ∀ k, π k v ∈ S}
  zero_mem' := ⟨⊥,inferInstance,fun k ↦ by simp⟩
  add_mem' := by
    rintro u v ⟨S,hS,hs⟩ ⟨T,hT,ht⟩
    have : Module.Finite ℂ ↥(S ⊔ T) := Module.Finite.of_fg
      ((Module.Finite.iff_fg.mp hS).sup (Module.Finite.iff_fg.mp hT))
    exact ⟨S ⊔ T,this,fun k ↦ Submodule.mem_sup.mpr ⟨_,hs k,_,ht k,(map_add _ _ _).symm⟩⟩
  smul_mem' := by
    rintro a v ⟨S,hS,hs⟩
    exact ⟨S,hS,fun k ↦ by rw [map_smul]; exact S.smul_mem _ (hs k)⟩

theorem finiteVectors_iff (v : P) : v ∈ finiteVectors π ↔ KFinite ⊤ π v := by
  constructor
  · rintro ⟨S,hS,hs⟩
    exact Submodule.finiteDimensional_of_le
      (show Submodule.span ℂ (Set.range fun k : (⊤ : Subgroup K) ↦ π k v) ≤ S by
        apply Submodule.span_le.mpr
        rintro _ ⟨k,rfl⟩
        exact hs k)
  exact fun h ↦ ⟨_,h,fun k ↦ Submodule.subset_span ⟨⟨k,Subgroup.mem_top _⟩,rfl⟩⟩

variable [CompleteSpace P] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] (hc : ∀ v, Continuous fun k ↦ π k v)

include hc in
theorem dense : Dense (finiteVectors π : Set P) := by
  let := borel K
  have : BorelSpace K := ⟨rfl⟩
  let dk : Measure K := Measure.haar
  suffices (finiteVectors π)ᗮ = ⊥ by
    rw [Submodule.dense_iff_topologicalClosure_eq_top,← Submodule.orthogonal_orthogonal_eq_closure,
      this]
    simp
  refine eq_bot_iff.mpr fun v hv ↦ ?_
  change v = 0
  by_contra hn
  let T := average dk π v
  have hT := compact dk π v (hc v)
  have hne : ¬ ∀ μ, Module.End.HasEigenvalue T.toLinearMap μ → μ = 0 :=
    fun h ↦ nonzero dk π v (hc v) hn
      ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hT
        (symmetric dk π v (hc v))).mp h)
  push Not at hne
  obtain ⟨μ,he,hμ⟩ := hne
  obtain ⟨w,hw⟩ := he.exists_hasEigenvector
  let S := Module.End.eigenspace T.toLinearMap μ
  have hS : FiniteDimensional ℂ S := ContinuousLinearMap.finite_dimensional_eigenspace hT μ hμ
  have hs (g : K) : π g w ∈ S := by
    apply Module.End.mem_eigenspace_iff.mpr
    change average dk π v (π g w) = μ • π g w
    rw [commute dk π v (hc v),show average dk π v w = μ • w from hw.apply_eq_smul,map_smul]
  have hz (g : K) : ⟪π g v,w⟫_ℂ = 0 := by
    have hm : π g⁻¹ w ∈ finiteVectors π :=
      ⟨S,hS,fun k ↦ by change (π k * π g⁻¹) w ∈ S; rw [← map_mul]; exact hs _⟩
    have hof := (Submodule.mem_orthogonal' _ _).mp hv _ hm
    have heq := (π g).inner_map_map v (π g⁻¹ w)
    rw [hof] at heq
    have hi : π g (π g⁻¹ w) = w := by
      change (π g * π g⁻¹) w = _
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
    rwa [hi] at heq
  have ht : T.toLinearMap w = 0 := by
    change average dk π v w = _
    rw [value dk π v (hc v)]
    simp only [hz,zero_smul,integral_zero]
  exact (smul_ne_zero hμ hw.2) (hw.apply_eq_smul.symm.trans ht)

include hc in
theorem separate {x y : K} (hne : π x ≠ π y) :
    ∃ v ∈ finiteVectors π, π x v ≠ π y v := by
  by_contra! h
  apply hne
  apply LinearIsometryEquiv.ext
  intro z
  exact closure_minimal (fun v hv ↦ h v hv) (isClosed_eq (π x).continuous (π y).continuous)
    (dense π hc z)

end BMSZ.Analysis.Positive.PeterWeyl
