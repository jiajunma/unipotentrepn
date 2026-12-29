import CombUnipotent.Analysis.NativeFullAdmissible
import CombUnipotent.Analysis.NativeGenerators

/-! # A finite separating family of coefficient functions -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open QuotientDual StarExact.Decay

variable {A : ClassicalGroup} {d : A.CoverData}
  {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {J : Pairing E V}

theorem Contragredient.coefficient_tests (b : Contragredient d π σ J) :
    ∃ s : Finset V, ∀ x : E, x ≠ 0 → ∃ g, ∃ v ∈ s, J (π g x) v ≠ 0 := by
  obtain ⟨D,hD⟩ := b.right.length
  obtain ⟨s,_,hs⟩ := hD.generators
  refine ⟨s, fun x hx ↦ ?_⟩
  by_contra! h
  let M : Submodule ℂ V := ⨅ g, (J (π g x)).ker
  have mem (v : V) : v ∈ M ↔ ∀ g, J (π g x) v = 0 := by
    simp only [M, Submodule.mem_iInf, LinearMap.mem_ker]
  have stable (t : A.G) (v : V) (hv : v ∈ M) : σ t v ∈ M := by
    apply (mem _).mpr
    intro g
    rw [b.pairing.adjoint]
    change J ((π t⁻¹ * π g) x) v = 0
    rw [← map_mul]
    exact (mem _).mp hv _
  have sub : finiteSpace A.native.K.subtype σ ≤ M := by
    apply hs M (fun k ↦ stable k) _ (fun v hv ↦ (mem v).mpr (fun g ↦ h g v hv))
    intro i v hv
    apply (mem _).mpr
    intro g
    let L : V →L[ℂ] ℂ := ⟨J (π g x), b.pairing.continuous.comp
      (continuous_const.prodMk continuous_id)⟩
    have ht := D.deriv i v L
    have he (t : ℝ) : L (σ ((A.native.paths d.finite).line i t) v) = 0 :=
      (mem _).mp (stable _ v hv) g
    simp_rw [he] at ht
    exact ht.unique (hasDerivAt_const _ _)
  apply hx
  apply b.pairing.left
  have hc : Continuous (fun v ↦ J x v) :=
    b.pairing.continuous.comp (continuous_const.prodMk continuous_id)
  have hd := b.right.toSmoothModerate.compact_dense
  intro v
  apply closure_minimal (s := (finiteSpace A.native.K.subtype σ : Set V))
    (t := {w | J x w = 0}) _ (isClosed_eq hc continuous_const) (hd v)
  intro w hw
  have he := (mem w).mp (sub hw) 1
  rw [map_one] at he
  exact he

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
