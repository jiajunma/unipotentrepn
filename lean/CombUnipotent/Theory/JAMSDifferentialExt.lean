import CombUnipotent.Theory.JAMSWeakDerivative
import CombUnipotent.Theory.JAMSExponential

/-! # Determination of the enveloping action by the realized tangent directions -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis

theorem generator_on_directions {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {f : Family} {m :
    G → Mat n} {X : Action G} {d e : f.U n →ₐ[ℂ] Module.End ℂ X.V} [PolynormableSpace ℂ X.V] (hd :
    Differentiates m X d) (he : Differentiates m X e)  :
    Set.EqOn (linearGenerator X d) (linearGenerator X e) {x : f.Lie n | x.val ∈ directions m} := by
  intro x hx
  rcases hx with ⟨c, hc, hx⟩
  apply LinearMap.ext
  intro v
  exact weak_derivative_unique (n := n) X (fun t ↦ X.act (c t) v)
    (fun L ↦ path_derivative hd c hc x hx v L)
    (fun L ↦ path_derivative he c hc x hx v L)

theorem generator_ext_span {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {f : Family} {m : G →
    Mat n} {X : Action G} {d e : f.U n →ₐ[ℂ] Module.End ℂ X.V} (hs : spansLie f m) (h : Set.EqOn
    (linearGenerator X d) (linearGenerator X e) {x : f.Lie n | x.val ∈ directions m}) :
    d = e := by
  apply generator_ext (m := m)
  exact LinearMap.ext_on hs h

theorem linear_spans_iff {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} (m : G → Mat n) :
    spansLie Family.linear m ↔ Submodule.span ℂ (directions m) = ⊤ := by
  let P : Family.linear.Lie n →ₗ[ℂ] Mat n :=
    { toFun := fun x => x.val
      map_add' := by
        intro x y
        rfl
      map_smul' := by
        intro c x
        rfl }
  have hP : Function.Injective P := by
    intro x y h
    change x.val = y.val at h
    exact Subtype.ext h
  have hsurj : Function.Surjective P := by
    intro a
    refine ⟨⟨a, linear_full_matrix a⟩, ?_⟩
    rfl
  have himage : P '' {x : Family.linear.Lie n | x.val ∈ directions m} = directions m := by
    apply Set.Subset.antisymm
    · rintro a ⟨x, hx, rfl⟩
      exact hx
    · intro a ha
      refine ⟨⟨a, linear_full_matrix a⟩, ?_, rfl⟩
      exact ha
  have hspan :
      (Submodule.span ℂ {x : Family.linear.Lie n | x.val ∈ directions m}).map P =
        Submodule.span ℂ (directions m) := by
    rw [Submodule.map_span, himage]
  have htop :
      (⊤ : Submodule ℂ (Family.linear.Lie n)).map P = ⊤ := by
    rw [Submodule.map_top]
    exact LinearMap.range_eq_top.mpr hsurj
  constructor
  · intro h
    change Submodule.span ℂ {x : Family.linear.Lie n | x.val ∈ directions m} = ⊤ at h
    have h' := congrArg (fun S : Submodule ℂ (Family.linear.Lie n) => S.map P) h
    rwa [hspan, htop] at h'
  · intro h
    change Submodule.span ℂ {x : Family.linear.Lie n | x.val ∈ directions m} = ⊤
    apply Submodule.map_injective_of_injective hP
    rw [hspan, htop, h]

end BMSZ.Theory.Paper.JAMS.Family
