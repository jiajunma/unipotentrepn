import CombUnipotent.Homogeneous.OrbitSummand

/-! # Equivalence of the geometric lift formulas on arbitrary generators -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

variable [FiniteDimensional ℂ V]

variable {W H : Type} [AddCommGroup W] [Module ℂ W] [Group H] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {t : Cover H P} {ys : DualPart}
open scoped TensorProduct

variable (hs : AC.ClassicalCover s) (ht : AC.ClassicalCover t)
  (L : AC.KGroup s ys →+ AC.KGroup (dualCover t) xs)

def OnOrbitBundles (M : (orbitBundles s ys).K →+ (orbitBundles (dualCover t) xs).K) : Prop :=
  ∀ E : onOrbit s ys, ∃ v : (orbitRanks P xs).points → (orbitBundles (dualCover t) xs).K,
    (∀ j, OrbitSummand ht (E.fibre (classical_family _ hs)) j (v j)) ∧
    M ((orbitBundles s ys).bundle E) = ∑ j, v j

theorem transfer_generators :
    AC.OnGenerators L ↔ OnOrbitBundles hs ht (transfer hs ht L) := by
  let h := dual_classical ht
  let τ := classicalOrder h xs
  let q := classical_family (orbitRanks C ys) hs
  constructor
  · intro hL E
    obtain ⟨v,hv,he⟩ := hL (E.fibre q)
    refine ⟨fun j ↦ τ.symm (v j),fun j ↦ ?_,?_⟩
    · apply (summand_iff ht _ _ _).mpr
      exact (τ.apply_symm_apply (v j)).symm ▸ hv j
    change τ.symm (L (classicalOrder hs ys ((orbitBundles s ys).bundle E))) = _
    rw [classicalOrder_bundle,he,map_sum]
  intro hL A
  let E := associatedBundle q A
  obtain ⟨v,hv,he⟩ := hL E
  refine ⟨fun j ↦ τ (v j),fun j ↦ ?_,?_⟩
  · have hh := (summand_iff ht _ _ _).mp (hv j)
    have eq : E.fibre q = A := associated_fibre q A
    exact eq ▸ hh
  have hh : τ (transfer hs ht L ((orbitBundles s ys).bundle E)) = τ (∑ j, v j) :=
    congrArg τ he
  have hf : E.fibre q = A := associated_fibre q A
  rw [map_sum] at hh
  refine Eq.trans ?_ hh
  exact (transfer_at hs ht L _).symm ▸ by
    rw [classicalOrder_bundle]
    exact congrArg L (congrArg (Stabilizer.full s (orbitRanks C ys)).bundle hf.symm)

end BMSZ.Homogeneous
