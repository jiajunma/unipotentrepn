import CombUnipotent.Homogeneous.TransferGenerators

/-! # Positivity follows from the formula on all stabilizer generators -/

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

theorem summand_nonneg {A : AC.Generator s ys} {j : (orbitRanks P xs).points}
    {v : AC.KGroup (dualCover t) xs} (h : AC.Summand A t j v) : 0 ≤ v := by
  by_cases hZ : (AC.incident P C A.base j).Nonempty
  · obtain ⟨f,hf⟩ := hZ
    obtain ⟨D,_,rfl,_⟩ := h.2 f hf
    exact Stabilizer.bundle_nonneg D
  rw [h.1 hZ]

theorem generator_nonneg (h : AC.OnGenerators L) (A : AC.Generator s ys) :
    0 ≤ L ((Stabilizer.full s (orbitRanks C ys)).bundle A) := by
  obtain ⟨v,hv,he⟩ := h A
  rw [he]
  exact Finset.sum_nonneg (fun j _ ↦ summand_nonneg (hv j))

theorem monotone_on_generators (h : AC.OnGenerators L) : Monotone L := by
  intro x y hxy
  rw [← sub_nonneg,← map_sub]
  have hh : y-x ∈ (Stabilizer.full s (orbitRanks C ys)).effective := hxy
  generalize y-x = u at hh ⊢
  induction hh using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i,_,rfl⟩ := hx
    exact generator_nonneg L h i
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add]; exact add_nonneg hx hy

theorem transfer_on_generators (h : AC.OnGenerators L) :
    Monotone (transfer hs ht L) ∧ OnOrbitBundles hs ht (transfer hs ht L) :=
  ⟨transfer_mono _ _ _ (monotone_on_generators L h),(transfer_generators hs ht L).mp h⟩

end BMSZ.Homogeneous
