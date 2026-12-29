import CombUnipotent.Homogeneous.DoubleRankSecond
import CombUnipotent.Homogeneous.DoubleRankFirstStatement
import CombUnipotent.Homogeneous.QuotientBound
import CombUnipotent.Homogeneous.MatrixProjection
import CombUnipotent.AC.Central
import CombUnipotent.AC.Kernel
import CombUnipotent.Analysis.IntegralBundleIncidence

/-! # Central characters and ranks on generators of the full complex group -/

namespace BMSZ.Homogeneous
open BMSZ BMSZ.Homogeneous Module LinearMap BMSZ.Cayley.KS
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit BMSZ.Orbit OrbitFibre.Polarized
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct
open Stabilizer SYD BMSZ.AC.Bundles OrbitFibre Characters

theorem determinant_genuine {V G : Type} [AddCommGroup V] [Module ℂ V]
    [Group G] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {s : Cover G C} {ys : DualPart} {A : AC.Generator s ys}
    (hg : GenuineFibre s (orbitRanks C ys) A.base A.action) :
    GenuineFibre s (orbitRanks C ys) (determinantEntry A).base (determinantEntry A).action := by
  intro g h v
  have he : s.rep g = 1 := MonoidHom.mem_ker.mp h
  have hc : character s 1 1 g = 1 := by
    rw [character_det, he]
    change LinearMap.det (LinearMap.id : V →ₗ[ℂ] V) = 1
    exact LinearMap.det_id
  change character s 1 1 g • A.action ⟨g, kernel_le s (orbitRanks C ys) A.base h⟩ v =
    s.vacuum g • v
  rw [hc, one_smul]
  exact hg g h v

theorem determinant_opposite {V G : Type} [AddCommGroup V] [Module ℂ V]
    [Group G] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {s : Cover G C} {ys : DualPart} {A : AC.Generator s ys}
    (ha : oppositeFibre A) :
    oppositeFibre (determinantEntry A) := by
  rcases ha with ⟨k, he, hk⟩
  refine ⟨k, he, ?_⟩
  intro v
  have hc : character s 1 1 k.val = 1 := by
    rw [character_det, he]
    change LinearMap.det (LinearMap.id : V →ₗ[ℂ] V) = 1
    exact LinearMap.det_id
  change s.vacuum k.val • (character s 1 1 k.val • A.action k v) = -v
  rw [hc, one_smul]
  exact hk v

theorem entry_quotient_rank {V G : Type} [AddCommGroup V] [Module ℂ V]
    [Group G] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {s : Cover G C}
    {W H : Type} [AddCommGroup W] [Module ℂ W] [Group H] [FiniteDimensional ℂ W]
    {P : ClassicalSpace W} {xs : DualPart} {t : Cover H P}
    {A : AC.Generator s (DualPart.momentDescent xs (finrank ℂ V))}
    {L : AC.KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ AC.KGroup (dualCover t) xs}
    (hL : AC.OnGenerators L)
    {j : (orbitRanks P xs).points} {f : W →ₗ[ℂ] V} (hf : f ∈ AC.incident P C A.base j) :
    ranks (dualCover t) xs (L (entryClass A)) j = (finrank ℂ (A.space ⧸ AC.relations A f) : ℤ) := by
  obtain ⟨D, ⟨_, q, hq, hk, _⟩, he⟩ := entry_quotient hL hf
  have eq := (LinearMap.quotKerEquivOfSurjective q hq).finrank_eq
  rw [hk] at eq
  rw [he, eq]

theorem opposite_entry {V G : Type} [AddCommGroup V] [Module ℂ V]
    [Group G] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {s : Cover G C}
    {W H : Type} [AddCommGroup W] [Module ℂ W] [Group H] [FiniteDimensional ℂ W]
    {P : ClassicalSpace W} {xs : DualPart} {t : Cover H P}
    {A : AC.Generator s (DualPart.momentDescent xs (finrank ℂ V))}
    {L : AC.KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ AC.KGroup (dualCover t) xs}
    (hL : AC.OnGenerators L)
    (ha : oppositeFibre A) :
    L (entryClass A) = 0 := by
  classical
  obtain ⟨g, hg, ho⟩ := ha
  obtain ⟨u, hu, he⟩ := hL A
  rw [entryClass, he]
  apply Finset.sum_eq_zero
  intro j hj
  by_cases h : (AC.incident P C A.base j).Nonempty
  · obtain ⟨f, hf⟩ := h
    obtain ⟨D, _, hd, q, hq, hk, _⟩ := (hu j).2 f hf
    have : Subsingleton (A.space ⧸ AC.relations A f) :=
      AC.Joint.opposite_space A g hg ho f
    have : Subsingleton (A.space ⧸ q.ker) := by
      rw [hk]
      infer_instance
    let e := LinearMap.quotKerEquivOfSurjective q hq
    have : Subsingleton D.space :=
      ⟨fun x y ↦ e.symm.injective (Subsingleton.elim _ _)⟩
    rw [hd]
    exact Stabilizer.bundle_zero D
  · exact (hu j).1 h

theorem good_defect {b : Analysis.Kind} {xs : DualPart} {n : ℕ}
    (hG : Good b xs n) (hn : n ≠ xs.tail.sum) :
    b = .C ∨ b = .M := by
  cases b <;>
    first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | exact False.elim (hn (hG.naive (by decide)))

end BMSZ.Homogeneous
