import CombUnipotent.Howe.SignedRho

/-! # The disconnected orthogonal component on every complex Verma character -/

noncomputable section
namespace BMSZ.Theory.Paper.JAMS.Family
open Module Matrix BMSZ.Counting.Continuation.AV
open BMSZ.Howe.JointTest
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {f : Family} {n : ℕ}

open UniversalEnvelopingAlgebra BMSZ.Howe.CenterIndex

theorem transport_relations (g : f.fullGroup n)
    (μ ν : (matrixFlag f n).Weight)
    (hx : ∀ X : matrixUpper f n, ∃ Y : matrixUpper f n, Y.val = onLie g X.val ∧
      (ν - (matrixRoots f n).rho) (upperProjection f n Y) =
      (μ - (matrixRoots f n).rho) (upperProjection f n X))
    {u : f.U n} (hu : u ∈ (matrixRoots f n).relations μ) :
    f.fullAction n g u ∈ (matrixRoots f n).relations ν := by
  change u ∈ Submodule.span (f.U n)
    (Set.range (upperRelation (f := f) (n := n) (μ - (matrixRoots f n).rho))) at hu
  change f.fullAction n g u ∈ Submodule.span (f.U n)
    (Set.range (upperRelation (f := f) (n := n) (ν - (matrixRoots f n).rho)))
  induction hu using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨X,rfl⟩ := hu
    obtain ⟨Y,e,h⟩ := hx X
    apply Submodule.subset_span
    refine ⟨Y,?_⟩
    unfold upperRelation
    rw [map_sub,fullAction_gen,AlgEquiv.commutes,e,h]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul c _ _ h =>
    rw [smul_eq_mul,map_mul]
    exact Submodule.smul_mem _ _ h

theorem transport_invariant (g : f.fullGroup n)
    (μ ν : (matrixFlag f n).Weight)
    (hx : ∀ X : matrixUpper f n, ∃ Y : matrixUpper f n, Y.val = onLie g X.val ∧
      (ν - (matrixRoots f n).rho) (upperProjection f n Y) =
      (μ - (matrixRoots f n).rho) (upperProjection f n X))
    (z : Subalgebra.center ℂ (f.U n)) (hz : z.val ∈ f.invariants n) :
    (matrixRoots f n).canonical.χ μ z = (matrixRoots f n).canonical.χ ν z := by
  let R := matrixRoots f n
  have he : f.fullAction n g (z.val - algebraMap ℂ (f.U n) (R.canonical.χ μ z)) ∈
      R.relations ν := transport_relations g μ ν hx (R.canonical.on_verma μ z)
  rw [map_sub,hz g,AlgEquiv.commutes] at he
  apply smul_left_injective ℂ (R.vector_ne ν)
  exact ((R.scalar_iff ν _ _).mp he).symm.trans
    ((R.scalar_iff ν _ _).mp (R.canonical.on_verma ν z))

theorem even_last_sign (hn : Even n) {i : Fin (n/2)} (hi : i.val+1 = n/2)
    (l : Fin (n/2) → ℂ) (z : Subalgebra.center ℂ (Family.orthogonal.U n))
    (hz : z.val ∈ Family.orthogonal.invariants n) :
    matrixCharacter .orthogonal n l z = matrixCharacter .orthogonal n (signChange i l) z := by
  refine transport_invariant (switchGroup (first i))
    (spectral _ _ l) (spectral _ _ (signChange i l)) ?_ z hz
  intro X
  let Y : matrixUpper .orthogonal n :=
    ⟨onLie (switchGroup (first i)) X.val,switchGroup_upper hn hi X⟩
  refine ⟨Y,rfl,?_⟩
  have hc : classicalSize .orthogonal n := Or.inl rfl
  have hr := switch_spectral (i := i) (rhoList .orthogonal n) X Y rfl
  rw [switch_rho hn hi] at hr
  rw [rho_spectral hc]
  exact congrArg₂ (· - ·) (switch_spectral (i := i) l X Y rfl) hr

end BMSZ.Theory.Paper.JAMS.Family
