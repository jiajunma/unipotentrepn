import CombUnipotent.Theory.GoodDifferentialTensor

/-! # Descent through a closed invariant subspace -/

noncomputable section

namespace BMSZ.Theory.GoodDifferential
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD

variable {S : Stage} {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] {τ : S.G →* (X →L[ℂ] X)}
  {w : S.R →ₐ[ℂ] Module.End ℂ X} (e : InductionStep.Compatible S.dirs τ w)
  (N : Submodule ℂ X) (hc : IsClosed (N : Set X)) (hs : ∀ g x, x ∈ N → τ g x ∈ N)

include e hc hs in
theorem stable (a : S.R) : N ≤ N.comap (w a) :=
  fun x hx ↦ e.derived.stable ⟨N,hc,hs⟩ a x hx

def induced : S.R →ₐ[ℂ] Module.End ℂ (X ⧸ N) where
  toFun a := N.mapQ N (w a) (stable e N hc hs a)
  map_one' := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := N.mkQ_surjective y
    change N.mkQ (w 1 x) = N.mkQ x
    rw [map_one]; rfl
  map_zero' := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := N.mkQ_surjective y
    change N.mkQ (w 0 x) = 0
    rw [map_zero,LinearMap.zero_apply,map_zero]
  map_add' a b := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := N.mkQ_surjective y
    change N.mkQ (w (a+b) x) = N.mkQ (w a x) + N.mkQ (w b x)
    rw [map_add,LinearMap.add_apply,map_add]
  map_mul' a b := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := N.mkQ_surjective y
    change N.mkQ (w (a*b) x) = N.mkQ (w a (w b x))
    rw [map_mul]; rfl
  commutes' c := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := N.mkQ_surjective y
    change N.mkQ (w (algebraMap ℂ S.R c) x) = c • N.mkQ x
    rw [w.commutes]
    exact map_smul N.mkQ _ _

theorem quotient (q : S.G →* ((X ⧸ N) →L[ℂ] (X ⧸ N)))
    (h : ∀ g x, q g (N.mkQ x) = N.mkQ (τ g x)) :
    InductionStep.Compatible S.dirs q (induced e N hc hs) := by
  intro a y L
  obtain ⟨x,rfl⟩ := N.mkQ_surjective y
  simp only [h]
  exact e a x (L.comp N.mkQL)

end BMSZ.Theory.GoodDifferential
