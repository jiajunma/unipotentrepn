import CombUnipotent.Analysis.NativeRallisStarLift

/-! # The lower quotient has dense image without character independence -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open OscillatorChoice.Rallis Family Family.SiegelFactors OpenCell OpenCell.Compact
open StarExact.IntegralTests Topology
open CW.Images SiegelFrobenius
open scoped Classical

attribute [local instance] Two.model_poly QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open Diagonal.Forms SiegelResidual
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large

variable (P : SiegelProblem)
  (Z : P.family.Residue (Lower P.xs)) {L : Sections P.R} (B : Dual P.factors L)
  (e : ∀ r, SiegelResidual.Image P.factors Z B r)
  {T : Set (P.R.G → ℂ)} (c : ∀ j, SmoothDual Z j T)
  (p : ∀ j, SiegelResidual.Projection P.factors Z B j (c j)
    (e (SiegelResidual.reverse j)))
  (hc : P.s = .Cstar) (hm : SignsMatch Z) (hs : SiegelResidual.Simple Z)
include hc hm hs

theorem lower_single_dense (j : Lower P.xs) (v : Z.space j) :
    Pi.single j v ∈ (SiegelResidual.quotient P.factors Z B c e p).range.topologicalClosure := by
  let N := Exact.ann P Z B e {SiegelResidual.reverse j}
  let M := N.map (p j).map.toLinearMap
  have hn := Exact.ann_sub P Z B e {SiegelResidual.reverse j}
  have hi (g) : Set.MapsTo (SiegelResidual.row Z j g) (M : Set _) M := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,hn.2 g _ hx,(p j).equivariant g x⟩
  have ht : M.topologicalClosure = ⊤ := by
    apply (hs j _ (Submodule.isClosed_topologicalClosure M)
      (fun g _ hy ↦ (hi g).closure (SiegelResidual.row Z j g).continuous hy)).resolve_left
    intro hz
    have hl : Exact.ann P Z B e ∅ < N :=
      Exact.ann_strict P Z B e (SiegelPowers.smaller P hc Z hm)
        (Finset.ssubset_insert (Finset.notMem_empty _))
    apply hl.not_ge
    intro x hx
    rw [← Exact.kernel P Z B e c p]
    change SiegelResidual.quotient P.factors Z B c e p x = 0
    have hx' : (p j).map x ∈ M.topologicalClosure :=
      Submodule.le_topologicalClosure _ ⟨x,hx,rfl⟩
    rw [hz,Submodule.mem_bot] at hx'
    rw [Exact.singleton P Z B e c p j x hx,hx',Pi.single_zero]
  let ι := ContinuousLinearMap.single ℂ Z.space j
  have ha : Set.MapsTo ι (M : Set _) (SiegelResidual.quotient P.factors Z B c e p).range := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,Exact.singleton P Z B e c p j x hx⟩
  have hv : v ∈ M.topologicalClosure := by rw [ht]; exact Submodule.mem_top
  exact ha.closure ι.continuous hv

theorem lower_dense : DenseRange (SiegelResidual.quotient P.factors Z B c e p) := by
  intro x
  change x ∈ (SiegelResidual.quotient P.factors Z B c e p).range.topologicalClosure
  rw [← Finset.univ_sum_single x]
  exact Submodule.sum_mem _ fun j _ ↦ lower_single_dense P Z B e c p hc hm hs j _

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
