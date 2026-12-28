import CombUnipotent.Analysis.OpenCellRallisDirect

/-! # Transport of both maps of the quaternionic exact sequence -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open OpenCell OpenCell.Compact OpenCell.Induction
open UniformSpace Cutoff OpenCell.Closure OpenCell.Induction.Packing OpenCell.Kernel
open Diagonal.Forms

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

namespace Family
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {k : Cases s xs}

attribute [local instance] StarExact.full_smul

namespace SiegelFactors
variable (P : F.SiegelFactors) {L : Sections R}

theorem residual (M : ScalarSection P.chart (P.ψ (first s)) L)
    (Z : F.Residue (Lower xs))
    (f : (∀ k, F.space k) →L[ℂ] (P.series (first s)).X)
    (p : (P.series (first s)).X →L[ℂ] (∀ r, Z.space r))
    (hi : Function.Injective f)
    (hf : ∀ g u, f (piAct F.action g u) = (P.series (first s)).τ g (f u))
    (hsurj : Function.Surjective p)
    (hk : p.ker = f.range)
    (he : ∀ g w, p ((P.series (first s)).τ g w) = Z.action g (p w)) :
    ∃ (a : (∀ k, F.space k) →L[ℂ] L.X) (b : L.X →L[ℂ] (∀ r, Z.space r)),
      Function.Injective a ∧ (∀ g u, a (piAct F.action g u) = L.τ g (a u)) ∧
      Function.Surjective b ∧ b.ker = a.range ∧ ∀ g w, b (L.τ g w) = Z.action g (b w) := by
  obtain ⟨e,_,ha⟩ := (P.normalized (first s)).identify M
  refine ⟨e.toContinuousLinearMap.comp f,p.comp e.symm.toContinuousLinearMap,
    e.injective.comp hi,?_,hsurj.comp e.symm.surjective,?_,?_⟩
  · intro g u
    change e (f _) = L.τ g (e (f u))
    rw [hf,ha]
  · ext y
    change p (e.symm y) = 0 ↔ ∃ x, e (f x) = y
    change e.symm y ∈ p.ker ↔ _
    rw [hk]
    change (∃ x, f x = e.symm y) ↔ _
    exact ⟨fun ⟨x,hx⟩ ↦ ⟨x,by rw [hx,e.apply_symm_apply]⟩,
      fun ⟨x,hx⟩ ↦ ⟨x,by rw [← hx,e.symm_apply_apply]⟩⟩
  · intro g w
    obtain ⟨z,rfl⟩ := e.surjective w
    change p (e.symm (L.τ g (e z))) = Z.action g (p (e.symm (e z)))
    rw [← ha,e.symm_apply_apply,e.symm_apply_apply,he]

end SiegelFactors

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
