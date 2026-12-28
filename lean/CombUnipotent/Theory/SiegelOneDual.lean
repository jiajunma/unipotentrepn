import CombUnipotent.Theory.SiegelOneSchur

/-! # The dual of a compact type from its point evaluations -/

noncomputable section

namespace BMSZ.Theory.SiegelOne
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator
open SiegelGraph
open SiegelBlock
open SiegelLength
open SiegelWitt
open SiegelRotation
open GoodIntegral.Directional Filter Topology
open scoped ContDiff
open SiegelMinor
open SiegelTranslate

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ}


variable {χ : R.native.K →* ℂ} {V : Submodule ℂ L.X}
    {f g : End ℂ L.X} {C : Components L χ}

variable (hv : TypeOf L χ V) (hf : Equivariant L χ f)
    (hg : Equivariant L χ g) (hn : V.map f ≠ ⊥)

variable (S : ScalarSection u ψ L)

/-- Right and left compact translations on one graph component. -/
structure Sides (C : Components L χ) where
  support : ∀ v ∈ C.primary, ∀ a, χ a ≠ 1 → S.compact v a = 0
  side : R.native.K → R.native.K
  inside : ∀ a, χ a = 1 → χ (side a) = 1
  same : ∀ a v, S.compact v (side a) = S.compact v a
  left : ∀ t, χ t = 1 → ∃ j, χ j = 1 ∧
    ∀ a v, S.compact v (t * side a) = S.compact v (a * j)

def ev (V : Submodule ℂ L.X) (f : End ℂ L.X) (a : R.native.K) : Dual ℂ V :=
  ((ContinuousMap.evalCLM ℂ a).comp S.compact).toLinearMap.comp (f.domRestrict V)

def evaluations (χ : R.native.K →* ℂ) (V : Submodule ℂ L.X) (f : End ℂ L.X) :
    Submodule ℂ (Dual ℂ V) :=
  Submodule.span ℂ {φ | ∃ a, χ a = 1 ∧ φ = ev S V f a}

variable {S} (D : Sides S C) (h₁ : V.map f ≤ C.primary)

include D h₁ hv hf hn in
theorem Sides.full : evaluations S χ V f = ⊤ := by
  let := hv.finite
  let W := evaluations S χ V f
  let t : V →ₗ[ℂ] Dual ℂ W := W.dualRestrict.comp (Dual.eval ℂ V)
  have ht : Function.Injective t := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v he
    apply faithful hv hf hn
    apply S.inj
    ext1 a
    rw [map_zero,map_zero]
    by_cases ha : χ a = 1
    · have ha' : ev S V f a ∈ W := Submodule.subset_span ⟨a,ha,rfl⟩
      exact DFunLike.congr_fun he ⟨ev S V f a,ha'⟩
    exact D.support _ (h₁ (Submodule.mem_map_of_mem v.prop)) _ ha
  have h := LinearMap.finrank_le_finrank_of_injective ht
  rw [Subspace.dual_finrank_eq] at h
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  rw [Subspace.dual_finrank_eq]
  exact h

end BMSZ.Theory.SiegelOne
