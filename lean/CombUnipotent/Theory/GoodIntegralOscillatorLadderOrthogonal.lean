import CombUnipotent.Theory.GoodIntegralOscillatorLadderCoefficient

/-! # Minimal top-degree representatives modulo a subspace -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Ladder
open Real Finset Module
open Complex (I)
open Moment.Fock
open scoped SchwartzMap
variable {n : ℕ}

theorem component (U : Submodule ℂ (Model n)) [FiniteDimensional ℂ U] (u : Model n) :
    ∃ z ∈ U, ∀ v ∈ U, Heisenberg.pairing v (u-z) = 0 := by
  let W := U.map wave
  have : FiniteDimensional ℂ W := Module.Finite.of_fg
    ((Module.Finite.iff_fg.mp ‹FiniteDimensional ℂ U›).map wave)
  obtain ⟨z,hz,he⟩ := (W.orthogonalProjectionOnto (wave u)).prop
  change wave z = W.starProjection (wave u) at he
  refine ⟨z,hz,fun v hv ↦ ?_⟩
  rw [pairing_wave,map_sub,he]
  exact (W.mem_orthogonal' _).mp (Submodule.sub_starProjection_mem_orthogonal _)
    _ (Submodule.mem_map_of_mem hv)

variable (N : Submodule ℂ (Model n))

def smaller (r : ℕ) := N ⊔ cutoff n r

def lost (r : ℕ) := grade n r ⊓ smaller N r

instance lost_finite (r : ℕ) : FiniteDimensional ℂ (lost N r) :=
  Submodule.finiteDimensional_of_le (show lost N r ≤ grade n r from inf_le_left)

structure Minimal (r : ℕ) (u : Model n) : Prop where
  homogeneous : u ∈ grade n r
  orthogonal : ∀ v ∈ lost N r, Heisenberg.pairing v u = 0

theorem representative {r : ℕ} {u : Model n} (hu : u ∈ cutoff n (r+1)) :
    ∃ x y, Minimal N r x ∧ y ∈ cutoff n r ∧ u-(x+y) ∈ N := by
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨z,hz,he⟩ := component (lost N r) v
  obtain ⟨p,hp,q,hq,eq⟩ := Submodule.mem_sup.mp hz.2
  refine ⟨v-z,w+q,⟨Submodule.sub_mem _ hv hz.1,he⟩,Submodule.add_mem _ hw hq,?_⟩
  rwa [show v+w-(v-z+(w+q)) = p by rw [← eq]; abel]

variable {N}

theorem minimal_unique {r : ℕ} {u v : Model n} (hu : Minimal N r u) (hv : Minimal N r v)
    (he : u-v ∈ smaller N r) : u = v := by
  have hl : u-v ∈ lost N r := ⟨Submodule.sub_mem _ hu.homogeneous hv.homogeneous,he⟩
  apply sub_eq_zero.mp
  apply separates
  have hh (x y z : Model n) : Heisenberg.pairing x (y-z) =
      Heisenberg.pairing x y - Heisenberg.pairing x z := by
    simp only [pairing_wave,map_sub,inner_sub_left]
  rw [hh,hu.orthogonal _ hl,hv.orthogonal _ hl,sub_zero]

end Ladder
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
