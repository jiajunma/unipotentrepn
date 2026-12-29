import CombUnipotent.LeviExtension.FibreWeight
import CombUnipotent.LeviExtension.FibreOffQuotient

/-! # Generic lengths off the support of a quotient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.StarExact Analysis.QuotientDual
open Module Orbit Orbit.SYD Moment
open scoped Classical

variable {V E F : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup E] [Module (Poly V) E] [AddCommGroup F] [Module (Poly V) F]
  [Module ℂ E] [IsScalarTower ℂ (Poly V) E]
  [Module ℂ F] [IsScalarTower ℂ (Poly V) F]

open Moment.Cycle.Stabilizer.FamilyBounds

variable {xs : DualPart} (O : OrbitRanks V xs)
  {Q : Type} [AddCommGroup Q] [Module (Poly V) Q] [Module.Finite (Poly V) Q]
  (f : E →ₗ[Poly V] F) (q : F →ₗ[Poly V] Q)
  (hf : Function.Injective f) (hex : f.range = q.ker)

include hf hex

/-- At every open point missed by the quotient, the entire generic
length is recovered on the submodule. -/
theorem multiplicity_off_quotient {j} (hj : j ∈ O.points)
    (ho : Moment.point (O.matrix j) ∉ Module.support (Poly V) Q) :
    Weak.multiplicity O E j = Weak.multiplicity O F j := by
  unfold Weak.multiplicity
  exact congrArg (fun u : ℕ → ℤ ↦ ∑ᶠ k, u k) (funext fun k ↦
    congrArg Nat.cast (fibre_rank_off_quotient f q hf hex ho (O.vanish j hj) k))

/-- All open fibre weights are insensitive to such a quotient.
No prescribed bound on the whole middle term is required. -/
theorem weight_off_quotient (ho : ∀ j ∈ O.points,
    Moment.point (O.matrix j) ∉ Module.support (Poly V) Q)
    {W : Type} [CommRing W] (w : SYD.Point → W) :
    fibre_weight O w E = fibre_weight O w F := by
  unfold fibre_weight
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [multiplicity_off_quotient O f q hf hex hj (ho j hj)]

end BMSZ.Theory.LeviExtension
