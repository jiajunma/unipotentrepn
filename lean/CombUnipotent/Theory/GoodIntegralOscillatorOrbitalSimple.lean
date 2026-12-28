import CombUnipotent.Theory.GoodIntegralOscillatorOrbitalRows
import CombUnipotent.Theory.SiegelBoundaryLower

/-! # Admissibility and Howe finiteness from a single nonzero flag functional -/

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


namespace Orbital
open ClassicalGroup.Family SiegelFrobenius
variable {S A U R : ClassicalGroup} {l m n : ℕ} {d : ClassicalGroup.Diagram S A U R l m n}
  {D : SiegelSeed.Frame R.space} {r κ : ℕ}
  (h : Appears S.sig A.sig U.sig r κ) (ph : d.Phases)

variable {H : Subgroup R.G} {α : H →* ℂ}
  (T : Distribution d (UnitaryCharacter.trivial _) α)
  (hd : ∀ g : R.G, ∃ p : H, ∃ k, g = p.val * R.native.K.subtype k)
  (hi : Positive.Irreducible (trivialFull d.ambient))

def functional : Functional d.ambient := ⟨T.eval,T.invariant⟩

theorem covariant : (functional T).Covariant α := by
  intro p v
  have ht := T.stabilizer p v
  change T.eval ((1:ℂ) • (Symplectic.target d.ambient).act p.val v) = _ at ht
  rwa [one_smul] at ht

include T hd hi in
theorem separated : Function.Injective (functional T).view := by
  let E := functional T
  apply (LinearMap.ker_eq_bot (f := E.view.toLinearMap)).mp
  rcases hi E.view.ker E.view.isClosed_ker
      (fun g x hx ↦ E.stable (covariant T) hd g x hx) with he|he
  · exact he
  have hv : E.view (proj (Symplectic.source d.ambient) (Vacuum.vector n)) = 0 :=
    show _ ∈ E.view.ker from he.symm ▸ Submodule.mem_top
  have hz := DFunLike.congr_fun hv 1
  rw [E.apply,Subgroup.coe_one,map_one] at hz
  exact (T.detects hz).elim

include hi in
theorem proper (Y : Invariant (residual d.ambient))
    (hY : Y < whole (residual d.ambient)) : Y.val = ⊥ :=
  (hi Y.val Y.prop.1 Y.prop.2).resolve_right (proper_iff.mp hY)

include hi in
theorem finite_length : ACC (residual d.ambient) := by
  refine ⟨fun Y ↦ Acc.intro Y fun V hV ↦ Acc.intro V fun W hW ↦ ?_⟩
  change Y < V at hV
  change V < W at hW
  have he := proper hi V (lt_of_lt_of_le hW (show W.val ≤ ⊤ from le_top))
  exact ((not_lt_of_ge (show V.val ≤ Y.val from he.symm ▸ bot_le)) hV).elim

include hi in
theorem unique : Howe (residual d.ambient) := by
  intro Y V hY hV
  exact Subtype.ext ((proper hi _ hY.1).trans (proper hi _ hV.1).symm)

include T hd hi in
theorem finite_howe : FiniteHowe d.ambient :=
  ⟨finite_length hi,(functional T).multiplicity (separated T hd hi),unique hi⟩

end Orbital
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
