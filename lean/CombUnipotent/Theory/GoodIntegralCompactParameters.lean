import CombUnipotent.Theory.GoodIntegralCompactExistence
import CombUnipotent.Theory.SiegelCharacterSelection

/-! # All normalized models for the flag and their common indexing -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology ContDiff
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R}

/-- The complete list of normalized factors, with the compact picture
constructed from its derivative graph. -/
def factors (u : F.Coordinates k) (hn : 0 < R.sig.dim) (h : SiegelCharacter.Seed u) :
    F.SiegelFactors :=
  SiegelCharacter.fromSections u hn h (fun ψ hψ ↦ normalized u ψ hψ.continuous)

theorem factors_complete (hn : 0 < R.sig.dim) (h : SiegelCharacter.Seed u) :
    u.frame.native.Natural ψ ↔ ∃! i, (factors u hn h).ψ i = ψ :=
  SiegelCharacter.indexed (factors u hn h) ψ

def flag (P : F.SiegelFactors) : Σ k, F.Coordinates k := ⟨P.k,P.chart⟩

/-- Equality of the flag allows a permutation of the two orthogonal
characters. No compatibility of the underlying function spaces is needed. -/
theorem match_parameters (P Q : F.SiegelFactors) (e : flag P = flag Q) :
    ∃ σ : Characters s ≃ Characters s, ∀ i,
      Nonempty (ScalarSection P.chart (P.ψ i) (Q.series (σ i))) := by
  obtain ⟨a,b,h,f,g,L,t⟩ := P
  obtain ⟨a',b',h',f',g',L',t'⟩ := Q
  obtain ⟨he,hb⟩ := Sigma.mk.inj e
  change a = a' at he
  change HEq b b' at hb
  subst a'
  have hbb : b = b' := eq_of_heq hb
  subst b'
  let V : F.SiegelFactors := ⟨a,b,h',f',g',L',t'⟩
  have hc (i : Characters s) : ∃ j, h' j = h i :=
    (SiegelCharacter.complete V (f i)).exists
  choose j hj using hc
  have hi : Function.Injective j := fun x y e ↦ g (by rw [← hj,← hj,e])
  refine ⟨Equiv.ofBijective j hi.bijective_of_finite,fun i ↦ ?_⟩
  change Nonempty (ScalarSection b (h i) (L' (j i)))
  rw [← hj]
  exact ⟨t' _⟩

end Directional

end BMSZ.Theory.GoodIntegral
