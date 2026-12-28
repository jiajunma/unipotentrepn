import CombUnipotent.Theory.SiegelCasimirLocal

/-! # The two neighbour inclusions in the full section model -/

noncomputable section

namespace BMSZ.Theory.SiegelCasimir
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelBarrier SiegelSteps
variable {n : ℕ} {b : Bool} {x y : Fin n → ℕ} {i : Fin n}

variable {R : ClassicalGroup} {L : Sections R} {χ : R.native.K →* ℂ}
  {V W U : Submodule ℂ L.X} {f g : Module.End ℂ L.X}

variable {D : Components L χ} {A : Operators D b}

namespace Compact
variable (H : Compact A n)

theorem descend (hx : Antitone x) (hi : 0 < x i) (hy : Antitone (down x i))
    (hv : TypeOf L χ V) (hh : H.full x V) :
    ∃ W, TypeOf L χ W ∧ H.full (down x i) W ∧
      Coefficient L V W (lowerRate b x i) ∧ Coefficient L W V (returnRate x i) := by
  obtain ⟨S,hs,ht,hl,a,c,rfl⟩ := hh
  obtain ⟨T,hu,hk,hm,h₁,h₂⟩ := H.tensor x hx i hi hy S hs ht hl
  have hn := D.flip hu (D.change hu hk.nonzero hv.nonzero)
  have hw := image hk (D.equivariant a (-c)) hn
  have hd := A.transfer a c h₁
  have hr := A.transfer a (-c) h₂
  rw [neg_neg] at hr
  refine ⟨_,hw,⟨T,hu,hk,hm,a,-c,rfl⟩,coefficient hn ?_ _,coefficient hv.nonzero ?_ _⟩
  · apply A.enters hv (A.copy (H.value _ _ hl)) (A.copy (H.value _ _ hm)) hd
    rw [back b hi]
    exact mul_ne_zero (by split <;> norm_num) (rates b hi).1
  apply A.enters hw (A.copy (H.value _ _ hm)) (A.copy (H.value _ _ hl)) hr
  rw [up b hi]
  exact mul_ne_zero (by norm_num) (rates b hi).2

def localTypes : SiegelSteps.Local L χ n b where
  label := H.full
  classify := fun _ ↦ H.decompose
  constant := fun _ ↦ H.origin
  lower := fun _ hx _ hi hy _ ↦ H.descend hx hi hy

end Compact

end BMSZ.Theory.SiegelCasimir
