import CombUnipotent.Theory.GoodIntegralOscillatorCWLocalSchur

/-! # Closed subspaces and Hausdorff quotients preserve the finite length bound -/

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


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open SiegelResidual

open WavefrontRow.Incidence.Germs.Column
namespace LocalImage

variable {D : LocalData} [LocalAssumptions D] (r : characters R ∈ D.characters R.G)
  (a : Object R A) (b : Object R B) (sa : A.Simple)
  (f : A.V →L[ℂ] B.V) (e : A.Intertwines B f)

variable {M : Submodule ℂ A.V} {l n : ℕ}

theorem sub_chain (c : IsClosed (M : Set A.V)) (s : Stable A M)
    (h : Chain (operators (cut A M s)) ⊥ ⊤ n) : Chain (operators A) ⊥ M n := by
  have hc : IsClosedMap M.subtypeL := c.isClosedEmbedding_subtypeVal.isClosedMap
  have hj : Function.Injective M.subtypeL := fun _ _ he ↦ Subtype.ext he
  have he : (cut A M s).Intertwines A M.subtypeL := fun _ _ ↦ rfl
  have hh := Sharp.chain_map (u := operators A) M.subtypeL hj hc he h
  have hr : M.subtypeL.toLinearMap.range = M := Submodule.range_subtype M
  change Chain (operators A) ⊥ (Submodule.map M.subtypeL.toLinearMap ⊤) n at hh
  rwa [Submodule.map_top,hr] at hh

theorem cut_bound (c : IsClosed (M : Set A.V)) (s : Stable A M)
    (h : AtMost (operators A) l) : AtMost (operators (cut A M s)) l := by
  intro n hn
  obtain ⟨k,hk,hk',_⟩ := SiegelLength.extend (sub_chain c s hn) (top_closed A) le_top
  exact hk'.trans (h k hk)

theorem length (a : Object R A) (h : AtMost (operators A) l) :
    GoodCoinvariant.Length (category R) A := by
  induction l generalizing A with
  | zero =>
    rcases subsingleton_or_nontrivial A.V with hs|hn
    · exact .zero hs
    exact ((Nat.lt_irrefl 0) (nonzero_width h)).elim
  | succ l ih =>
    rcases subsingleton_or_nontrivial A.V with hs|hn
    · exact .zero hs
    obtain ⟨N,s,u⟩ := last_proper h
    have p := a.sub N s.1 s.2
    refine .step p a (a.quotient N s.1 s.2) (exact_cut s.1 s.2)
      (simple_quotient s.1 s.2 u) (ih p ?_)
    exact fun _ hn ↦ Nat.le_of_succ_le_succ
      (h _ ((sub_chain s.1 s.2 hn).step u.1 (top_closed A)))

end LocalImage
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
