import CombUnipotent.Theory.SectionKernel

/-! # A determinant-minus-one residual element in both two-sheeted cases -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.QuotientDual Analysis.OpenCell Filter Topology
open InducedUnitary MeasureTheory

namespace SmoothInduction
variable {G H M L : Type} [Group G] [Group H] [Group M] [Group L]
open Analysis.SectionTen Analysis.Polar.Lie

theorem residual_reflection {S : Stage} (ht : twists S.rows S.sig.kind = 2) :
    ∃ g : S.G, Central.det S g = -1 := by
  rw [twists] at ht
  split at ht
  · next h =>
    rcases h with hk|⟨hk,hn⟩
    · have hp : 0 < Module.finrank ℂ S.V := by
        rw [← S.space.gradingSignature_sum,S.native.matched.signature]
        change 0 < S.sig.dim
        have h := Analysis.ActualMargins.dim_parity S.sig
        rw [ite_eq_left hk] at h
        omega
      obtain ⟨d,_,_,he⟩ := S.space.real_reflection
        (by rw [S.native.matched.eps]; simp [sign,Analysis.Polar.Lie.diagonal,hk])
        (by rw [S.native.matched.d]; simp [grading,hk]) hp
      obtain ⟨u,hu⟩ := S.matrix.rep.surjective d
      obtain ⟨g,hg⟩ := S.native.cover.onto u
      exact ⟨g,by rw [Central.det,hg,hu,he]⟩
    · exact Central.det_orthogonal hk hn
  · contradiction

theorem smaller_reflection {s : Kind} {z : Signs} {T : Tower} {C : Charts T}
    {S : Stage} (u : Position C S s z) (χ : T.G s z →* ℂ)
    (h : ∀ g, χ (u.group g) = Central.det S g) (ht : twists S.rows s = 2) :
    ∃ g, χ g = -1 := by
  rw [← u.kind] at ht
  obtain ⟨g,hg⟩ := residual_reflection ht
  exact ⟨u.group g,(h g).trans hg⟩

end SmoothInduction

end BMSZ.Theory
