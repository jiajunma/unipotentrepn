import CombUnipotent.Howe.CompactEstimates
import CombUnipotent.Analysis.NativeOscillator
import CombUnipotent.Analysis.NativePositive
import CombUnipotent.Analysis.IntegralTenSmall

/-!
# Real rank zero and arbitrary decay of compact matrix coefficients

A constant positive Cartan vector lifts to every classical cover.
Consequently compactness is equivalent to the empty list of axes.
The seminorms over this compact group work for every real exponent
in Definition 6.5.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Symplectic Heisenberg QuotientDual RadialPolynomial OpenCell
open BMSZ.Howe.CompactSource

theorem compact_iff_rank (A : ClassicalGroup) : CompactSpace A.G ↔ A.sig.rank = 0 := by
  rw [← A.uniform_iff_compact]
  constructor
  · rintro ⟨B,hB⟩
    by_contra hn
    let t : Coord A.sig.rank := fun _ ↦ |B| + 1
    have hp : ∀ i, 0 ≤ t i := fun _ ↦ add_nonneg (abs_nonneg _) zero_le_one
    obtain ⟨g,hg⟩ := A.native.cover.onto (A.native.matched.seed.radial A.matrix t)
    have he : A.native.coord g = t := by
      change A.matrix.coord A.sig A.native.matched.fits (A.native.cover.proj g) = t
      rw [hg]
      exact A.native.matched.seed.coord A.matrix A.native.matched.fits (fun _ _ _ ↦ le_rfl) hp
    let i : Fin A.sig.rank := ⟨0,Nat.pos_of_ne_zero hn⟩
    have hm := hB g i
    rw [he,abs_of_nonneg (hp i)] at hm
    exact ((le_abs_self B).trans_lt (lt_add_one _)).not_ge hm
  · intro hn
    exact ⟨0,fun _ i ↦ (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt) hn).elim⟩

variable {A : ClassicalGroup} {E V : Type} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] {π : A.G →* (E →L[ℂ] E)}
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {σ : A.G →* (V →L[ℂ] V)} {J : Pairing E V} {d : A.CoverData}
  [CompactSpace A.G] (a : Contragredient d π σ J)

include a

theorem Contragredient.compact_tests :
    ∃ (p : Seminorm ℂ E) (q : Seminorm ℂ V), Continuous p ∧ Continuous q ∧
      CoeffBound (coefficients π J) p q (fun _ ↦ 1) := by
  have := a.left.poly
  have := a.right.poly
  have := a.left.count
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have := a.left.complete
  have := frechet_baire E
  exact uniform_tests a.left.strong a.pairing.continuous

theorem Contragredient.compact_bound (η : ℝ) :
    Bounded A.native.geometry A.sig.kind.mult η A.native.profile π J := by
  obtain ⟨p,q,hp,hq,h⟩ := a.compact_tests
  have hr := A.compact_iff_rank.mp inferInstance
  exact ⟨fun _ ↦ 1,p,q,fun _ ↦ one_pos,
    (definition_6_5 A.native.geometry (fun t ↦ (A.native.hc.pos t).le) _).mpr
      ⟨_,bounded_zero_rank hr _ _ _ A.native.hc.pos,fun _ ↦ le_rfl⟩,hp,hq,h⟩

theorem Contragredient.compact_convergent (N : ℝ) :
    Convergent A.native.geometry A.sig.kind.mult (A.sig.kind.nu A.sig.dim)
      N A.native.profile π J :=
  ⟨_,lt_add_one _,a.compact_bound _⟩

theorem Contragredient.compact_overconvergent (S : ClassicalGroup) :
    Overconvergent S A π J :=
  ⟨_,lt_add_one _,a.compact_bound _⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
