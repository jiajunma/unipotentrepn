import CombUnipotent.Howe.SmoothCharacters

/-!
# The genuine rank-zero line

The metaplectic compact cover contains a nonidentity element over the
identity. In dimension zero the two kernel values specify the entire
continuous character and hence fix its normalization uniquely.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind)
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots

open Analysis.Symplectic.Two
variable {S : ClassicalGroup} (d : S.CoverData)

include d in
theorem deck_nonempty (hm : S.sig.kind = .M) :
    ∃ g : S.G, S.native.defining.data.rep g = 1 ∧ g ≠ 1 := by
  let a := d.standard.mp hm
  let z : CompactLine.cover S.space := ⟨(1,-1),S.space.compactGroup.one_mem,by
    change ((↑(-1 : ℂˣ)) : ℂ) ^ 2 = LinearMap.det (OrthogonalSum.positive S.space 1)
    simp [CompactLine.positive_one]⟩
  obtain ⟨k,hk⟩ := a.equiv.surjective z
  refine ⟨k.val,(a.over k).symm.trans (by rw [hk]; rfl),?_⟩
  intro e
  rw [show k = 1 from Subtype.ext e,map_one] at hk
  have h : (1 : ℂ) = -1 := congrArg (fun x ↦ (x.val.2.val : ℂ)) hk
  norm_num at h

theorem defining_dim (A : ClassicalGroup) : Module.finrank ℂ A.V = A.sig.dim := by
  rw [← A.space.gradingSignature_sum,A.native.matched.signature]
  rfl

variable (hz : S.sig.dim = 0)
include hz

theorem zero_kernel (g : S.G) : S.native.cover.proj g = 1 := by
  have : Subsingleton S.V := Module.finrank_zero_iff.mp ((defining_dim S).trans hz)
  apply S.matrix.rep.injective
  apply Subtype.ext
  ext
  exact Subsingleton.elim _ _

theorem zero_defining (g : S.G) : S.native.defining.data.rep g = 1 := by
  change S.matrix.rep (S.native.cover.proj g) = _
  rw [zero_kernel hz,map_one]
  rfl

include d in
theorem zero_line (hm : S.sig.kind = .M) :
    ∃! χ : UnitaryCharacter S.G, ∀ g, g ≠ 1 → χ.val g = -1 := by
  have k := fun g ↦ ker_compact (zero_defining hz g)
  have s := fun g ↦ d.standard.line.deck hm (zero_defining hz g)
  have : Finite S.G := Set.finite_univ_iff.mp
    (d.finite.subset (fun g _ ↦ zero_kernel hz g))
  let χ : UnitaryCharacter S.G :=
    { val := {
        toFun := d.standard.line.value
        map_one' := d.standard.line.one
        map_mul' := fun g h ↦ d.standard.line.mul g (k g) h (k h) }
      cont := continuous_of_discreteTopology
      unit := fun g ↦ by
        change ‖d.standard.line.value g‖ = 1
        by_cases e : g = 1
        · rw [e,d.standard.line.one,norm_one]
        rw [s g e,norm_neg,norm_one] }
  refine ⟨χ,s,fun ψ h ↦ char_ext fun g ↦ ?_⟩
  by_cases e : g = 1
  · rw [e,map_one,map_one]
  exact (h g e).trans (s g e).symm

theorem zero_sign (hm : S.sig.kind = .M) :
    ∃ g, (zero_line d hz hm).exists.choose.val g = -1 := by
  obtain ⟨g,_,hg⟩ := deck_nonempty d hm
  exact ⟨g,(zero_line d hz hm).exists.choose_spec g hg⟩

end BMSZ.Howe.SmoothTower
