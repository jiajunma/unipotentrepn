import CombUnipotent.Theory.GenuineCartanNative

/-! # Restriction of the actual genuine principal character to the split Cartan -/

noncomputable section

namespace BMSZ.Theory.GenuineCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open scoped Classical

open GoodUnitary (Slots)
open FineMatrix (Frame)
open Analysis.SectionTen.InductionStep
open FineMatrix.Native (full character)
variable {n : ℕ} {b : DualPart} {S : ClassicalGroup} (d : S.CoverData)
    (hm : S.sig.kind = .M) {F : Frame S.space n} {e : Fin n ≃ Slots b}
    (B : Basis F) (u : (full S).Lift F e (character S d))

open FineRefine (minimal factors inclusion)

/-- The entire covered torus lands in the refined flag. -/
def refined : group n →* minimal (full S) F e :=
  (model d hm B u).includeH.codRestrict _ fun t ↦
    (FineRefine.mem_minimal _ _ _ ((native d hm B u).lift t)).mpr (by
      rw [image]; exact block_thin _ _)

theorem inclusion_refined (t : group n) :
    inclusion (full S) F e (refined d hm B u t) = (native d hm B u).lift t := rfl

theorem refined_factors (t : group n) :
    factors (full S) F e (refined d hm B u t) = upper e (torus n t) :=
  Subtype.ext (congrArg (GLUnitary.project b ℝ) (image d hm B u t))

open Orbit
variable {xs : DualPart} {F : Frame S.space (nb xs .M)}
    {e : Fin (nb xs .M) ≃ Slots (bad xs .M)} (B : Basis F)
    (u : (full S).Lift F e (character S d)) (h : DualOrbit xs (root .M))
    (a : Bad.PAP (badDiagram h) .M)

/-- The genuine character read directly on the full series, before
the separate choice of order used to write the strings. -/
def inducing : group (nb xs .M) →* ℂ :=
  (FineRefine.genuineSplit h a u).comp (refined d hm B u)

def permutation (e : Fin (nb xs .M) ≃ Slots (bad xs .M)) :
    SignedPerm (Fin (nb xs .M)) :=
  SignedPerm.permute (e.trans (numbering h a)).symm

theorem inducing_eq :
    inducing d hm B u h a = twist ((SplitVogan.character (splitParam h a)).comp
      (pull (permutation h a e))) := by
  apply MonoidHom.ext
  intro t
  rw [inducing,MonoidHom.comp_apply,FineVogan.genuine,inclusion_refined,
    FineVogan.ordered,MonoidHom.comp_apply,refined_factors,sorted]
  exact congrArg (fun z ↦ z * SplitVogan.character (splitParam h a)
    (pull (permutation h a e) (torus _ t))) ((native d hm B u).root_lift t)

/-- Numbering the blocks differently on the two sides does not change
the test by actual conjugation. -/
theorem conjugate (a' : Bad.PAP (badDiagram h) .M) :
    (model d hm B u).Conjugate (inducing d hm B u h a) (inducing d hm B u h a') ↔
      (SplitVogan.relation .M (nb xs .M)).r
        (SplitVogan.character (splitParam h a)) (SplitVogan.character (splitParam h a')) := by
  rw [inducing_eq,inducing_eq,comparison]
  let R := SplitVogan.relation .M (nb xs .M)
  have ho (j : Bad.PAP (badDiagram h) .M) :
      R.r (SplitVogan.character (splitParam h j))
        ((SplitVogan.character (splitParam h j)).comp (pull (permutation h j e))) :=
    ⟨_,Subgroup.mem_top _,rfl⟩
  exact ⟨fun p ↦ R.trans (ho a) (R.trans p (R.symm (ho a'))),
    fun p ↦ R.trans (R.symm (ho a)) (R.trans p (ho a'))⟩

theorem orbit_iff (a' : Bad.PAP (badDiagram h) .M) :
    (model d hm B u).Conjugate (inducing d hm B u h a) (inducing d hm B u h a') ↔ a = a' := by
  rw [conjugate]
  constructor
  · intro he
    apply SplitX.parameter_injective h
    apply SplitVogan.injective .M _
    exact @Quotient.sound _ (SplitVogan.relation .M _) _ _ he
  rintro rfl
  exact (SplitVogan.relation .M _).refl _

end BMSZ.Theory.GenuineCartan
