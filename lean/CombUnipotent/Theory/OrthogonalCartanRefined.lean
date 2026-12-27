import CombUnipotent.Theory.OrthogonalCartanWeyl

/-! # The split principal character restricted to the actual orthogonal torus -/

noncomputable section

namespace BMSZ.Theory.OrthogonalCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open GenuineCartan (Plane scale)
open ClassicalSpace (Coord orthogonal)
open FineMatrix.RealO (split split_pad pad split_dot split_star)
open scoped Classical ComplexConjugate

open Analysis (Kind)
open GoodUnitary (Slots)
open FineMatrix (Frame)
open Analysis.SectionTen.InductionStep
open FineMatrix.Native (restricted special)
open GenuineCartan (block block_apply)
variable {s : Kind} {n r : ℕ} {b : DualPart} {S : ClassicalGroup} (d : S.CoverData)
    (hm : S.sig.kind ≠ .M) {F : Frame S.space n} (B : Basis F r) (e : Fin n ≃ Slots b)

open FineRefine (minimal factors inclusion)
open GenuineCartan (block_thin upper sorted)

def lift : Torus n →* (restricted S).parabolic F e :=
  (includeH d hm B).codRestrict _ fun a ↦
    ⟨block e a,B.restricts (restricted S) e (projects d hm B a)⟩

theorem image (a : Torus n) :
    (restricted S).levi F e (lift d hm B e a) = block e a :=
  (restricted S).unique F e ((restricted S).levi_restricts F e _)
    (B.restricts (restricted S) e (projects d hm B a))

def refined : Torus n →* minimal (restricted S) F e :=
  (includeH d hm B).codRestrict _ fun a ↦
    (FineRefine.mem_minimal _ _ _ (lift d hm B e a)).mpr (by
      rw [image]; exact block_thin _ _)

theorem inclusion_refined (a : Torus n) :
    inclusion (restricted S) F e (refined d hm B e a) = lift d hm B e a := rfl

theorem refined_factors (a : Torus n) :
    factors (restricted S) F e (refined d hm B e a) = upper e a :=
  Subtype.ext (congrArg (GLUnitary.project b ℝ) (image d hm B e a))

open Orbit
variable {xs : DualPart} {F : Frame S.space (nb xs s)} (B : Basis F (spare s))
    (e : Fin (nb xs s) ≃ Slots (bad xs s)) (h : DualOrbit xs (root s))
    (a : Bad.PAP (badDiagram h) s)

def inducing : Character (nb xs s) :=
  (FineRefine.split (restricted S) h a F e).comp (refined d hm B e)

def permutation (e : Fin (nb xs s) ≃ Slots (bad xs s)) :
    SignedPerm (Fin (nb xs s)) :=
  SignedPerm.permute (e.trans (numbering h a)).symm

theorem inducing_eq :
    inducing d hm B e h a = (SplitVogan.character (splitParam h a)).comp
      (pull (permutation h a e)) := by
  apply MonoidHom.ext
  intro t
  rw [inducing,MonoidHom.comp_apply,FineVogan.refined,FineVogan.ordered,
    MonoidHom.comp_apply,refined_factors,sorted]
  rfl

variable (hs : s = .B ∨ s = .C ∨ s = .D)
include hs

theorem conjugate (a' : Bad.PAP (badDiagram h) s) :
    RealConjugate d hm B (inducing d hm B e h a) (inducing d hm B e h a') ↔
      (SplitVogan.relation s (nb xs s)).r
        (SplitVogan.character (splitParam h a)) (SplitVogan.character (splitParam h a')) := by
  rw [inducing_eq,inducing_eq,comparison d hm B hs]
  let R := SplitVogan.relation s (nb xs s)
  have ho (j : Bad.PAP (badDiagram h) s) :
      R.r (SplitVogan.character (splitParam h j))
        ((SplitVogan.character (splitParam h j)).comp (pull (permutation h j e))) :=
    ⟨_,split_permutations _ _ _,rfl⟩
  exact ⟨fun p ↦ R.trans (ho a) (R.trans p (R.symm (ho a'))),
    fun p ↦ R.trans (R.symm (ho a)) (R.trans p (ho a'))⟩

theorem orbit_iff (a' : Bad.PAP (badDiagram h) s) :
    RealConjugate d hm B (inducing d hm B e h a) (inducing d hm B e h a') ↔ a = a' := by
  rw [conjugate d hm B e h a hs]
  constructor
  · intro he
    apply SplitX.parameter_injective h
    apply SplitVogan.injective s _
    exact @Quotient.sound _ (SplitVogan.relation s _) _ _ he
  rintro rfl
  exact (SplitVogan.relation s _).refl _

end BMSZ.Theory.OrthogonalCartan
