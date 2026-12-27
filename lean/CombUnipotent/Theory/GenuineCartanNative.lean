import CombUnipotent.Theory.GenuineCartanBasis

/-! # The actual metaplectic group supplies the covered Cartan -/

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

/-- Apply the construction to the project's actual matrix group, compact
double cover and character over the chosen block parabolic. -/
def native : Data (full S).compact ((full S).parabolic F e) n where
  matrix := B.coordinate.toMonoidHom.comp (full S).act
  onto := by
    intro g
    obtain ⟨v,hv⟩ := S.native.cover.onto (S.matrix.rep.symm (B.coordinate.symm g))
    exact ⟨v,by
      change B.coordinate (S.matrix.rep (S.native.cover.proj v)) = _
      rw [hv,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]⟩
  maximal v hv := maximal B.u B.hJ B.hL B.hB ((full S).act v) hv
  diagonal v a hv := ⟨block e a,B.restricts (full S) e hv⟩
  line := character S d
  central := by
    obtain ⟨k,hk,hc⟩ := FineMatrix.Native.deck S d hm
    refine ⟨k,?_,hc⟩
    change B.coordinate ((full S).act _) = _
    rw [hk,map_one]
  separate x y hg := FinePhase.compact_ext S d hm x y (B.coordinate.injective hg)
  root := (GLUnitary.chi _).comp u.map
  signs h a ha := by
    have he := (full S).unique F e ((full S).levi_restricts F e h)
      (B.restricts (full S) e (a := a) ha)
    rw [MonoidHom.comp_apply,GLUnitary.chi_square,u.over,he,block_det]
  agree h k he := by
    let l : ((full S).parabolic F e).comap (full S).compact.subtype :=
      ⟨k,show k.val ∈ (full S).parabolic F e by rw [← he]; exact h.property⟩
    have hv : h = FineSections.toParabolic _ _ l := Subtype.ext he
    rw [hv]
    exact u.phase l

def model : Presentation (full S).compact n := (native d hm B u).presentation

theorem comparison (χ ψ : Character n) :
    (model d hm B u).Conjugate (twist χ) (twist ψ) ↔ (SplitVogan.relation .M n).r χ ψ :=
  (model d hm B u).comparison χ ψ

theorem image (t : group n) :
    (full S).levi F e ((native d hm B u).lift t) = block e (torus n t) :=
  (full S).unique F e ((full S).levi_restricts F e _)
    (B.restricts (full S) e ((native d hm B u).matrix_lift t))

end BMSZ.Theory.GenuineCartan
