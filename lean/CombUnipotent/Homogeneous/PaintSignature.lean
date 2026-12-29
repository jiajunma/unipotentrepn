import CombUnipotent.Homogeneous.PaintFibre
import CombUnipotent.Homogeneous.InitialRows

/-! # Signatures and dimensions at every stage of a painting -/

noncomputable section
namespace BMSZ.Homogeneous
open Orbit Orbit.MYD _root_.ILS Analysis.SectionTen
open InductionStep _root_.ACResult _root_.Quaternionic DualPart
open scoped Classical

variable {xs : DualPart} {x : ℕ} {γ : RootType} {τ : PBP} {w : PPSet} {b : Analysis.Kind}

theorem paint_rows (p : Paint xs) :
    ∃ Y, SYD.Typed p.kind Y ∧ SYD.HasShape Y (paintShape p) ∧ SYD.sig Y = p.sign := by
  obtain ⟨z,hz⟩ := Finsupp.support_nonempty_iff.mpr (paint_ne p)
  obtain ⟨E,hT,hp,hs,_⟩ := fibreSpan_support (paint_fibre p) z hz
  exact ⟨E.unmark,hT.signed,hp,hs⟩

theorem paint_dimension (p : Paint xs) :
    p.sign.1 + p.sign.2 = (paintShape p).sum := by
  obtain ⟨Y,_,hp,hs⟩ := paint_rows p
  rw [← hs,SYD.sig_total,hp.size (bvCols_spec (paint_input p)).sorted]

theorem paint_valid (p : Paint xs) : Analysis.RootDensity.Valid p.kind p.sign.1 p.sign.2 := by
  apply Analysis.SectionTen.valid_iff.mpr
  constructor
  · obtain ⟨Y,ht,_,hs⟩ := paint_rows p
    rw [← hs]
    exact ht.signature
  rw [paint_dimension,paintShape,(bvCols_spec (paint_input p)).dimension]
  have hd := shapes_dimension (paint_input p) (wp := ∅)
    (Finset.mem_powerset.mpr (Finset.empty_subset _))
  have ho : oddDimension (Counting.root p.kind) = if p.kind = .B then 1 else 0 := by
    cases p.kind <;> rfl
  rw [ho] at hd
  rw [← hd]
  split <;> omega

theorem paint_empty_shape (p : Paint []) : paintShape p = initialShape p.kind := by
  rw [paintShape]
  cases p.kind <;> rfl

theorem paint_empty_size (p : Paint []) : p.sign.1 + p.sign.2 ≤ 1 := by
  rw [paint_dimension,paint_empty_shape,initialShape]
  split <;> decide

end BMSZ.Homogeneous
