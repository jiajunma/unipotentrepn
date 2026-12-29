import CombUnipotent.Homogeneous.PaintSignature

/-! # The initial value on the extended painting parameters -/

noncomputable section
namespace BMSZ.Homogeneous
open Orbit Orbit.MYD _root_.ILS Analysis.SectionTen
open InductionStep _root_.ACResult _root_.Quaternionic DualPart
open scoped Classical

variable {xs : DualPart} {x : ℕ} {γ : RootType} {τ : PBP} {w : PPSet} {b : Analysis.Kind}

theorem ordinary_origin (he : τ.depth = 0) (w : PPSet) :
    (τ.cycle w).realize = originCycle (ordinary τ.γ) τ.signature := by
  have hs := PBP.empty_signature he
  rw [τ.cycle_empty w he]
  cases e : τ.γ <;> rw [e] at hs <;>
    simp [PBP.tag,ordinary,AC.base,ACResult.realize,originCycle,MYD.generator] at hs ⊢ <;>
    simp [hs]

theorem star_origin {Y : SYD} (hk : b ≠ .B) (hp : SYD.HasShape Y []) :
    putMarks (SYD.basis Y) = originCycle b (SYD.sig Y) := by
  have he : (SYD.sig (positive Y).unmark).1 + (SYD.sig (positive Y).unmark).2 = 0 := by
    rw [positive_unmark,SYD.sig_total,hp.size List.Pairwise.nil.sortedGE]
    rfl
  rw [putMarks_basis,MYD.generator,marks_zero he,originCycle,ite_eq_right hk]
  rfl

theorem paint_origin (p : Paint []) : p.cycle = originCycle p.kind p.sign := by
  cases p with
  | plain _ _ h ht => exact ordinary_origin (empty_depth h ht) _
  | symp h _ => exact False.elim (by have := h.length_C rfl; simp at this)
  | orth h t =>
    rw [Paint.cycle,markedD_eq,Paint.kind,Paint.sign,← (fixed_D h).signature t]
    exact star_origin (by decide) ((fixed_D h).valid t).2

end BMSZ.Homogeneous
