import CombUnipotent.Theory.SiegelDeterminantReflection

/-! # The target determinant cannot occur in the untwisted oscillator -/

noncomputable section

namespace BMSZ.Theory.SiegelDeterminant
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open ClassicalSpace SiegelSeed
variable {S A U R : ClassicalGroup} {l m n : ℕ}
  (d : ClassicalGroup.Diagram S A U R l m n)
  (he : R.space.ε = 1) (hd : R.space.d = 1)
  (h : finrank ℂ S.V < finrank ℂ (Fock.P R.space))

include he hd h

theorem fixes (a : Point n) : ∃ k : R.native.K, Fock.full (rep R k.val) = -1 ∧
    (d.ambient.atPoint (k.val,1)).sym a = a := by
  obtain ⟨x,t,rfl⟩ := point_surj a
  let F := d.D₀.basis
  obtain ⟨g,hg,hs,hf⟩ := reflection he hd h (F.fixed x) d.D₀.howe
  obtain ⟨k,hk⟩ := R.onto g
  have hm : k ∈ R.native.K := by
    change (R.native.defining.data.rep k).val ∈ R.space.compactGroup
    rw [hk]
    exact hg
  refine ⟨⟨k,hm⟩,?_,?_⟩
  · change Fock.full (R.native.defining.data.rep k) = -1
    rw [hk]
    exact hs
  have hv : F.act (pair d.D₀.howe g 1) x = x := by
    apply F.injective
    rw [F.act_vec]
    exact hf
  change (d.ambient.atPoint (k,1)).sym (point x t) = _
  have hi := d.D₀.implements (k,1) x t
  simp only [map_one,hk] at hi
  exact hi.trans (congrArg (fun y ↦ point y t) hv)

theorem absent (hw : ∀ k : R.native.K, vacuum d k.val = 1) (v : Model n)
    (hv : ∀ k : R.native.K, Fock.full (rep R k.val) = -1 →
      (d.ambient.atPoint (k.val,1)).op v = -v) : v = 0 := by
  apply vanishes
  intro a
  obtain ⟨k,hk,ha⟩ := fixes d he hd h a
  refine ⟨_,ha,?_,hv k hk⟩
  have h := (Fock.vacuum_line d.D₀ (h := k.val) (g := 1) k.prop
    (Kernel.compact _).one_mem).1
  rw [h,show d.ambient.vacuum (k.val,1) = 1 from hw k,one_smul]

end BMSZ.Theory.SiegelDeterminant
