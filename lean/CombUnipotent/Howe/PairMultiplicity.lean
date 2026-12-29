import CombUnipotent.Howe.PairCompression

/-!
# Multiplicity one on the family of continuous slices

The first surviving column has the same image for both maps into a
simple target. A singular linear combination on this finite subspace
therefore vanishes on the whole oscillator.
-/

noncomputable section
namespace BMSZ.Theory.GoodCoinvariant.Pair
open BMSZ.Howe

variable {P : Pair} {X U : Action P.source.G} {Y Z : Action P.target.G}
  {N : Submodule ℂ P.W.V} {C : P.Column N}

namespace Slices
variable (b : P.Slices X Y)

theorem same_target (a : P.Slices U Y) (hy : C.finiteTarget Y)
    (hb : b.Nonzero) (ha : a.Nonzero) (sy : Y.Simple) (hnb : b.Kills N) (hna : a.Kills N) :
    LinearMap.range (b.atVector C.v) = LinearMap.range (a.atVector C.v) := by
  obtain ⟨r,hf,hr⟩ := hy
  have hy : C.finiteTarget Y := ⟨r,hf,hr⟩
  exact (b.target_range (C := C) hb sy hnb (b.transfer_target hr) (b.finite_column hy)).symm.trans
    (a.target_range (C := C) ha sy hna (a.transfer_target hr) (a.finite_column hy))

end Slices

theorem BilateralDegrees.multiplicity [SeparatingDual ℂ Y.V]
    (D : P.BilateralDegrees) (hx : X ∈ P.source.cw)
    (sx : X.Simple) (hy : Y ∈ P.target.cw) (sy : Y.Simple) (b a : P.Slices X Y)
    (hb : b.Nonzero) : ∃ c : ℂ, ∀ x w, a.B x w = c • b.B x w := by
  classical
  by_cases ha : a.Nonzero
  · obtain ⟨d, C, hc, hnb, hna, h⟩ := b.first D hb a
    have ex := hc.1 X hx
    have hy' := hc.2 Y hy
    have h₀ : ∃ x, b.atVector C.v x ≠ 0 := by
      rcases h with ⟨x, he⟩ | ⟨x, he⟩
      · exact ⟨x, he⟩
      exact ⟨x, a.same_source b ex hb sx hnb he⟩
    have hr := a.same_target b hy' ha hb sy hna hnb
    have hfin := b.finite_column (C := C) hy'
    obtain ⟨c, x, hn, heq⟩ := singular_combination _ _ hfin h₀ hr.le
    refine ⟨c, fun u w ↦ ?_⟩
    by_contra hne
    let f := a.subMul b c
    have hnf : f.Nonzero := ⟨u, w, sub_ne_zero.mpr hne⟩
    have hfN : f.Kills (P.lower D.piece d) := by
      intro z v hv
      change a.B z v - c • b.B z v = 0
      rw [show a.B z v = 0 from hna z hv, show b.B z v = 0 from hnb z hv, smul_zero, sub_zero]
    exact b.same_source f ex hnf sx hfN (x := x) hn (sub_eq_zero.mpr heq)
  exact ⟨0, fun x w ↦ (Classical.byContradiction fun h ↦ ha ⟨x, w, h⟩).trans
    (zero_smul ℂ (b.B x w)).symm⟩

end BMSZ.Theory.GoodCoinvariant.Pair
