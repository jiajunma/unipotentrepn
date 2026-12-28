import CombUnipotent.Theory.SiegelDistributionFrame

/-! # Triangularity in the adapted Schrödinger coordinates -/

noncomputable section

namespace BMSZ.Theory.SiegelDistribution
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open ClassicalSpace SiegelSeed
open Real (exp)
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] {C : ClassicalSpace V} {D : ClassicalSpace W}
  (P : SiegelSeed.Frame C) (h : C.IsHoweDual D) {n : ℕ}
  (F : Adapted (C.howeSpace D h) n)
open CompactFrame
variable {P h F} {k : K n} (a : Aligned P h F k)

def matrix (F : Adapted (C.howeSpace D h) n) (k : K n)
    (g : C.realGroup) (u : D.realGroup) :=
  (rotate F k).canonical (pair h g u) (show (C.howeSpace D h).d = -1 from rfl)

def decode (F : Adapted (C.howeSpace D h) n) (k : K n) (z : PhaseSpace n) :=
  (rotate F k).vec ((read n).symm z)

theorem matrix_decode (g : C.realGroup) (u : D.realGroup) (z : PhaseSpace n) :
    decode F k ((matrix F k g u).act z) = (pair h g u).val (decode F k z) := by
  obtain ⟨x,rfl⟩ := (read n).surjective z
  rw [matrix,Adapted.canonical_read,decode,decode,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply,Adapted.act_vec]

theorem coordinates_decode (x y : Analysis.Coord n) :
    F.coordinates (U k) (decode F k (x,y)) = inc (Symplectic.join x y) :=
  (F.coordinates (U k)).apply_symm_apply _

include a in
theorem fst_zero (z : PhaseSpace n) :
    z.1 = 0 ↔ Suppressed P.X (decode F k z) := by
  obtain ⟨x,y⟩ := z
  rw [← first_zero a]
  simp only [coordinates_decode]
  constructor
  · intro hx i
    change (x i : ℂ) = 0
    rw [show x = 0 from hx,Pi.zero_apply,Complex.ofReal_zero]
  intro hx
  exact funext fun i ↦ Complex.ofReal_eq_zero.mp (hx i)

include a in
theorem snd_zero (z : PhaseSpace n) :
    z.2 = 0 ↔ Suppressed P.Y (decode F k z) := by
  obtain ⟨x,y⟩ := z
  rw [← last_zero a]
  simp only [coordinates_decode]
  constructor
  · intro hy i
    change (y i : ℂ) = 0
    rw [show y = 0 from hy,Pi.zero_apply,Complex.ofReal_zero]
  intro hy
  exact funext fun i ↦ Complex.ofReal_eq_zero.mp (hy i)

include a in
theorem vertical {g : C.realGroup} (hg : Keeps P.X g) (u : D.realGroup) (x : Analysis.Coord n) :
    (matrix F k g u).b x = 0 := by
  apply (fst_zero a ((matrix F k g u).act (0,x))).mpr
  rw [matrix_decode]
  intro v hv
  change u.val (decode F k (0,x) ((g⁻¹).val v)) = 0
  rw [(fst_zero a (0,x)).mp rfl _ (hg.inv _ hv),map_zero]

include a in
theorem horizontal {g : C.realGroup} (hg : Keeps P.Y g) (u : D.realGroup) (x : Analysis.Coord n) :
    (matrix F k g u).c x = 0 := by
  apply (snd_zero a ((matrix F k g u).act (x,0))).mpr
  rw [matrix_decode]
  intro v hv
  change u.val (decode F k (x,0) ((g⁻¹).val v)) = 0
  rw [(snd_zero a (x,0)).mp rfl _ (hg.inv _ hv),map_zero]

end BMSZ.Theory.SiegelDistribution
