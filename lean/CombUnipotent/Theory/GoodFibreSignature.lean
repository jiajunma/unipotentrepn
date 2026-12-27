import CombUnipotent.Theory.GoodOriginColumns

/-! # The kernel-end pieces at the zero matrix -/

noncomputable section

namespace BMSZ.Theory.GoodFibre
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalSpace ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodOrigin
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

variable {S : Stage} (hd : S.sig.dim ≤ 1)

theorem width (S : Stage) (n : ℕ) (a : ℂ) :
    Module.finrank ℂ (S.space.kernelEndPiece 0 n a) =
      if n = 0 then Module.finrank ℂ (S.space.S.eigenspace a) else 0 := by
  have e (j : ℕ) : S.space.kernelEnd 0 (j+1) a = ⊥ := by
    simp [kernelEnd]
  have h := S.space.kernelEndPiece_add_finrank 0 n a
  have h' (j : ℕ) : Module.finrank ℂ (S.space.kernelEnd 0 (j+1) a) = 0 := by
    rw [e]
    simp
  rw [h',Nat.add_zero] at h
  rw [h]
  cases n with
  | zero =>
    have h₀ : S.space.kernelEnd 0 0 a = S.space.S.eigenspace a := by
      rw [S.space.kernelEnd_zero,LinearMap.ker_zero,top_inf_eq]
    rw [h₀,ite_eq_left rfl]
  | succ j => simp [h']

include hd in
theorem value (n : ℕ) :
    Orbit.SYD.value (unsigned S).unmark n = if n = 0 then S.signs else (0,0) := by
  by_cases hb : S.sig.kind = .B
  · have he := odd_dim hd hb
    change S.sig.p + S.sig.q = 1 at he
    by_cases hp : S.sig.p = 0
    · have hq : S.sig.q = 1 := by omega
      cases n <;> simp [unsigned,hb,hp,hq,Stage.signs,Orbit.SYD.value,ILS.unmark]
    · have h₁ : S.sig.p = 1 := by omega
      have h₂ : S.sig.q = 0 := by omega
      cases n <;> simp [unsigned,hb,h₁,h₂,Stage.signs,Orbit.SYD.value,ILS.unmark]
  have he := zero_dim hd hb
  change S.sig.p + S.sig.q = 0 at he
  simp [unsigned,hb,Stage.signs,Orbit.SYD.value,ILS.unmark,
    show S.sig.p = 0 by omega,show S.sig.q = 0 by omega]

include hd in
theorem fits : PolarOrbit.Fits S.space 0 (unsigned S) := by
  apply Graded.fits_iff.mpr
  intro n
  rw [value hd,width,width]
  split
  · exact S.native.matched.signature.symm
  · rfl

theorem typed (S : Stage) : MYD.Typed S.sig.kind (unsigned S) := by
  unfold unsigned
  split
  next hb =>
    split <;> rw [hb] <;> simp [MYD.Typed,MYD.Allowed,RowOK,oddFree,quaternionic]
  exact True.intro

end BMSZ.Theory.GoodFibre
