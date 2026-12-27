import CombUnipotent.Analysis.SymplecticPoint
import CombUnipotent.Analysis.DefiningSpectrumChamber

/-! # Polar coordinates in the two defining representations -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Real Weights
open scoped InnerProductSpace

variable {l : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {D : ClassicalSpace W}
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {hd : C.IsHoweDual D}
  {n m c z z' : ℕ} {t : Coord n} {r : Coord m}
open ClassicalSpace Heisenberg

structure Factor (g : C.realGroup) (c z : ℕ) (t : Coord n) where
  k : C.realGroup
  p : C.realGroup
  compact : k.val ∈ C.compactGroup
  eq : g = k * p
  reverse : ∀ x, p.val (C.L (p.val x)) = C.L x
  diag : PositiveDiagonal p (2*c*n+z)
  spec : Spectrum c z t diag.d

theorem factor (R : RootDensity.Signature) (hR : R.Fits C) (g : C.realGroup) :
    ∃ t ∈ R.chamber, Nonempty (Factor g R.copies R.zeroWeights t) := by
  obtain ⟨k,f,hk,hg,_,hi,hf,_⟩ := C.polar_decomposition g
  obtain ⟨P⟩ := hf 1
  have H : finrank ℂ V = 2*R.copies*R.rank + R.zeroWeights := P.dimension R hR
  let B : PositiveDiagonal (f 1) (2*R.copies*R.rank+R.zeroWeights) := H ▸ P
  obtain ⟨t,ht,⟨hs⟩⟩ := B.spectrum (hi 1) R hR
  refine ⟨t,ht,⟨k,f 1,hk,hg,?_,B,hs⟩⟩
  intro x
  have he := hi 1
  rw [mul_inv_eq_iff_eq_mul,eq_inv_mul_iff_mul_eq] at he
  exact congrArg (fun a : C.realGroup ↦ a.val x) he

theorem coords {G : Type*} (R : RootDensity.Signature) (hR : R.Fits C)
    (g : G → C.realGroup) :
    ∃ t : G → Analysis.Coord R.rank, ∀ x, t x ∈ R.chamber ∧
      Nonempty (Factor (g x) R.copies R.zeroWeights (t x)) := by
  exact Classical.axiomOfChoice (fun x ↦ factor R hR (g x))

end BMSZ.Analysis.Symplectic
