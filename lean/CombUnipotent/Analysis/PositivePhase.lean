import CombUnipotent.Analysis.PositiveDualPair
import CombUnipotent.Analysis.SymplecticSumMotion
import CombUnipotent.Analysis.HeisenbergNormalize

/-! # The phase discrepancy on a shared oscillator factor -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Symplectic

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {l b c : ℕ}

def Oscillator.phase (A : Oscillator G l) (χ : UnitaryCharacter G) : Oscillator G l where
  atPoint g := (A.atPoint g).rotate (χ.val g) (χ.unit g)
  one u := by
    change χ.val 1 • (A.atPoint 1).op u = _
    rw [map_one,A.one,one_smul]
  mul g h u := by
    change χ.val (g*h) • (A.atPoint (g*h)).op u =
      χ.val g • (A.atPoint g).op (χ.val h • (A.atPoint h).op u)
    rw [map_mul,A.mul,map_smul,mul_smul]
  strong u := χ.cont.smul (A.strong u)

namespace Kernel

variable (A : Orth b c l) (O : Oscillator G l) (B : Oscillator G b) (C : Oscillator G c)

def testPair (g : G) : Model l :=
  identify A (pureTensor ((B.atPoint g).op (Vacuum.vector b))
    ((C.atPoint g).op (Vacuum.vector c)))

theorem testPair_cont : Continuous (testPair A B C) :=
  (identify A).continuous.comp (continuous_pureTensor.comp ((B.strong _).prodMk (C.strong _)))

theorem testPair_self (g : G) : pairing (testPair A B C g) (testPair A B C g) = 1 := by
  rw [testPair,identify_pair,(B.atPoint g).iso,(C.atPoint g).iso,unit,unit,mul_one]

/-- A continuous unitary character, without a splitting normalization on any subgroup. -/
theorem discrepancy (hm : ∀ g, Motion A (O.atPoint g) (B.atPoint g) (C.atPoint g)) :
    ∃ χ : UnitaryCharacter G, ∀ g, Same A O B C (.id G) (.id G) (.id G) g (χ.val g) := by
  obtain ⟨χ,hχ⟩ := scalar_character A O B C (.id G) (.id G) (.id G) hm
  have he (g : G) : χ g = pairing ((O.atPoint g).op (Vacuum.vector l)) (testPair A B C g) := by
    have hh : (O.atPoint g).op (Vacuum.vector l) = χ g • testPair A B C g := by
      rw [← identify_vacuum A]
      exact hχ g _ _
    rw [hh,pairing_wave,map_smul,inner_smul_right,← pairing_wave,testPair_self,mul_one]
  have hc : Continuous χ := by
    simp_rw [show (χ : G → ℂ) = _ from funext he, pairing_wave]
    exact (wave_cont.comp (testPair_cont A B C)).inner (wave_cont.comp (O.strong _))
  have hu (g : G) : ‖χ g‖ = 1 := by
    obtain ⟨z,hz,ho⟩ := (hm g).scalar A _ _ _
    have hz' : Same A O B C (.id G) (.id G) (.id G) g z := ho
    rw [(hχ g).unique hz',hz]
  exact ⟨⟨χ,hc,hu⟩, hχ⟩

end Kernel
end BMSZ.Analysis.Heisenberg
