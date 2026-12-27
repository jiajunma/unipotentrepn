import CombUnipotent.Cayley.Compatible

/-! # The sl₂ basis with raising element X and diagonal Cartan action -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace Sl

def Z := mat 0 (-I) I
def Y := mat (1/4) (-I/4) (-I/4)

theorem xy : ⁅X,Y⁆ = Z := by
  rw [X,Y,Z,bracket]
  apply ext3 <;> simp [mat] <;> ring_nf

theorem zx : ⁅Z,X⁆ = (2:ℂ) • X := by
  rw [Z,X,bracket]
  apply ext3 <;> simp [mat]
  ring_nf

theorem zy : ⁅Z,Y⁆ = -(2:ℂ) • Y := by
  rw [Z,Y,bracket]
  apply ext3 <;> simp [mat] <;> ring_nf
  norm_num [I_sq]

theorem coordinates (a b c : ℂ) : mat a b c =
    (I*(b-c)/2) • Z + (a/2 - I*(b+c)/4) • X + (2*a + I*(b+c)) • Y := by
  apply ext3 <;> simp [X,Y,Z,mat] <;> ring_nf <;> norm_num [I_sq]

theorem theta_Z : theta Z = Z := by simp [theta,Z,mat]
theorem theta_X : theta X = -X := by apply ext3 <;> simp [theta,X,mat]
theorem theta_Y : theta Y = -Y := by apply ext3 <;> simp [theta,Y,mat]

end Sl

end BMSZ.Cayley
