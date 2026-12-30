import CombUnipotent.Annihilator.DescentCoherent
import CombUnipotent.Annihilator.Numerator

/-! # Least degree from a single nonvanishing witness
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
    {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
    (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)

attribute [local instance] Flag.Roots.centre_input Standards.highest_input

theorem least_moment (w : R.weyl) (k : ℕ) (μ : B.Weight)
    (hn : Z.numerator P c lam w k μ ≠ 0) :
    ∃ d ≤ k, Z.FirstDegree P c lam w d := by
  classical
  have hk : ∃ ν : B.Weight, Z.numerator P c lam w k ν ≠ 0 := ⟨μ, hn⟩
  have hex : ∃ d : ℕ, ∃ ν : B.Weight, Z.numerator P c lam w d ν ≠ 0 := ⟨k, hk⟩
  have hbound : Nat.find hex ≤ k := Nat.find_min' hex hk
  have hzero : ∀ e : ℕ, e < Nat.find hex → ∀ ν : B.Weight, Z.numerator P c lam w e ν = 0 := by
    intro e he ν
    by_contra hne
    exact Nat.find_min hex he ⟨ν, hne⟩
  have hspec : ∃ ν : B.Weight, Z.numerator P c lam w (Nat.find hex) ν ≠ 0 := Nat.find_spec hex
  exact ⟨Nat.find hex,hbound,hzero,hspec⟩

end BMSZ.Counting.Continuation.AV.Standards
