import CombUnipotent.Orbit.NeutralTriple
import CombUnipotent.Orbit.JordanSimilarity
import CombUnipotent.Analytic.Basic

/-! # Coordinates on the chosen complex Jordan strings -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan BMSZ.Orbit.StringSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The head of each string occupies its last slot. -/
abbrev ChainSpace (H : ℕ → Submodule ℂ V) (m : ℕ) :=
  ∀ i : Fin m, Fin (i.val + 1) → H i.val

/-- Extend a map on the head space along one string of length n+1. -/
def chainRow (U : Module.End ℂ W) (g : V →ₗ[ℂ] W) (n : ℕ) :
    (Fin (n + 1) → V) →ₗ[ℂ] W :=
  LinearMap.lsum ℂ (fun _ : Fin (n + 1) ↦ V) ℂ
    (fun i ↦ (U ^ i.rev.val).comp g)

/-- Extend arbitrary maps on the heads to a map out of the product of strings. -/
def chainExtension (H : ℕ → Submodule ℂ V) (m : ℕ) (U : Module.End ℂ W)
    (g : ∀ i : Fin m, H i.val →ₗ[ℂ] W) : ChainSpace H m →ₗ[ℂ] W :=
  LinearMap.lsum ℂ (fun i : Fin m ↦ Fin (i.val + 1) → H i.val) ℂ
    (fun i ↦ chainRow U (g i) i.val)

/-- Assemble vectors in the original space using powers of the specified operator. -/
def chainSynthesis (H : ℕ → Submodule ℂ V) (m : ℕ) (T : Module.End ℂ V) :
    ChainSpace H m →ₗ[ℂ] V :=
  chainExtension H m T fun i ↦ (H i.val).subtype

/-- Insert one string into the product. -/
def chainInclude (H : ℕ → Submodule ℂ V) (m : ℕ) (i : Fin m) :
    (Fin (i.val + 1) → H i.val) →ₗ[ℂ] ChainSpace H m :=
  LinearMap.single ℂ (fun j : Fin m ↦ Fin (j.val + 1) → H j.val) i

/-- Stringwise raising operator. -/
def chainShift (H : ℕ → Submodule ℂ V) (m : ℕ) : Module.End ℂ (ChainSpace H m) :=
  LinearMap.piMap fun i : Fin m ↦ shift (V := H i.val) i.val

/-- Stringwise neutral operator. -/
def chainWeight (H : ℕ → Submodule ℂ V) (m : ℕ) : Module.End ℂ (ChainSpace H m) :=
  LinearMap.piMap fun i : Fin m ↦ neutral (V := H i.val) i.val

/-- Stringwise lowering operator. -/
def chainDown (H : ℕ → Submodule ℂ V) (m : ℕ) : Module.End ℂ (ChainSpace H m) :=
  LinearMap.piMap fun i : Fin m ↦ lowering (V := H i.val) i.val

end BMSZ.Counting.Analytic
