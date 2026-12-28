import CombUnipotent.Theory.SiegelCasimirProduct
import CombUnipotent.Theory.SiegelCasimirCopies

/-! # From the connected compact tensor rule to the full section model -/

noncomputable section

namespace BMSZ.Theory.SiegelCasimir
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelBarrier SiegelSteps
variable {n : ℕ} {b : Bool} {x y : Fin n → ℕ} {i : Fin n}

variable {R : ClassicalGroup} {L : Sections R} {χ : R.native.K →* ℂ}
  {V W U : Submodule ℂ L.X} {f g : Module.End ℂ L.X}

variable {D : Components L χ}

/-- Peter-Weyl labels on one component, the compact Casimir value
and the two standard tensor-product inclusions. -/
structure Compact (A : Operators D b) (n : ℕ) where
  label : (Fin n → ℕ) → Submodule ℂ L.X → Prop
  unique : D.Multiplicity
  classify : ∀ V, V ≤ D.primary → TypeOf L χ V → ∃ x, Antitone x ∧ label x V
  trivial : ∀ V, label 0 V → ∀ v ∈ V, ∀ k : R.native.K, χ k = 1 → L.τ k.val v = v
  value : ∀ x V, label x V → scalar A.C V (eigenvalue b x)
  tensor : ∀ x, Antitone x → ∀ i, 0 < x i → Antitone (down x i) →
    ∀ V ≤ D.primary, TypeOf L χ V → label x V → ∃ W ≤ D.primary, TypeOf L χ W ∧
      label (down x i) W ∧ W ≤ products A.ops V ∧ V ≤ products A.ops W

namespace Compact
variable {A : Operators D b} (H : Compact A n)

def full (x : Fin n → ℕ) (S : Submodule ℂ L.X) : Prop :=
  ∃ U ≤ D.primary, TypeOf L χ U ∧ H.label x U ∧ ∃ a c : ℂ, U.map (D.join a c) = S

theorem decompose (hv : TypeOf L χ V) : ∃ x, Antitone x ∧ H.full x V := by
  obtain ⟨U,hu,ht,hr⟩ := D.project H.unique hv
  obtain ⟨x,hx,hy⟩ := H.classify U hu ht
  exact ⟨x,hx,U,hu,ht,hy,hr⟩

theorem origin (h : H.full 0 V) (v) (hv : v ∈ V) (k : R.native.K) (hk : χ k = 1) :
    L.τ k.val v = v := by
  obtain ⟨U,_,_,hu,a,c,rfl⟩ := h
  obtain ⟨u,hm,rfl⟩ := hv
  rw [← D.equivariant a c k hk,H.trivial U hu _ hm k hk]

end Compact

theorem coefficient (hw : W ≠ ⊥) (h : W ≤ first L V) (d : ℤ) : Coefficient L V W d := by
  obtain ⟨w,hm,hn⟩ := W.ne_bot_iff.mp hw
  exact ⟨w,hm,hn,h (W.smul_mem _ hm)⟩

end BMSZ.Theory.SiegelCasimir
