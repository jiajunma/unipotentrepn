import CombUnipotent.Theory.SiegelCharacterVacuum
import CombUnipotent.Analysis.IntegralFockWord

/-! # Triviality of the full residual representation at dimension two -/

noncomputable section

namespace BMSZ.Theory.SiegelCharacter
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

open Family Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}

open Analysis.Symplectic Analysis.Symplectic.Two Analysis.Heisenberg
open QuotientDual RootDensity Module
attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {I : Type} (Z : F.Residue I) (hk : xs.sum = 2) (r : I)

open Canonical.Action

/-- A representation on which the entire maximal compact acts as the
identity factors through the trivial group. This is useful before
passing to any quotient. -/
theorem of_compact {R : ClassicalGroup} {X : Type} (a : R.G → X → X)
    (h : ∀ g h x, a (g*h) x = a g (a h x)) (ht : ∀ k : R.native.K, ∀ x, a k.val x = x)
    (g : R.G) (x : X) : a g x = x := by
  obtain ⟨y,hy⟩ := R.onto R.space.inverter
  let i : Heisenberg.Kernel.compact R.native.defining.data.rep := ⟨y,by
    change (R.native.defining.data.rep y).val ∈ R.space.compactGroup
    rw [hy]
    exact R.space.inverter_compact⟩
  obtain ⟨⟨k,u⟩,rfl⟩ := word_surjective R.native.defining.data.rep R.onto i hy g
  change a (k.val * (u*i.val) * (i.val*u)⁻¹) x = _
  rw [h,h,ht k,h,ht i]
  rw [← ht i (a u _),← h,← h,mul_inv_cancel]
  exact ht 1 x

include hk in
theorem lower_trivial (g : R.G) (x : Z.space r) : trivialAction (Z.d r).ambient g x = x := by
  apply of_compact (fun a z ↦ trivialAction (Z.d r).ambient a z) _ (compact_fixed Z hk r) g x
  intro a b z
  obtain ⟨v,rfl⟩ := (relations (Symplectic.source (Z.d r).ambient)).mkQ_surjective z
  apply congrArg (relations (Symplectic.source (Z.d r).ambient)).mkQ
  change ((Z.d r).ambient.atPoint (a*b,1)).op v =
    ((Z.d r).ambient.atPoint (a,1)).op (((Z.d r).ambient.atPoint (b,1)).op v)
  rw [show (a*b,(1:(Z.H r).G)) = (a,1)*(b,1) by simp,(Z.d r).ambient.mul]

include hk in
theorem lower_action [Fintype I] (g : R.G) (x : ∀ r, Z.space r) : Z.action g x = x :=
  funext fun i ↦ lower_trivial Z hk i g (x i)

end BMSZ.Theory.SiegelCharacter
