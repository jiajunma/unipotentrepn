import CombUnipotent.Theory.SiegelCasimirComponents
import CombUnipotent.Theory.SiegelCasimirGap

/-! # Compact multiplication and the Casimir commutator -/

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

def products (ops : Set (Module.End ℂ L.X)) (V : Submodule ℂ L.X) : Submodule ℂ L.X :=
  Submodule.span ℂ {w | ∃ m ∈ ops, ∃ v ∈ V, m v = w}

def scalar (C : Module.End ℂ L.X) (V : Submodule ℂ L.X) (d : ℤ) : Prop :=
  ∀ v ∈ V, C v = (d:ℂ) • v

/-- The compact Casimir commutes with the change of components.
Coordinate multipliers change sign. The last identity is the
infinitesimal formula on compact-finite vectors, up to a common
nonzero scalar absorbed into the span of first derivatives. -/
structure Operators (D : Components L χ) (b : Bool) where
  C : Module.End ℂ L.X
  ops : Set (Module.End ℂ L.X)
  even : ∀ v, C (D.swap v) = D.swap (C v)
  odd : ∀ m ∈ ops, ∀ v, m (D.swap v) = -(D.swap (m v))
  commutator : ∀ m ∈ ops, ∀ V, TypeOf L χ V → ∀ v ∈ V,
    C (m v) - m (C v) - (offset b : ℂ) • m v ∈ first L V

namespace Operators
variable {D : Components L χ} (A : Operators D b) {a c : ℂ} {r s : ℤ}

theorem copy (h : scalar A.C V r) :
    scalar A.C (V.map (D.join a c)) r := by
  rintro _ ⟨v,hv,rfl⟩
  simp only [D.value,map_add,map_smul,A.even,h v hv,smul_add]
  rw [smul_comm a,smul_comm c]

theorem transfer (a c : ℂ) (h : W ≤ products A.ops V) :
    W.map (D.join a (-c)) ≤ products A.ops (V.map (D.join a c)) := by
  apply Submodule.map_le_iff_le_comap.mpr
  refine h.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨m,hm,v,hv,rfl⟩
  apply Submodule.mem_comap.mpr
  refine Submodule.subset_span ⟨m,hm,_,⟨v,hv,rfl⟩,?_⟩
  rw [D.value,D.value,map_add,map_smul,map_smul,A.odd m hm,smul_neg,neg_smul]

theorem bracket (h : TypeOf L χ V) (hv : scalar A.C V r) (w) (hw : w ∈ products A.ops V) :
    A.C w - (r:ℂ) • w - (offset b:ℂ) • w ∈ first L V := by
  let T : Module.End ℂ L.X := A.C - (r:ℂ) • 1 - (offset b:ℂ) • 1
  suffices he : products A.ops V ≤ (first L V).comap T from he hw
  apply Submodule.span_le.mpr
  rintro _ ⟨m,hm,v,hv',rfl⟩
  have he := A.commutator m hm V h v hv'
  rw [hv v hv',map_smul] at he
  exact he

theorem enters (h : TypeOf L χ V) (hv : scalar A.C V r) (hw : scalar A.C W s)
    (he : W ≤ products A.ops V) (hn : s - r - offset b ≠ 0) :
    W ≤ first L V := by
  intro w hm
  have hf := A.bracket h hv w (he hm)
  rw [hw w hm,← sub_smul,← sub_smul] at hf
  have hne : (s:ℂ) - r - offset b ≠ 0 := by exact_mod_cast hn
  simpa only [inv_smul_smul₀ hne] using (first L V).smul_mem ((s:ℂ) - r - offset b)⁻¹ hf

end Operators

end BMSZ.Theory.SiegelCasimir
