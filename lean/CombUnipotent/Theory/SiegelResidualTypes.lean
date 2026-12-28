import CombUnipotent.Theory.SiegelResidualDual

/-! # The socle tests required on the reciprocal principal series -/

noncomputable section

namespace BMSZ.Theory.SiegelResidual
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open SiegelFrobenius MeasureTheory

attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
open Diagonal.Forms StarExact.IntegralTests
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors) (Z : F.Residue (Lower xs))
variable {L : Sections R} (B : Dual P L) (r : Lower xs)

def Includes (L : Sections R) (N : Submodule ℂ L.X) (χ : R.native.K →* ℂ) : Prop :=
  ∃ y ∈ N, y ≠ 0 ∧ ∀ a : R.native.K, L.τ a.val y = χ a • y

def Socle (L : Sections R) (M : Submodule ℂ L.X) : Prop :=
  IsClosed (M : Set L.X) ∧ (∀ g x, x ∈ M → L.τ g x ∈ M) ∧
  ∀ N : Submodule ℂ L.X, IsClosed (N : Set L.X) →
    (∀ g x, x ∈ N → L.τ g x ∈ N) → N ≤ M → N = ⊥ ∨ N = M

/-- Only assertions on the reciprocal series and its compact characters. -/
def Disjoint (Z : F.Residue (Lower xs)) (L : Sections R) : Prop :=
  ∀ M, Socle L M → ∀ r, Includes L M (lower Z r) →
    (∀ j, Includes L M (lower Z j) → r = j) ∧
    ∀ i, ¬ Includes L M (reciprocal (weight F i))

def ClosedLower (Z : F.Residue (Lower xs)) (L : Sections R) : Prop :=
  ∀ j, ClosedImages (row Z j) L.τ

namespace Image
variable {P Z B r} (e : Image P Z B r)

theorem socle (h : Simple Z) (hc : ClosedLower Z L) : Socle L e.map.range := by
  refine ⟨hc r e.map e.equivariant,?_,e.minimal h⟩
  rintro g _ ⟨x,rfl⟩
  exact ⟨_,e.equivariant g x⟩

theorem includes : Includes L e.map.range (lower Z r) := by
  refine ⟨e.map (gamma Z r),⟨_,rfl⟩,e.nonzero,fun a ↦ ?_⟩
  rw [← e.equivariant,lower_vector,map_smul]

end Image

theorem strong_row (v : Z.space r) : Continuous (fun g ↦ row Z r g v) := by
  obtain ⟨w,rfl⟩ := (relations (Symplectic.source (Z.d r).ambient)).mkQ_surjective v
  have h (g : R.G) : row Z r g ((relations (Symplectic.source (Z.d r).ambient)).mkQ w) =
      proj (Symplectic.source (Z.d r).ambient) ((Symplectic.target (Z.d r).ambient).act g w) := by
    change trivialFull (Z.d r).ambient g _ = _
    rw [trivialFull,residual_mk]
    rfl
  simp_rw [h]
  exact (proj _).continuous.comp (((Z.d r).ambient.strong w).comp
    (continuous_id.prodMk continuous_const))

end BMSZ.Theory.SiegelResidual
