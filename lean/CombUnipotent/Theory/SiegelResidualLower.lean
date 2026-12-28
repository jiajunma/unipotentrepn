import CombUnipotent.Theory.SiegelResidualSigns

/-! # Lower oscillator images in the reciprocal scalar principal series -/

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

/-- One evaluation on each smaller Schrödinger space. -/
def Evaluations : Prop :=
  ∀ j, Nonempty (Distribution (Z.d j) (UnitaryCharacter.trivial _)
    (P.chart.frame.native.char (dual P)))

def Simple : Prop :=
  ∀ j, Positive.Irreducible (trivialFull (Z.d j).ambient)

structure Image (Z : F.Residue (Lower xs)) {L : Sections R}
    (B : Dual P L) (r : Lower xs) where
  map : Z.space r →L[ℂ] L.X
  equivariant : ∀ g x, map (row Z r g x) = L.τ g (map x)
  detects : B.compact (map (gamma Z r)) 1 ≠ 0

theorem image (h : Evaluations P Z) : Nonempty (Image P Z B r) := by
  obtain ⟨T⟩ := h r
  obtain ⟨e,he,hg⟩ := descent B T
  refine ⟨e,fun g x ↦ ?_,?_⟩
  · have ht := hg g x
    change e ((1:ℂ) • row Z r g x) = _ at ht
    rwa [one_smul] at ht
  · have ht := (DFunLike.congr_fun (he (Vacuum.vector (Z.n r))) 1).trans (T.one _)
    exact (ne_of_eq_of_ne ht T.detects)

namespace Image
variable {P Z B r} (e : Image P Z B r)

theorem coefficient (a : R.native.K) :
    B.compact (e.map (gamma Z r)) a =
      lower Z r a * B.compact (e.map (gamma Z r)) 1 := by
  rw [← B.translate,Subgroup.subtype_apply,← e.equivariant,lower_vector,map_smul,map_smul,
    smul_apply,smul_eq_mul]

theorem nonzero : e.map (gamma Z r) ≠ 0 := by
  intro h
  apply e.detects
  rw [h,map_zero]
  rfl

theorem minimal (h : Simple Z) (N : Submodule ℂ L.X) (hN : IsClosed (N : Set L.X))
    (hi : ∀ g x, x ∈ N → L.τ g x ∈ N) (hle : N ≤ e.map.range) :
    N = ⊥ ∨ N = e.map.range := by
  let M := N.comap e.map.toLinearMap
  have hm : IsClosed (M : Set (Z.space r)) := hN.preimage e.map.continuous
  have ht (g x) (hx : x ∈ M) : row Z r g x ∈ M := by
    change e.map _ ∈ N
    rw [e.equivariant]
    exact hi _ _ hx
  have he : Submodule.map e.map.toLinearMap M = N :=
    (Submodule.map_comap_eq _ _).trans (inf_eq_right.mpr hle)
  rcases h r M hm ht with hx|hx
  · left
    rw [← he,hx,Submodule.map_bot]
  right
  rw [← he,hx,Submodule.map_top]

theorem injective (h : Simple Z) : Function.Injective e.map := by
  apply (LinearMap.ker_eq_bot (f := e.map.toLinearMap)).mp
  rcases h r e.map.ker e.map.isClosed_ker (fun g x hx ↦ by
    change e.map (row Z r g x) = 0
    rw [e.equivariant,show e.map x = 0 from hx,map_zero]) with hu|hu
  · exact hu
  exact (e.nonzero (show _ ∈ e.map.ker from hu.symm ▸ Submodule.mem_top)).elim

end Image

end BMSZ.Theory.SiegelResidual
