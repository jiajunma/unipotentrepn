import CombUnipotent.Howe.CreationOperators
import CombUnipotent.Howe.SlotInduction
import CombUnipotent.Analysis.IntegralFockGenerators

/-!
# Identification of the polynomial grades in Schwartz space

For any realization intertwining the Heisenberg operators and taking
one to the vacuum, the image of each homogeneous slot is exactly the
span of the real creation words of that length.
-/

noncomputable section
namespace BMSZ.Howe
open Analysis Analysis.Heisenberg Analysis.Symplectic
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Fock
open Analysis.SectionTen.Moment.Fock.Schrodinger
open Theory.GoodIntegral.OscillatorChoice.Rallis.Ladder
open MvPolynomial

variable {n : ℕ} {V W ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {hd : C.IsHoweDual D}
  {β : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {R : Analysis.SectionTen.Moment.Fock.Oscillator C D β}
  {F : Adapted (C.howeSpace D hd) n} {φ : Pol ι →ₗ[ℂ] Model n}
  (h₁ : φ 1 = Vacuum.vector n) (hφ : ∀ w p, φ (R.op w p) = op F w (φ p))

omit [FiniteDimensional ℂ W] in
theorem upper_slot {d : ℕ} (p : Pol ι) (hp : p ∈ Slot ι d)
    (w : V →ₗ[ℂ] W) (hw : w ∈ C.creation D) : R.op w p ∈ Slot ι (d+1) := by
  rw [R.upper_eq w hw, mul_comm]
  refine (mem_homogeneousSubmodule _ _).mpr
    (((mem_homogeneousSubmodule _ _).mp hp).mul ?_)
  rw [Analysis.SectionTen.Moment.Fock.Oscillator.multiplier_apply]
  refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  rw [← C_mul']
  exact (isHomogeneous_X ℂ i).C_mul _

include h₁ hφ

theorem word_polynomial (d : ℕ) (j : Fin d → Fin n) : word n d j ∈ (Slot ι d).map φ := by
  induction d with
  | zero => exact ⟨1, isHomogeneous_one ι ℂ, h₁⟩
  | succ d ih =>
    obtain ⟨p, hp, he⟩ := ih (Fin.tail j)
    let v := axis (j 0)
    let w := positivePart (C.howeSpace D hd) (F.vec (Symplectic.join v 0))
    have hw : w ∈ C.creation D := (C.mem_creation_iff_eigen D w).mpr
      (positive_eigen (C := C.howeSpace D hd) rfl _)
    refine ⟨-(R.op w p), Submodule.neg_mem _ (upper_slot p hp w hw), ?_⟩
    rw [map_neg, hφ, he]
    change -op F (positivePart _ (F.vec (Symplectic.join v 0))) _ = _
    rw [positive_axis, neg_neg]
    rfl

theorem slot_image {α : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
    (c : Chart C D α β) (d : ℕ) : (Slot ι d).map φ = grade n d := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr ?_) (Submodule.span_le.mpr ?_)
  · refine slot_induction (fun d ↦ (grade n d).comap φ) ?_ ?_ d
    · show φ 1 ∈ grade n 0
      rw [h₁]
      exact vacuum_mem
    intro r p hp i
    obtain ⟨w, hw, he⟩ := R.coordinate c.polarized hd (LinearMap.ker_eq_bot.mpr c.injective) i
    show φ (p * X i) ∈ grade n (r+1)
    rw [← he, hφ]
    exact positive_raises F hp w ((C.mem_creation_iff_eigen D w).mp hw)
  rintro _ ⟨j, rfl⟩
  exact word_polynomial h₁ hφ d j

end BMSZ.Howe
