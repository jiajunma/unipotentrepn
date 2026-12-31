import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # The positive augmented columns come from the triple-shifted tail -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}
    {xs : DualPart} {o : Bool}

/-- The positive augmented columns come from the triple-shifted tail. -/
theorem pencil_slice_target (hf : HasShape F (induce o k xs)) :
    ∀ (n : ℕ), (cols (augment (if δ = false then SYD.value F 0 else (0, 0)) F.tail.tail)).getD (n + 1) 0 = xs.getD (n + 1) 0 := by
  intro n
  have hrel : ∀ (Y : SYD) (i : ℕ),
      (cols Y.tail).getD i 0 = (cols Y).getD (i + 1) 0 := by
    intro Y i
    rw [← tail_cols Y]
    exact (SYD.get_tail (cols Y) i).symm
  calc
    (cols (augment (if δ = false then SYD.value F 0 else (0, 0)) F.tail.tail)).getD (n + 1) 0 =
        (cols F.tail.tail.tail).getD n 0 := by
      have h := (hrel (augment (if δ = false then SYD.value F 0 else (0, 0)) F.tail.tail) n).symm
      rw [tail_augment] at h
      exact h
    _ = (cols F.tail.tail).getD (n + 1) 0 := hrel F.tail.tail n
    _ = (cols F.tail).getD (n + 2) 0 := hrel F.tail (n + 1)
    _ = (cols F).getD (n + 3) 0 := hrel F (n + 2)
    _ = (induce o k xs).getD (n + 3) 0 := hf (n + 3)
    _ = ((collapsed o k (first xs)).b :: (collapsed o k (first xs)).c :: xs.tail).getD (n + 2) 0 :=
      SYD.get_tail (induce o k xs) (n + 2)
    _ = ((collapsed o k (first xs)).c :: xs.tail).getD (n + 1) 0 :=
      SYD.get_tail ((collapsed o k (first xs)).b :: (collapsed o k (first xs)).c :: xs.tail) (n + 1)
    _ = xs.tail.getD n 0 :=
      SYD.get_tail ((collapsed o k (first xs)).c :: xs.tail) n
    _ = xs.getD (n + 1) 0 := (SYD.get_tail xs n).symm

end BMSZ.Theory.LeviExtension.Effective
