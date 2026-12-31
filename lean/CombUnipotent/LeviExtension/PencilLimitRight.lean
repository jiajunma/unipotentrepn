import CombUnipotent.LeviExtension.PencilLimitIdentity
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # The required component equality holds in every pencil-limit case -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {Y F : SYD} {c : Signs}

/-- The required component equality holds in every pencil-limit case. -/
theorem pencil_limit_right (hy : Permitted κ k Y) (h : rows Y ≤ k) :
    (changeRows κ k (rows Y) c).r =
      if exceptional (orthogonal κ) k (cols Y) then (0, 0)
      else (changeRows κ k (rows Y) c).a := by
  classical
  cases ho : exceptional (orthogonal κ) k (cols Y) with
  | false =>
      cases hf : oddFree κ with
      | false =>
          simp [changeRows, h, ho, hf]
      | true =>
          have hp : (k - rows Y) % 2 = 0 :=
            pencil_limit_identity hy h ho hf
          simp [changeRows, h, ho, hf, hp, eqPair]
  | true =>
      simp [changeRows, h, ho]

end BMSZ.Theory.LeviExtension.Effective
