import CombUnipotent.Theory.JAMSPacket
import CombUnipotent.Theory.JAMSClassicalCoordinates

/-! # Rank and form conventions on the actual six signatures -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Orbit DualPart

theorem classical_neutral_size {s : Signature} {xs : DualPart} (ho : DualOrbit xs (Counting.root
    s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind))  :
    Neutral.size s.kind s.dim xs.sum := by
  have h := ho.size
  cases e : s.kind <;>
    simp [e, Counting.root, orbitDim, Neutral.size] at h hd ⊢ <;>
    omega

theorem classical_parameter_length {s : Signature} {xs : DualPart} (ho : DualOrbit xs
    (Counting.root s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind))  :
    (Neutral.values xs).length = s.dim / 2 := by
  rw [Neutral.values_length, hd]
  have h := ho.size
  cases e : s.kind <;> simp [e, Counting.root, orbitDim] at h ⊢ <;> omega

theorem signature_classicalSize (s : Signature) :
    classicalSize (family s.kind) s.dim := by
  have h := s.valid
  cases e : s.kind <;>
    simp [e, BMSZ.Analysis.RootDensity.Valid, Signature.dim, classicalSize,
      BMSZ.Theory.Paper.JAMS.family, Nat.even_iff] at h ⊢ <;>
    omega

end BMSZ.Theory.Paper.JAMS.Family
