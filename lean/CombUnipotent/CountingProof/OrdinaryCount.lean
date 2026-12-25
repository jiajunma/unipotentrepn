import CombUnipotent.CountingProof.Polynomial
import CombUnipotent.CountingProof.MixedCount

/-! # Extracting fixed-form coefficients without enumerating paintings -/

namespace BMSZ.Counting
open Analysis (Kind)
open DualPart Orbit SignatureCounts

variable {xs : DualPart} {γ : RootType} {s : Kind} {b : Bool} {w : PPSet}

private theorem degree (h : OrbitInput xs γ) (hw : w ∈ selections xs γ)
    (u : Signs) (hu : u ∈ signatureTerms xs γ w) : u.1 + u.2 = orbitDim xs γ := by
  obtain ⟨τ,ht,rfl⟩ := List.mem_map.mp hu
  exact selected_signature h hw ht

theorem degree_B (h : OrbitInput xs .Bplus) (hw : w ∈ selections xs .Bplus)
    (u : Signs) (hu : u ∈ termsB xs w) : u.1 + u.2 = orbitDim xs .Bplus := by
  rcases List.mem_append.mp hu with hp|hm
  · exact degree h hw _ hp
  · have hn : OrbitInput xs .Bminus :=
      ⟨h.sorted,h.positive,h.parity,by intro he; contradiction,by intro he; contradiction⟩
    exact degree hn hw _ hm

def bdCount (b : Bool) (xs : DualPart) (z : Signs) : ℕ :=
  if z.1 + z.2 = orbitDim xs (bdLabel b) then (Dense.compute b xs).all.getD z.1 0 else 0

/-- Agreement with the literal count of any selected shapes. -/
theorem bdCount_eq (h : OrbitInput xs (bdLabel b)) (hw : w ∈ selections xs (bdLabel b))
    (z : Signs) :
    coeff (if b then termsB xs w else signatureTerms xs .D w) z = bdCount b xs z := by
  have hp := (Dense.compute_spec b xs).all.perm (byTail_recovers h hw).all.symm
  have ht : (bdList xs b w).map PBP.signature =
      (if b then termsB xs w else signatureTerms xs .D w) := by
    cases b <;> simp [bdList,termsB,signatureTerms]
  rw [ht] at hp
  apply hp.at_signature (n := orbitDim xs (bdLabel b)) _ z
  cases b
  · exact degree (γ := .D) h hw
  · exact degree_B h hw

theorem specialSize_eq (h : OrbitInput xs (cmLabel b)) :
    specialSize xs (cmLabel b) = orbitDim xs (cmLabel b) / 2 := by
  have he : ∅ ∈ selections xs (cmLabel b) := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have hs := shapes_dimension h he
  rw [show oddDimension (cmLabel b) = 0 by cases b <;> rfl] at hs
  change 2 * specialSize xs (cmLabel b) + 0 = _ at hs
  omega

def cmCount (b : Bool) (xs : DualPart) (z : Signs) : ℕ :=
  let n := orbitDim xs (cmLabel b) / 2
  if (n,n) = z then (if b then countPBP_M xs else countPBP_C xs) else 0

theorem cmCount_eq (h : OrbitInput xs (cmLabel b)) (hw : w ∈ selections xs (cmLabel b))
    (z : Signs) : coeff (signatureTerms xs (cmLabel b) w) z = cmCount b xs z := by
  have hc : cmLabel b = .C ∨ cmLabel b = .M := by cases b <;> decide
  rw [signatureTerms_CM hc h.parity hw,countsCM_all h hw,specialSize_eq h]
  cases b
  · rw [countsCM_C]; rfl
  · rw [countsCM_M h.positive]; rfl

def viaRecurrence (xs : DualPart) (s : Kind) (z : Signs) : ℕ :=
  match s with
  | .B => bdCount true xs z
  | .D => bdCount false xs z
  | .C => cmCount false xs z
  | .M => cmCount true xs z
  | .Cstar => Quaternionic.countC xs z
  | .Dstar => Quaternionic.countD xs z

theorem viaRecurrence_eq (h : OrbitInput xs (root s)) (z : Signs) :
    specialCount xs s z = viaRecurrence xs s z := by
  have he : ∅ ∈ selections xs (root s) := Finset.mem_powerset.mpr (Finset.empty_subset _)
  cases s with
  | B => exact bdCount_eq (b := true) h he z
  | D => exact bdCount_eq (b := false) h he z
  | C => exact cmCount_eq (b := false) h he z
  | M => exact cmCount_eq (b := true) h he z
  | Cstar | Dstar => rfl

end BMSZ.Counting
