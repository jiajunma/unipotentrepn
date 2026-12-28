import CombUnipotent.Theory.SiegelBasisCompact

/-! # Canonical compact form on the anti-diagonal coordinates -/

noncomputable section

namespace BMSZ.Theory.SiegelBasis
open BMSZ.Theory Analysis
open scoped Classical ComplexConjugate Matrix
open Module SiegelGenerator

variable {m n : ℕ} {b : Bool}
  {i j : Fin m}

def model (h : m = degree b n) : ClassicalSpace (Coord m) where
  ε := SiegelGenerator.sign b
  d := 1
  ε_sq := sign_square _
  d_sq := one_mul _
  B := bilinear b m
  J := conjugate b m
  L := LinearMap.id
  B_swap := symmetry h
  J_sq x := by rw [mul_one,conjugate_sq h]
  L_sq x := (one_smul ℂ x).symm
  B_J := reality b
  B_L _ _ := rfl
  comm _ := rfl
  pos := positive b

theorem model_pair (h : m = degree b n) (x y : Coord m) :
    (model h).B x y = 2 * (x ⬝ᵥ (form h).J *ᵥ y) := rfl

theorem model_metric (h : m = degree b n) (x y : Coord m) :
    (model h).h x y = 2 * (x ⬝ᵥ star y) := metric b x y

theorem model_signature (h : m = degree b n) : (model h).gradingSignature = (m,0) := by
  rw [ClassicalSpace.positive_signature _ rfl (fun _ ↦ rfl),finrank_pi,Fintype.card_fin]

end BMSZ.Theory.SiegelBasis
