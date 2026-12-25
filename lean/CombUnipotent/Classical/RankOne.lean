import CombUnipotent.Classical.Descent
import CombUnipotent.Classical.Models
import CombUnipotent.MYD

/-!
# The lift from O(1) to Mp(2)

The map (x,y) ↦ x + i y annihilates the positive grade in the symplectic
plane. Its length-two Jordan chain has positive kernel end. We compare this
geometric sign with the integer marking in the corrected B-to-M lift.
-/

noncomputable section

open Complex LinearMap Module.End

namespace BMSZ.ClassicalSpace.RankOne

/-- The linear map in the corrected polarization. -/
def phi : (Coord 1 × Coord 1) →ₗ[ℂ] Coord 1 :=
  LinearMap.fst ℂ _ _ + I • LinearMap.snd ℂ _ _

theorem phi_apply (x y : Coord 1) : phi (x, y) = x + I • y := rfl

theorem dual : (symplectic 1).IsHoweDual (compactOrthogonal 1) :=
  ⟨(neg_neg (1 : ℂ)).symm, (neg_neg (1 : ℂ)).symm⟩

theorem phi_mem_polarization :
    phi ∈ (symplectic 1).polarization (compactOrthogonal 1) := by
  rw [mem_polarization_iff_eigen]
  apply LinearMap.ext
  rintro ⟨x, y⟩
  change y + I • (-x) = (-I) • (x + I • y)
  rw [smul_add, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul, neg_smul, smul_neg, add_comm]

/-- The bilinear adjoint sends z to (-i z, z). -/
theorem bilAdjoint_phi (z : Coord 1) :
    (symplectic 1).bilAdjoint (compactOrthogonal 1) phi z = ((-I) • z, z) := by
  apply (symplectic 1).form_ext_right
  rintro ⟨x, y⟩
  rw [bilAdjoint_spec, phi_apply]
  change (x + I • y) ⬝ᵥ z = x ⬝ᵥ z - y ⬝ᵥ ((-I) • z)
  rw [add_dotProduct, smul_dotProduct, dotProduct_smul, neg_smul, sub_neg_eq_add]

theorem momentRight_eq_zero :
    (symplectic 1).momentRight (compactOrthogonal 1) phi = 0 := by
  apply LinearMap.ext
  intro z
  rw [momentRight, comp_apply, bilAdjoint_phi, phi_apply, neg_smul, neg_add_cancel, LinearMap.zero_apply]

/-- The left moment in the symplectic plane. -/
def e : Module.End ℂ (Coord 1 × Coord 1) :=
  (symplectic 1).momentLeft (compactOrthogonal 1) phi

theorem e_apply (v : Coord 1 × Coord 1) : e v = ((-I) • phi v, phi v) :=
  bilAdjoint_phi (phi v)

theorem ker_e_eq_ker_phi : ker e = ker phi := by
  ext v
  rw [mem_ker, mem_ker, e_apply]
  exact ⟨fun h ↦ congrArg Prod.snd h, fun h ↦ by rw [h, smul_zero]; rfl⟩

/-- The kernel of e is the +1 graded line, equivalently the +i line of L. -/
theorem ker_e : ker e = eigenspace (symplectic 1).S 1 := by
  rw [ker_e_eq_ker_phi]
  ext ⟨x, y⟩
  rw [mem_ker, phi_apply, add_eq_zero_iff_eq_neg, mem_eigenspace_iff, one_smul, S_apply]
  change x = -(I • y) ↔ (phase (-1))⁻¹ • (y, -x) = (x, y)
  have hp : (phase (-1))⁻¹ = -I := by norm_num [phase]
  rw [hp]
  constructor
  · rintro rfl
    apply Prod.ext
    · exact neg_smul I y
    · change (-I) • - -(I • y) = y
      rw [neg_neg, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]
  · intro h
    exact (congrArg Prod.fst h).symm.trans (neg_smul I y)

theorem range_e : range e = ker e := by
  rw [ker_e_eq_ker_phi]
  ext v
  rw [mem_range, mem_ker]
  constructor
  · rintro ⟨u, rfl⟩
    rw [e_apply, phi_apply, neg_smul, neg_add_cancel]
  · rcases v with ⟨x, y⟩
    rw [phi_apply, add_eq_zero_iff_eq_neg]
    rintro rfl
    exact ⟨(y, 0), by rw [e_apply, phi_apply, smul_zero, add_zero, neg_smul]⟩

theorem e_sq : e ^ 2 = 0 := by
  apply LinearMap.ext
  intro v
  rw [pow_two, Module.End.mul_apply, LinearMap.zero_apply, ← mem_ker, ← range_e]
  exact ⟨v, rfl⟩

private theorem length_two_finrank (a : ℂ) :
    Module.finrank ℂ ((symplectic 1).kernelEndPiece e 1 a) =
      Module.finrank ℂ ↥(ker e ⊓ eigenspace (symplectic 1).S a) := by
  have h := (symplectic 1).kernelEndPiece_add_finrank e 1 a
  have hz : (symplectic 1).kernelEnd e 2 a = ⊥ := by
    rw [kernelEnd, e_sq, range_zero, inf_bot_eq]
  have ho : (symplectic 1).kernelEnd e 1 a = ker e ⊓ eigenspace (symplectic 1).S a := by
    rw [kernelEnd, pow_one, range_e, inf_eq_left.mpr inf_le_left]
  have hz' : Module.finrank ℂ ((symplectic 1).kernelEnd e 2 a) = 0 := by
    rw [hz, finrank_bot]
  rw [hz', add_zero] at h
  exact h.trans (LinearEquiv.ofEq _ _ ho).finrank_eq

/-- The pair of graded dimensions of the length-two row in the orbit. -/
def orbitRow : ℕ × ℕ :=
  (Module.finrank ℂ ((symplectic 1).kernelEndPiece e 1 1),
    Module.finrank ℂ ((symplectic 1).kernelEndPiece e 1 (-1)))

theorem orbitRow_eq : orbitRow = (1, 0) := by
  rw [orbitRow, length_two_finrank, length_two_finrank, ker_e, inf_idem,
    (symplectic 1).grading_isCompl.disjoint.eq_bot, finrank_bot]
  have hp := congrArg Prod.fst (symplectic_signature 1)
  exact Prod.ext hp rfl

/-- No other length occurs. Index n represents length n + 1. -/
theorem other_lengths (a : ℂ) (n : ℕ) (hn : n ≠ 1) :
    Module.finrank ℂ ((symplectic 1).kernelEndPiece e n a) = 0 := by
  have h : (symplectic 1).kernelEnd e (n + 1) a = (symplectic 1).kernelEnd e n a := by
    match n with
    | 0 => rw [kernelEnd_zero, kernelEnd, pow_one, range_e, inf_eq_left.mpr inf_le_left]
    | 1 => exact (hn rfl).elim
    | k + 2 =>
      have hz : e ^ (k + 2) = 0 := by rw [pow_add, e_sq, mul_zero]
      rw [kernelEnd, kernelEnd, pow_succ, hz, zero_mul]
  have hdim := (symplectic 1).kernelEndPiece_add_finrank e n a
  rw [(LinearEquiv.ofEq _ _ h).finrank_eq] at hdim
  exact Nat.add_right_cancel (hdim.trans (zero_add _).symm)

/-- For the trivial O(1) input, the marking negates the first entry of
the geometric length-two row. The position of the nonzero entry is unchanged. -/
theorem marked_lift :
    ILS.thetaLift_BM [(1, 0)] 1 = [[(0, 0), (-(orbitRow.1 : ℤ), (orbitRow.2 : ℤ))]] := by
  rw [orbitRow_eq]
  decide

theorem orbit_and_marking :
    orbitRow = (1, 0) ∧ ILS.thetaLift_BM [(1, 0)] 1 = [[(0, 0), (-1, 0)]] := by
  refine ⟨orbitRow_eq, ?_⟩
  rw [marked_lift, orbitRow_eq]
  rfl

end BMSZ.ClassicalSpace.RankOne
