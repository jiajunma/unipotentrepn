import CombUnipotent.Cayley.SymPowerReal
import CombUnipotent.Cayley.SymPowerIrreducible
import CombUnipotent.Orbit.FormClassification

/-! # Construction (9.1) on binary forms -/

noncomputable section

namespace BMSZ.Cayley.St.Binary
open Module LinearMap Module.End Complex MvPolynomial
open scoped Classical ComplexConjugate

variable {n : ℕ}

open Orbit.StringSpace

/-- Bring the normalized classical space to the space of binary forms. -/
def metric (n : ℕ) : ClassicalSpace (Forms n) := (space n).rebase (identify n).symm

theorem isometry (n : ℕ) : Orbit.CartanIso (space n) (metric n) (identify n) where
  toPreserves := ((space n).rebase_preserves (identify n).symm).symm
  cartan x := by
    change identify n ((space n).L ((identify n).symm (identify n x))) = _
    rw [LinearEquiv.symm_apply_apply]

theorem metric_J (p : Forms n) : (metric n).J p = conjugate p := by
  obtain ⟨x,rfl⟩ := (identify n).surjective p
  rw [(isometry n).real,real_structure]

theorem metric_L (p : Forms n) :
    (metric n).L p = ((-1:ℂ)^(n/2)) • sym n turn p := by
  obtain ⟨x,rfl⟩ := (identify n).surjective p
  rw [(isometry n).cartan,cartan]

theorem metric_L_sq (p : Forms n) : (metric n).L ((metric n).L p) = ((-1:ℂ)^n) • p := by
  rw [(metric n).L_sq,show (metric n).d = (-1)^n from dot n]

theorem metric_signature (n : ℕ) : (metric n).gradingSignature = (space n).gradingSignature := by
  let := (identify n).finiteDimensional
  exact (isometry n).toPreserves.signature.symm

theorem metric_B (p q : Forms n) :
    (metric n).B p q = ∑ i : Fin (n+1), weight i *
      ((i.val.factorial : ℂ) * p.val.coeff (powers i) *
        (i.rev.val.factorial * q.val.coeff (powers i.rev))) :=
  B_apply (read n p) (read n q)

theorem metric_h_term (i : Fin (n+1)) :
    (metric n).h (term i) (term i) =
      (i.val.factorial : ℂ) * i.rev.val.factorial := by
  rw [← identify_term,(isometry n).metric,ClassicalSpace.h,monomial_real,monomial_cartan,
    LinearMap.BilinForm.smul_left]
  have h := antidiagonal i.rev
  rw [Fin.rev_rev] at h
  rw [h,← mul_assoc,mul_comm (weight _) _,mul_assoc,Orbit.StringSpace.sq,mul_one,mul_comm]

def IsInvariant (B : LinearMap.BilinForm ℂ (Forms n)) : Prop :=
  ∀ m p q, B (lie n m p) q + B p (lie n m q) = 0

theorem metric_invariant (n : ℕ) : IsInvariant (metric n).B := by
  intro m p q
  obtain ⟨x,rfl⟩ := (identify n).surjective p
  obtain ⟨y,rfl⟩ := (identify n).surjective q
  rw [lie_identify,lie_identify,(isometry n).form,(isometry n).form,invariant]

theorem IsInvariant.pullback {B : LinearMap.BilinForm ℂ (Forms n)} (h : IsInvariant B) :
    St.Invariant (LinearMap.BilinForm.comp B (identify n).toLinearMap (identify n).toLinearMap) := by
  intro m x y
  simpa only [LinearMap.BilinForm.comp_apply,LinearEquiv.coe_toLinearMap,lie_identify] using
    h m (identify n x) (identify n y)

theorem IsInvariant.scalar {B : LinearMap.BilinForm ℂ (Forms n)} (h : IsInvariant B) :
    ∃ c : ℂ, B = c • (metric n).B := by
  obtain ⟨c,hc⟩ := h.pullback.scalar
  refine ⟨c,LinearMap.BilinForm.ext fun p q ↦ ?_⟩
  obtain ⟨x,rfl⟩ := (identify n).surjective p
  obtain ⟨y,rfl⟩ := (identify n).surjective q
  change B _ _ = c * (metric n).B _ _
  rw [(isometry n).form]
  exact LinearMap.congr_fun (LinearMap.congr_fun hc x) y

theorem metric_h (p q : Forms n) :
    (metric n).h p q = ∑ i : Fin (n+1),
      (i.val.factorial : ℂ) * i.rev.val.factorial *
        (p.val.coeff (powers i) * conj (q.val.coeff (powers i))) := by
  obtain ⟨x,rfl⟩ := (identify n).surjective p
  obtain ⟨y,rfl⟩ := (identify n).surjective q
  rw [(isometry n).metric,ClassicalSpace.h,B_apply]
  apply Finset.sum_bijective Fin.rev Fin.rev_bijective (by simp)
  intro i _
  simp only [L_apply,Block.coef,Block.ratio,real_apply,identify_coeff,map_mul,map_inv₀,
    map_natCast,ofReal_div,ofReal_natCast,Fin.rev_rev]
  rw [← mul_assoc,← mul_assoc,← mul_assoc,Orbit.StringSpace.sq,one_mul]
  have hi : (i.rev.val.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

end BMSZ.Cayley.St.Binary
