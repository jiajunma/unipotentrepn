import CombUnipotent.Specht.FirstDegree

/-! # Cancel the ambient sign and recover the stabilizer multiplicity in type A -/

noncomputable section

namespace BMSZ.Counting.Labels
open Equiv SignedPerm Roots OAI.Saxl Finset
open scoped Classical
variable {P Q : YoungDiagram} {n m : ℕ}

open Representation Module

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (Perm (Fin n)) V} {τ : Representation ℂ (Perm (Fin n)) W}

theorem cancel_sign {H : Subgroup (Perm (Fin n))} (p : ρ.Equiv (signTwist τ)) (v : V) :
    v ∈ characterSpace 1 (ρ.comp H.subtype) ↔
      p v ∈ characterSpace (signC.comp H.subtype) (τ.comp H.subtype) := by
  have he (g : H) : p (ρ g.val v) = signC g.val • τ g.val (p v) :=
    LinearMap.congr_fun (p.toIntertwiningMap.isIntertwining' g.val) _
  constructor
  · intro h g
    have hv : ρ g.val v = (1:ℂ) • v := h g
    have ht := he g
    rw [hv,one_smul] at ht
    have hs := congrArg (signC g.val • ·) ht.symm
    change τ g.val (p v) = signC g.val • p v
    simpa only [smul_smul,signC_mul_self,one_smul] using hs
  · intro h g
    have hv : τ g.val (p v) = signC g.val • p v := h g
    change ρ g.val v = (1:ℂ) • v
    apply p.injective
    change p _ = p _
    rw [he,hv,smul_smul,signC_mul_self,one_smul,one_smul]

def cancelEquiv (H : Subgroup (Perm (Fin n))) (p : ρ.Equiv (signTwist τ)) :
    characterSpace 1 (ρ.comp H.subtype) ≃ₗ[ℂ]
      characterSpace (signC.comp H.subtype) (τ.comp H.subtype) where
  toFun v := ⟨p v.val,(cancel_sign p _).mp v.prop⟩
  invFun w := ⟨p.symm w.val,(cancel_sign p _).mpr (by rw [p.apply_symm_apply]; exact w.prop)⟩
  left_inv v := Subtype.ext (p.symm_apply_apply _)
  right_inv v := Subtype.ext (p.apply_symm_apply _)
  map_add' v w := Subtype.ext (map_add p _ _)
  map_smul' c v := Subtype.ext (map_smul p _ _)

def rowMult (t : Tableau n P) (u : Tableau n Q) :=
  inducedMultiplicity (columnGroup (transposeTableau t)).subtype 1 (spechtRep u)

theorem after_sign (t : Tableau n P) (u : Tableau n Q) :
    rowMult t u = colMult (transposeTableau t) (transposeTableau u) := by
  obtain ⟨p⟩ := specht_sign_transpose u
  rw [rowMult,colMult,inducedMultiplicity_eq,inducedMultiplicity_eq]
  exact (cancelEquiv _ p).finrank_eq

theorem row_one (t u : Tableau n P) : rowMult t u = 1 := by rw [after_sign,col_one]

theorem row_bound (t : Tableau n P) (u : Tableau n Q) (h : 0 < rowMult t u) :
    rowMoment P.transpose ≤ rowMoment Q.transpose ∧
      (rowMoment P.transpose = rowMoment Q.transpose → P = Q) := by
  rw [after_sign] at h
  obtain ⟨hl,he⟩ := col_bound _ _ h
  exact ⟨hl,fun e ↦ by simpa using congrArg YoungDiagram.transpose (he e)⟩

theorem truncated_row (t : Tableau n P) (u : Tableau n Q) :
    (if sameDegree (transposeTableau t) (transposeTableau u) then rowMult t u else 0) =
      if Q = P then 1 else 0 := by
  rw [after_sign,macdonald]
  have he : Q.transpose = P.transpose ↔ Q = P :=
    ⟨fun h ↦ by simpa using congrArg YoungDiagram.transpose h,congrArg _⟩
  simp only [he]

theorem weight_one {p : ℕ} (t u : Tableau n P) (h : Coset p (weight t)) :
    inducedMultiplicity (fixPerm (ordered (weight t))).subtype 1 (spechtRep u) = 1 := by
  rw [perm_spectrum (sorted_coset t h) (arranged t) rfl]
  exact row_one _ _

end BMSZ.Counting.Labels
