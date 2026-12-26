import CombUnipotent.Orbit.FlagSaturation

/-! # The three rank bounds for a general linear factor of a classical parabolic -/

noncomputable section

namespace BMSZ.Orbit.Levi
open Module LinearMap ClassicalSpace HalfFlag

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P Q R : Submodule ℂ V}

/-- Dimension of the image of U modulo P. -/
def modDim (U P : Submodule ℂ V) :=
  finrank ℂ U - finrank ℂ (U ⊓ P : Submodule ℂ V)

/-- Rank of the b-th power on the middle quotient for an invariant
isotropic flag. The dimension formula also makes sense for other P. -/
def residualRank (C : ClassicalSpace V) (T : Module.End ℂ V) (P : Submodule ℂ V) (b : ℕ) :=
  modDim ((C.B.orthogonal P).map (T^b)) P

/-- The two prescribed blocks of the parabolic. The residual ranks
are measured on the actual subquotient P-perp/P. -/
structure Flag (C : ClassicalSpace V) (T : Module.End ℂ V) (xs bs : DualPart)
    (P : Submodule ℂ V) : Prop where
  null : C.Null P
  invariant : ∀ x ∈ P, T x ∈ P
  block : HasColumns (T.restrict invariant) bs
  residual : ∀ b, residualRank C T P b = ranks xs b

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem modDim_inf (P Q : Submodule ℂ V) :
    modDim P Q + finrank ℂ (P ⊓ Q : Submodule ℂ V) = finrank ℂ P :=
  Nat.sub_add_cancel (Submodule.finrank_mono inf_le_left)

theorem modDim_sup (P Q : Submodule ℂ V) :
    modDim P Q + finrank ℂ Q = finrank ℂ (P ⊔ Q : Submodule ℂ V) := by
  have := Submodule.finrank_sup_add_finrank_inf_eq P Q
  have := modDim_inf P Q
  omega

theorem modDim_mono (h : P ≤ Q) (R : Submodule ℂ V) : modDim P R ≤ modDim Q R := by
  have := modDim_sup P R
  have := modDim_sup Q R
  have := Submodule.finrank_mono (sup_le_sup_right h R)
  omega

theorem modDim_triangle (P Q R : Submodule ℂ V) :
    modDim P R ≤ modDim P Q + modDim Q R := by
  have := modDim_mono (inf_le_right : P ⊓ Q ≤ Q) R
  have := modDim_inf (P ⊓ Q) R
  have := modDim_inf P Q
  have := modDim_inf P R
  have := Submodule.finrank_mono (inf_le_inf_right R (inf_le_left : P ⊓ Q ≤ P))
  omega

theorem modDim_map (P Q : Submodule ℂ V) (f : V →ₗ[ℂ] W) :
    modDim (P.map f) (Q.map f) ≤ modDim P Q := by
  have := modDim_inf (P.map f) (Q.map f)
  have := modDim_inf P Q
  have := Parabolic.dim_image P f
  have := Parabolic.dim_image (P ⊓ Q) f
  have := Submodule.finrank_mono (inf_le_inf_left (ker f) (inf_le_left : P ⊓ Q ≤ P))
  have := Submodule.finrank_mono (show (P ⊓ Q).map f ≤ P.map f ⊓ Q.map f from
    le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right))
  omega

omit [FiniteDimensional ℂ W] in
theorem rank_image (P Q : Submodule ℂ V) (f : V →ₗ[ℂ] W) :
    finrank ℂ (P.map f) ≤ modDim P Q + finrank ℂ (Q.map f) ∧
    (finrank ℂ (P.map f) = modDim P Q + finrank ℂ (Q.map f) → ker f ⊓ P ≤ Q) := by
  have hk := Parabolic.dim_image P f
  have hi := Parabolic.dim_image (P ⊓ Q) f
  have hl := modDim_inf P Q
  have hm := Submodule.finrank_mono (Submodule.map_mono (inf_le_right : P ⊓ Q ≤ Q) (f := f))
  have he : ker f ⊓ (P ⊓ Q) ≤ ker f ⊓ P := inf_le_inf_left _ inf_le_left
  have := Submodule.finrank_mono he
  refine ⟨by omega,fun h ↦ ?_⟩
  rw [← Submodule.eq_of_le_of_finrank_eq he (by omega)]
  exact inf_le_right.trans inf_le_right

/-- The exponents can be distributed independently. At equality an
intrinsic part of the kernel filtration must lie in the inducing flag. -/
theorem bound (ht : T ∈ C.g) (P : Submodule ℂ V) (a b c : ℕ) :
    powerRank T (a+(b+c)) ≤ finrank ℂ (P.map (T^a)) + residualRank C T P b +
      finrank ℂ (P.map (T^c)) ∧
    (powerRank T (a+(b+c)) = finrank ℂ (P.map (T^a)) + residualRank C T P b +
      finrank ℂ (P.map (T^c)) → ker (T^a) ⊓ range (T^(b+c)) ≤ P) := by
  have h₁ : modDim (range (T^c)) (C.B.orthogonal P) = finrank ℂ (P.map (T^c)) := by
    have := outer_rank ht P c
    have := modDim_inf (range (T^c)) (C.B.orthogonal P)
    unfold powerRank at *
    omega
  have h₂ := modDim_map (range (T^c)) (C.B.orthogonal P) (T^b)
  rw [h₁,← range_comp,← Module.End.mul_eq_comp,← pow_add] at h₂
  have h₃ := modDim_triangle (range (T^(b+c))) ((C.B.orthogonal P).map (T^b)) P
  obtain ⟨h₄,h₅⟩ := rank_image (range (T^(b+c))) P (T^a)
  rw [← range_comp,← Module.End.mul_eq_comp,← pow_add] at h₄ h₅
  unfold powerRank residualRank
  exact ⟨by omega,fun he ↦ h₅ (by omega)⟩

end BMSZ.Orbit.Levi
