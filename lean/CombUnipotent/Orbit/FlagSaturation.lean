import CombUnipotent.Orbit.HalfColumns

/-! # Equality in the rank bound forces the inducing subspace -/

noncomputable section

namespace BMSZ.Orbit.HalfFlag
open Module LinearMap ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V} {xs : DualPart}

theorem orthogonal_image (ht : T ∈ C.g) (P : Submodule ℂ V) (i : ℕ) :
    C.B.orthogonal (P.map (T^i)) = (C.B.orthogonal P).comap (T^i) := by
  ext y
  rw [BilinForm.mem_orthogonal_iff,Submodule.mem_comap,BilinForm.mem_orthogonal_iff]
  constructor
  · intro h x hx
    have hh := h _ ⟨x,hx,rfl⟩
    rw [skew_pow ht] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by simp)
  · rintro h _ ⟨x,hx,rfl⟩
    rw [skew_pow ht,h x hx,mul_zero]

variable [FiniteDimensional ℂ V]

/-- Rank on the quotient by P-perp equals rank on P. No isotropy or
invariance hypothesis is needed for the image identity. -/
theorem outer_rank (ht : T ∈ C.g) (P : Submodule ℂ V) (i : ℕ) :
    finrank ℂ (range (T^i) ⊓ C.B.orthogonal P : Submodule ℂ V) +
      finrank ℂ (P.map (T^i)) = powerRank T i := by
  have he := C.dim_perp (P.map (T^i))
  rw [orthogonal_image ht] at he
  have hr := Parabolic.dim_image ((C.B.orthogonal P).comap (T^i)) (T^i)
  rw [Submodule.map_comap_eq,inf_eq_left.mpr (ker_le_comap _)] at hr
  have hh := (T^i).finrank_range_add_finrank_ker
  unfold powerRank
  omega

theorem selfdual (hp : C.Null P) (hd : 2 * finrank ℂ P = finrank ℂ V) :
    C.B.orthogonal P = P := by
  have he := C.dim_perp P
  exact (Submodule.eq_of_le_of_finrank_eq (fun _ hy _ hx ↦ hp _ hx _ hy :
    P ≤ C.B.orthogonal P) (by omega)).symm

theorem half_bound (ht : T ∈ C.g) (hp : C.Null P)
    (hd : 2 * finrank ℂ P = finrank ℂ V) (i : ℕ) :
    powerRank T (2*i) ≤ 2 * finrank ℂ (P.map (T^i)) ∧
    (powerRank T (2*i) = 2 * finrank ℂ (P.map (T^i)) → piece T i ≤ P) := by
  let U := range (T^i)
  let R := U ⊓ P
  have h₁ := outer_rank ht P i
  rw [selfdual hp hd] at h₁
  have h₂ := Parabolic.dim_image R (T^i)
  have h₃ := slice T i i
  rw [← two_mul] at h₃
  have hm : finrank ℂ (R.map (T^i)) ≤ finrank ℂ (P.map (T^i)) :=
    Submodule.finrank_mono (Submodule.map_mono inf_le_right)
  have hl : ker (T^i) ⊓ R ≤ piece T i := inf_le_inf_left _ inf_le_left
  have hi := Submodule.finrank_mono hl
  change finrank ℂ R + _ = _ at h₁
  change powerRank T (2*i) + finrank ℂ (piece T i) = _ at h₃
  refine ⟨by omega,fun he ↦ ?_⟩
  rw [← Submodule.eq_of_le_of_finrank_eq hl (by omega)]
  exact inf_le_right.trans inf_le_right

theorem uniqueness (ht : T ∈ C.g) (hp : C.Null P)
    (hd : 2 * finrank ℂ P = finrank ℂ V)
    (he : ∀ i, powerRank T (2*i) = 2 * finrank ℂ (P.map (T^i))) :
    space T ≤ P := space_le fun i ↦ (half_bound ht hp hd i).2 (he i)

/-- A parabolic flag of a skew endomorphism with a prescribed GL type
and no residual classical block. -/
def Inducing (C : ClassicalSpace V) (T : Module.End ℂ V) (xs : DualPart)
    (P : Submodule ℂ V) : Prop :=
  C.Null P ∧ 2 * finrank ℂ P = finrank ℂ V ∧
  ∃ h : ∀ x ∈ P, T x ∈ P, HasColumns (T.restrict h) xs

theorem inducing_iff (ht : T ∈ C.g) (hc : HasColumns T (glRaw [] xs)) (hs : xs.SortedGE) :
    Inducing C T xs P ↔ P = space T := by
  constructor
  · rintro ⟨hp,hd,h,hg⟩
    have hl := uniqueness ht hp hd (by
      intro i
      rw [even_rank hc hs,restrict_rank h,hg i])
    exact (Submodule.eq_of_le_of_finrank_eq hl ((dim_space hc hs).trans hg.size)).symm
  · rintro rfl
    exact ⟨null ht,dim_half hc hs,invariant T,block_columns hc hs⟩

end BMSZ.Orbit.HalfFlag
