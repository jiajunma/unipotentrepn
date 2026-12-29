import CombUnipotent.Annihilator.TwistedWeight

/-! # Weights after inverting a negative root operator -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {I : Type} {Y : HighestLabels B I}
variable {a : R.simples} {r : RootLift a} {M : Fibre D.U}

namespace RootLift
variable (r : RootLift a) {N : Fibre D.U}

/-- A vector whose denominator can be cleared is a sum of weight vectors.
Inverting the denominator raises each of the finitely many weights. -/
theorem localization_basis (t : Denominators (D.gen r.f) M N)
    (onto : Function.Surjective (N.d (D.gen r.f))) (h : B.WeightBasis M) :
    B.WeightBasis N := by
  obtain ⟨ι,b,ω,hb⟩ := h
  let F := LinearEquiv.ofBijective (N.d (D.gen r.f)) ⟨t.inj,onto⟩
  let S := Submodule.span ℂ (B.eigenvectors N)
  have inv (x : N.V) (hx : x ∈ S) : F.symm x ∈ S := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨μ,hμ⟩ := hx
      refine Submodule.subset_span
        (show F.symm x ∈ B.eigenvectors N from ⟨μ+a.val.val,(r.down_iff N t.inj _ _).mp ?_⟩)
      change F (F.symm x) ∈ B.spaceAt N μ
      rwa [F.apply_symm_apply]
    | zero => rw [map_zero]; exact S.zero_mem
    | add _ _ _ _ hy hz => rw [map_add]; exact S.add_mem hy hz
    | smul c _ _ hy => rw [map_smul]; exact S.smul_mem c hy
  apply Flag.weightBasis_of_span
  intro x _
  obtain ⟨n,v,hv⟩ := t.clear x
  have hv' : ((N.d (D.gen r.f))^n) x ∈ S := by
    rw [hv,← Flag.decomposition b v,map_sum]
    apply Submodule.sum_mem
    intro i hi
    rw [map_smul]
    exact S.smul_mem _ (Submodule.subset_span
      (show t.loc (b i) ∈ B.eigenvectors N from
        ⟨ω i,fun H ↦ by rw [← t.linear,hb i H,map_smul]⟩))
  clear hv
  induction n with
  | zero => rwa [pow_zero,one_apply_eq_self] at hv'
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp] at hv'
    exact ih (by simpa only [F.symm_apply_apply] using
      (show F.symm (F (((N.d (D.gen r.f))^n) x)) ∈ S from inv _ hv'))

/-- No finiteness is needed for the equality, only invertibility. -/
theorem localization_rank (t : Denominators (D.gen r.f) M N)
    (onto : Function.Surjective (N.d (D.gen r.f))) (μ : B.Weight) :
    finrank ℂ (B.spaceAt N (μ+a.val.val)) = finrank ℂ (B.spaceAt N μ) := by
  let f : B.spaceAt N (μ+a.val.val) →ₗ[ℂ] B.spaceAt N μ :=
    (N.d (D.gen r.f)).restrict (fun x hx ↦ (r.down_iff N t.inj μ x).mpr hx)
  refine (LinearEquiv.ofBijective f
    ⟨fun _ _ h ↦ Subtype.ext (t.inj (congrArg Subtype.val h)),?_⟩).finrank_eq
  intro y
  obtain ⟨x,hx⟩ := onto y.val
  exact ⟨⟨x,(r.down_iff N t.inj _ x).mp (by rw [hx]; exact y.prop)⟩,Subtype.ext hx⟩

end RootLift
end BMSZ.Counting.Continuation.AV
