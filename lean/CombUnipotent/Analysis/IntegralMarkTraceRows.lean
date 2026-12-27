import CombUnipotent.Analysis.IntegralMarkTraceExact

/-! # Differentials of the primitive determinant characters -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace.MomentTangent
open BMSZ.Analysis.SectionTen.Moment

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {p : Module.End ℂ V} {q : Module.End ℂ W}
  {U A : Submodule ℂ V} {Z : Submodule ℂ W}


variable {x : Module.End ℂ V}

omit [FiniteDimensional ℂ V] in
theorem stable_grade (hp : p ∈ C.k) (a : ℂ) : Preserves p (C.S.eigenspace a) := by
  intro y hy
  rw [Module.End.mem_eigenspace_iff,commutes_grading hp,Module.End.mem_eigenspace_iff.mp hy,map_smul]

omit [FiniteDimensional ℂ V] in
theorem stable_end (hp : p ∈ central C x) (n : ℕ) (a : ℂ) :
    Preserves p (C.kernelEnd x n a) := by
  intro y hy
  obtain ⟨he,hg,v,rfl⟩ := (C.mem_kernelEnd _ _ _ _).mp hy
  obtain ⟨hp,hc⟩ := mem_central.mp hp
  rw [C.mem_kernelEnd,commutes_grading hp,hg,map_smul]
  have hu := DFunLike.congr_fun hc.symm.eq ((x^n) v)
  change x (p ((x^n) v)) = p (x ((x^n) v)) at hu
  rw [hu,he,map_zero]
  exact ⟨rfl,rfl,p v,DFunLike.congr_fun (hc.pow_right n).symm.eq v⟩

def rowTrace (C : ClassicalSpace V) (x p : Module.End ℂ V) (n : ℕ) (a : ℂ) :=
  tr p (C.kernelEnd x n a) - tr p (C.kernelEnd x (n+1) a)

def primitive (hp : p ∈ central C x) (n : ℕ) (a : ℂ) :
    Module.End ℂ (C.kernelEndPiece x n a) :=
  let A := (C.kernelEnd x (n+1) a).comap (C.kernelEnd x n a).subtype
  A.mapQ A (restricted (stable_end hp n a)) (fun v hv ↦ stable_end hp (n+1) a v.val hv)

theorem trace_primitive (hp : p ∈ central C x) (n : ℕ) (a : ℂ) :
    LinearMap.trace ℂ _ (primitive hp n a) = rowTrace C x p n a := by
  let A := (C.kernelEnd x (n+1) a).comap (C.kernelEnd x n a).subtype
  have h := trace_exact (stable_end hp n a) (stable_end hp (n+1) a)
    (C.kernelEnd_succ_le x n a) A.mkQ A.mkQ_surjective
    (fun _ ↦ Submodule.Quotient.mk_eq_zero _) (q := primitive hp n a) (fun _ ↦ rfl)
  rw [rowTrace,h,add_sub_cancel_left]

theorem trace_subspace (hu : Preserves p U) (ha : Preserves p A)
    (hl : A ≤ U) (hp : ∀ x ∈ U, p x ∈ A) : tr p U = tr p A := by
  let i := Submodule.inclusion hl
  let l := p.restrict (p := U) (q := A) hp
  have h : restricted hu = i ∘ₗ l := rfl
  rw [hu.trace,ha.trace,h,trace_comp_comm']
  rfl

omit [FiniteDimensional ℂ V] in
theorem trace_zero {T : Submodule ℂ V} (h : ∀ x ∈ T, p x = 0) : tr p T = 0 := by
  have hp : Preserves p T := fun x hx ↦ by rw [h x hx]; exact Submodule.zero_mem _
  have hz : restricted hp = 0 := LinearMap.ext fun x ↦ Subtype.ext (h x x.prop)
  rw [hp.trace,hz,map_zero]

theorem trace_split (hu : Preserves p U) (ha : Preserves p A) (hc : IsCompl U A) :
    LinearMap.trace ℂ V p = tr p U + tr p A := by
  let i := Submodule.prodEquivOfIsCompl _ _ hc
  rw [hu.trace,ha.trace,← trace_prodMap',← trace_conj' _ i]
  congr 1
  apply LinearMap.ext
  intro x
  obtain ⟨⟨x,y⟩,rfl⟩ := i.surjective x
  change p (i (x,y)) = i (((restricted hu).prodMap (restricted ha)) (i.symm (i (x,y))))
  rw [LinearEquiv.symm_apply_apply]
  exact map_add p x.val y.val

theorem trace_opposite (hp : p ∈ C.k) :
    tr p (C.S.eigenspace (-1)) = - tr p (C.S.eigenspace 1) := by
  have h := trace_split (stable_grade hp 1) (stable_grade hp (-1)) C.grading_isCompl
  rw [C.trace_g hp.1] at h
  exact eq_neg_of_add_eq_zero_right h.symm

end BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
