import CombUnipotent.Orbit.Eigenflag.DualPoint

/-! # Injectivity on tangent vectors and generation modulo the square -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open TrivSqZeroExt

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {f : A →ₐ[K] B} {p : B →ₐ[K] K}

/-- Dual-number injectivity forces the image ideal to span
the point ideal modulo its square. -/
theorem tangent_injective.cotangent (h : tangent_injective p f) :
    RingHom.ker p.toRingHom ≤
      (RingHom.ker (p.comp f).toRingHom).map f.toRingHom ⊔ RingHom.ker p.toRingHom ^ 2 := by
  let I := RingHom.ker p.toRingHom
  let J := (RingHom.ker (p.comp f).toRingHom).map f.toRingHom
  intro b hb
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff
    ((J ⊔ I^2).restrictScalars K) b).mp
  intro l hl
  have hz : ∀ z ∈ J ⊔ I^2, l z = 0 := (Submodule.mem_dualAnnihilator l).mp hl
  let u := dual_point p l (fun z h ↦ hz z (Submodule.mem_sup_right h))
  let v := (inlAlgHom K K K).comp p
  have he : u.comp f = v.comp f := by
    apply AlgHom.ext
    intro a
    refine TrivSqZeroExt.ext rfl ?_
    change l (f a - algebraMap K B (p (f a))) = 0
    apply hz
    apply Submodule.mem_sup_left
    rw [← f.commutes,← map_sub]
    exact Ideal.mem_map_of_mem _ (by simp [RingHom.mem_ker])
  have e := congrArg (fun w : B →ₐ[K] TrivSqZeroExt K K ↦ (w b).snd)
    (h u v (fun _ ↦ rfl) (fun _ ↦ rfl) he)
  change l (b - algebraMap K B (p b)) = 0 at e
  change p b = 0 at hb
  rwa [hb,map_zero,sub_zero] at e

end BMSZ.Orbit.Eigenflag
