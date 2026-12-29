import CombUnipotent.AC.FibreMove

/-! # Conjugation preserves the full twisted relation subspace -/

noncomputable section
namespace BMSZ.AC.Joint
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}

variable {M : Type} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M} {d : Compatible s v}
  {y : Module.End ℂ V} {u : G}
  {i : (orbitRanks Q ys).points} {j : (orbitRanks P xs).points}
  {f f' : W →ₗ[ℂ] V} {A : Generator s ys}

omit [FiniteDimensional ℂ V] in
theorem vacuum_eq (s : Cover G Q) {a b u : G} (he : b*u = u*a) :
    s.vacuum b = s.vacuum a := by
  have h := congrArg s.vacuum he
  rw [map_mul,map_mul,mul_comm (s.vacuum u)] at h
  exact mul_right_cancel₀ (isUnit_iff_ne_zero.mp ((Group.isUnit u).map s.vacuum)) h

variable {e : Fibre M (P.momentRight Q f) ≃ₗ[ℂ] A.space}
  (d : Compatible s v) (h : Sends s t f f' u 1) (hf : f' ∈ incident P Q A.base j)
  (he : FibreMove v A u (P.momentRight Q f) e)

include he in
theorem intertwine_kernel (a : s.stabilizer f) (b : At s A.base)
    (hb : b.val*u = u*a.val) (x : Fibre M (P.momentRight Q f)) :
    e (d.joint t f a x) = s.vacuum b.val • A.action b (e x) := by
  obtain ⟨x,rfl⟩ := (multiple M (point (P.momentRight Q f)).asIdeal).mkQ_surjective x
  rw [d.joint_mk,map_smul,vacuum_eq s hb]
  exact congrArg (s.vacuum a.val • ·) (he _ _ hb x)

include h hf he

theorem relation_image :
    (moving (d.joint t f)).map e.toLinearMap = relations A f' := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,x,_,rfl⟩
    have ha := h.conj a.prop
    let b : At s A.base := ⟨_,source_mem hf (s.stabilizer_matches t (f := f') ⟨_,ha⟩)⟩
    have hb : b.val*u = u*a.val := inv_mul_cancel_right _ _
    change e (d.joint t f a x - x) ∈ relations A f'
    rw [map_sub,intertwine_kernel d he a b hb]
    exact diff _ A.action b ha (e x)
  apply Submodule.span_le.mpr
  rintro _ ⟨b,hb,x,rfl⟩
  obtain ⟨y,rfl⟩ := e.surjective x
  have ha : u⁻¹*b.val*u ∈ s.stabilizer f := by
    simpa only [inv_inv] using h.inverse.conj hb
  let a : s.stabilizer f := ⟨_,ha⟩
  have heq : b.val*u = u*a.val := by
    change b.val*u = u*(u⁻¹*b.val*u)
    rw [← mul_assoc,mul_inv_cancel_left]
  refine ⟨_,diff_mem _ a (Submodule.mem_top : y ∈ (⊤ : Submodule ℂ _)),?_⟩
  change e (d.joint t f a y - y) = _
  rw [map_sub,intertwine_kernel d he a b heq]

theorem relation_equiv :
    ∃ E : (Fibre M (P.momentRight Q f) ⧸ moving (d.joint t f)) ≃ₗ[ℂ] Space A.action f',
      ∀ y, E ((moving (d.joint t f)).mkQ y) = quot A.action f' (e y) := by
  let q := (relations A f').mkQ.comp e.toLinearMap
  have ho : Function.Surjective q := (relations A f').mkQ_surjective.comp e.surjective
  have heq : q.ker = moving (d.joint t f) := by
    unfold q
    rw [LinearMap.ker_comp,Submodule.ker_mkQ,
      ← relation_image d h hf he,Submodule.comap_map_eq_of_injective e.injective]
  exact quotient_equiv q ho heq

end BMSZ.AC.Joint
