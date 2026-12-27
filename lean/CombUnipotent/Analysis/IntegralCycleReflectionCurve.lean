import CombUnipotent.Analysis.IntegralCycleReflectionFormula

/-!
# Lifting a stabilizer curve for the differential in Lemma 8.23

Choose the partner which fixes the orthogonal complement of the image.
For its velocity subtract the deleted block from any infinitesimal lift.
Only the projected matrix entries are differentiated.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open scoped Classical

variable {V W G H : Type*} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}
  {s : PolarOrbit.Cover G D} {t : PolarOrbit.Cover H C}
  {f : V →ₗ[ℂ] W} {p : Module.End ℂ V} {k : ℂ → H} {xs : DualPart}
  (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)

include hd hf

theorem plain_velocity (hk : ker f = ker (C.momentLeft D f))
    (hp : p ∈ central C (C.momentLeft D f)) :
    ∃ q, Joint C D f p q ∧ ∀ y ∈ ker (C.bilAdjoint D f), q y = 0 := by
  obtain ⟨q,m⟩ := joint_lift hd hf hk hp
  have h := mem_deleted.mp (proj_block hk hd hf m.right)
  refine ⟨q - proj hk * q * proj hk,⟨m.left,D.k.sub_mem m.right h.1,fun x ↦ ?_⟩,?_⟩
  · rw [LinearMap.sub_apply,h.2,m.fixed,sub_zero]
  intro y hy
  have hq : q y ∈ ker (C.bilAdjoint D f) := by
    rw [mem_ker,m.adjoint,mem_ker.mp hy,map_zero]
  rw [LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,proj_ker hk _ hy,
    proj_ker hk _ hq,sub_self]

theorem curve_partner (hx : HasColumns (C.momentLeft D f) xs)
    (hy : Below (C.momentRight D f) (DualPart.momentDescent xs (finrank ℂ W)))
    (h : DualPart.RegularDescent xs (finrank ℂ W))
    (hp : p ∈ central C (C.momentLeft D f)) (hk : Curve (dualCover t) (C.momentLeft D f) p k)
    (s : PolarOrbit.Cover G D) :
    ∃ (q : Module.End ℂ W) (l : ℂ → G), Joint C D f p q ∧
      Curve s (C.momentRight D f) q l ∧ ∀ z, s.Matches t f (l z) (k z) := by
  have hker := full_image hd h hx hy
  obtain ⟨q,m,hq⟩ := plain_velocity hd hf hker hp
  have hh (z : ℂ) : ∃ i, s.Matches t f i (k z) ∧ Plain C D f (s.rep i) ∧ (z = 0 → i = 1) := by
    by_cases hz : z = 0
    · subst z
      rw [hk.origin]
      exact ⟨1,fun x ↦ by rw [map_one,map_one]; rfl,fun _ _ ↦ by rw [map_one]; rfl,
        fun _ ↦ rfl⟩
    have he : (t.rep (k z)).conj (C.momentLeft D f) = C.momentLeft D f := by
      apply LinearMap.ext
      intro x
      change t.rep (k z) (C.momentLeft D f ((t.rep (k z)).symm x)) = _
      have hm : Central C (C.momentLeft D f) (t.rep (k z)) := hk.central z
      rw [← hm.commute,LinearEquiv.apply_symm_apply]
    obtain ⟨i,hi⟩ := s.exists_match t hd hf h hx hy he
    obtain ⟨j,hj,hplain⟩ := hi.plain_partner hd hf hker
    exact ⟨j,hj,hplain,fun h ↦ (hz h).elim⟩
  choose l hl hb h₀ using hh
  refine ⟨q,l,m,⟨h₀ 0 rfl,fun z ↦ (hl z).source_rows,?_⟩,hl⟩
  intro y φ
  obtain ⟨x,a,hx,ha,rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp
    (C.isCompl_range_ker_bilAdjoint D f hker).codisjoint y
  obtain ⟨v,rfl⟩ := hx
  have hφ : HasDerivAt (fun z ↦ φ (f (t.rep (k z) v))) (φ (f (p v))) 0 :=
    hk.velocity v (φ ∘ₗ f)
  simp only [map_add,hb _ a ha,hl _ v,m.fixed,hq a ha,add_zero]
  exact hφ.add_const _

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
