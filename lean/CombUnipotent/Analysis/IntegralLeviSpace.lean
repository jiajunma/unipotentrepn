import CombUnipotent.Analysis.IntegralLeviProjective

/-! # Projective derivatives on actual isotropy representations -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded BMSZ.Orbit.MYD _root_.ILS
open scoped Classical Topology
open Filter
universe u
variable {G V W Y : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {x : Module.End ℂ V}
  {Ω : Set ℂ} {f g : ℂ → ℂ} {a b : ℂ} {ι : Type*}


/-- An isotropy representation after twisting by the vacuum, in any dimension. -/
structure AdmissibleSpace (s : PolarOrbit.Cover G C) (x : Module.End ℂ V)
    (Y : Type*) [AddCommGroup Y] [Module ℂ Y] where
  rep : isotropy C x →* Module.End ℂ Y
  algebraic : ∀ v : Y, ∀ φ : Module.Dual ℂ Y, ∃ P : Poly V,
    ∀ g, φ (rep g v) = ev g.val.toLinearMap P
  square : ∀ p ∈ central C x, ∀ k, ∀ h : Curve s x p k,
    Variation (fun z ↦ ((s.vacuum (k z))⁻¹ ^ 2) •
      (rep ⟨s.rep (k z),s.compact _,h.central z⟩)^2) (tr (ad p) (central C x) • 1)

namespace AdmissibleSpace
variable {r : ℂ → isotropy C x} (R : AdmissibleSpace s x Y)

omit [FiniteDimensional ℂ Y] in
theorem rational (h : RationalEnd Ω (fun z ↦ (r z).val.toLinearMap)) :
    RationalEnd Ω (fun z ↦ R.rep (r z)) := by
  intro v φ
  obtain ⟨P,hP⟩ := R.algebraic v φ
  simp_rw [hP]
  exact h.eval P

theorem variation (h : RationalEnd Ω (fun z ↦ (r z).val.toLinearMap))
    (h' : RationalEnd Ω (fun z ↦ ((r z)⁻¹).val.toLinearMap))
    (h₀ : r 0 = 1) (hΩ : Ω ∈ 𝓝 0) (L : Module.End ℂ Y) :
    Variation (fun z ↦ R.rep (r z) * L * R.rep (r z)⁻¹) 0 := by
  obtain ⟨p,hp⟩ := h.variation hΩ
  obtain ⟨q,hq⟩ := h'.variation hΩ
  have hh (z) : (r z).val.toLinearMap * ((r z)⁻¹).val.toLinearMap = 1 := by
    change ((r z) * (r z)⁻¹).val.toLinearMap = _
    rw [mul_inv_cancel];rfl
  have hv := hp.inverse (by rw [h₀];rfl) hh hq
  subst q
  have h₁ : Velocity r p := hp
  have h₂ : Velocity (fun z ↦ (r z)⁻¹) (-p) := hq
  obtain ⟨k,hk,he⟩ := h₁.path s h₀
  have hi (z) : s.rep (k z)⁻¹ = ((r z)⁻¹).val := by rw [map_inv,he];rfl
  have hk' : Curve s x (-p) (fun z ↦ (k z)⁻¹) := by
    refine ⟨by rw [hk.origin,inv_one],fun z ↦ by rw [hi];exact ((r z)⁻¹).prop.2,?_⟩
    intro v φ
    simp_rw [hi]
    exact h₂ v φ
  have hm := R.square p (h₁.central h₂) k hk
  have hm' := R.square (-p) (Submodule.neg_mem _ (h₁.central h₂)) _ hk'
  have eq (z) : (⟨s.rep (k z),s.compact _,hk.central z⟩ : isotropy C x) = r z :=
    Subtype.ext (he z)
  have eq' (z) : (⟨s.rep (k z)⁻¹,s.compact _,hk'.central z⟩ : isotropy C x) = (r z)⁻¹ :=
    Subtype.ext (hi z)
  simp_rw [eq] at hm
  simp_rw [eq'] at hm'
  obtain ⟨P,hP⟩ := (R.rational h).variation hΩ
  obtain ⟨Q,hQ⟩ := (R.rational (r := fun z ↦ (r z)⁻¹) h').variation hΩ
  exact hP.projective hQ (by rw [h₀,map_one]) (by rw [h₀,inv_one,map_one])
    (fun z ↦ by rw [← map_mul,mul_inv_cancel,map_one]) hm hm'
    (fun z ↦ by rw [← mul_pow,← mul_inv,← map_mul,mul_inv_cancel,map_one,inv_one,one_pow])
    (by rw [hk.origin,map_one,inv_one,one_pow]) (by rw [hk.origin,inv_one,map_one,inv_one,one_pow]) L

end AdmissibleSpace

end BMSZ.Analysis.SectionTen.Moment.Cycle
