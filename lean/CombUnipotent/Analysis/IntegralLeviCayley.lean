import CombUnipotent.Analysis.IntegralLeviJacobi

/-! # Actual Cayley directions in every complex matrix stabilizer -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open Module LinearMap BMSZ.Orbit
open scoped Classical Topology
open Filter

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {x p : Module.End ℂ V}
  {u v : ℂ → ℂ} {a b : ℂ} {ι : Type*}

variable {G H : Type*} [Group G] [Group H] {s : Cover G C} {t : Cover H D}
  {γ : RootType} {w z : Signs} {η : G →* ℂ} {ν : H →* ℂ} {χ : G → ℂ} {E : ILS}
  {k : ℂ → G}

def side (p : Module.End ℂ V) (c u : ℂ) : Module.End ℂ V := 1 + (u*c) • p

def Ready (p : Module.End ℂ V) (z : ℂ) :=
  LinearMap.det (side p (-(1/2)) z) ≠ 0 ∧ LinearMap.det (side p (1/2) z) ≠ 0

structure Cayley (s : Cover G C) (x p : Module.End ℂ V) (k : ℂ → G) : Prop where
  origin : k 0 = 1
  central : ∀ z, Central C x (s.rep (k z))
  turn : ∀ᶠ z in 𝓝 (0:ℂ), ∀ v, s.rep (k z) (side p (-(1/2)) z v) = side p (1/2) z v

theorem side_near (p : Module.End ℂ V) (c : ℂ) :
    ∀ᶠ z in 𝓝 (0:ℂ), LinearMap.det (side p c z) ≠ 0 :=
  (det_deriv p c).derivative.continuousAt.eventually_ne
    (by rw [(det_deriv p c).unit];exact one_ne_zero)

omit [FiniteDimensional ℂ V] in
theorem turn_commutes {g : V ≃ₗ[ℂ] V} {z : ℂ}
    (hs : Function.Surjective (side p (-(1/2)) z))
    (ht : ∀ v, g (side p (-(1/2)) z v) = side p (1/2) z v)
    (q : Module.End ℂ V) (h : ∀ x, q (p x) = p (q x)) (v : V) :
    q (g v) = g (q v) := by
  obtain ⟨v,rfl⟩ := hs v
  have hs' (a : ℂ) : q (side p a z v) = side p a z (q v) := by
    change q (v + (z*a) • p v) = q v + (z*a) • p (q v)
    rw [map_add,map_smul,h]
  rw [ht,hs',hs',ht]

omit [FiniteDimensional ℂ V] in
theorem side_form (hp : p ∈ C.g) (v w : V) (z : ℂ) :
    C.B (side p (1/2) z v) (side p (1/2) z w) =
    C.B (side p (-(1/2)) z v) (side p (-(1/2)) z w) := by
  simp only [side,LinearMap.add_apply,one_apply_eq_self,LinearMap.smul_apply,
    BilinForm.add_left,BilinForm.add_right,BilinForm.smul_left,BilinForm.smul_right]
  linear_combination z * hp v w

theorem turn_at (s : Cover G C) (hp : p ∈ central C x) {z : ℂ} (hz : Ready p z) :
    ∃ i, Central C x (s.rep i) ∧
      ∀ v, s.rep i (side p (-(1/2)) z v) = side p (1/2) z v := by
  have he (u : Module.End ℂ V) (hu : LinearMap.det u ≠ 0) : Function.Bijective u :=
    (Module.End.isUnit_iff u).mp ((LinearMap.isUnit_iff_isUnit_det u).mpr (isUnit_iff_ne_zero.mpr hu))
  let m := LinearEquiv.ofBijective _ (he _ hz.1)
  let r := LinearEquiv.ofBijective _ (he _ hz.2)
  let g := m.symm.trans r
  have hs : Function.Surjective (side p (-(1/2)) z) := m.surjective
  have ht (v : V) : g (side p (-(1/2)) z v) = side p (1/2) z v :=
    congrArg r (m.symm_apply_apply v)
  have h₀ := (mem_central.mp hp)
  have hu := turn_commutes hs ht C.S (MomentTangent.commutes_grading h₀.1)
  have hg : g ∈ C.complexK := by
    refine C.mem_complexK.mpr ⟨?_,hu⟩
    intro v w
    obtain ⟨v,rfl⟩ := hs v
    obtain ⟨w,rfl⟩ := hs w
    rw [ht,ht,side_form (C.mem_k.mp h₀.1).1]
  obtain ⟨i,hi⟩ := s.onto g hg
  refine ⟨i,?_⟩
  rw [hi]
  exact ⟨⟨hu,turn_commutes hs ht x (fun v ↦ DFunLike.congr_fun h₀.2.symm.eq v)⟩,ht⟩

theorem cayley_exists (s : Cover G C) (hp : p ∈ central C x) : ∃ k, Cayley s x p k := by
  have h (z : ℂ) : ∃ i, (z = 0 → i = 1) ∧ Central C x (s.rep i) ∧
      (Ready p z → ∀ v, s.rep i (side p (-(1/2)) z v) = side p (1/2) z v) := by
    by_cases hz : z = 0
    · subst z
      exact ⟨1,fun _ ↦ rfl,by rw [map_one];exact ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩,by simp [side]⟩
    by_cases hu : Ready p z
    · obtain ⟨i,h₁,h₂⟩ := turn_at s hp hu
      exact ⟨i,fun h ↦ (hz h).elim,h₁,fun _ ↦ h₂⟩
    exact ⟨1,fun _ ↦ rfl,by rw [map_one];exact ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩,fun h ↦ (hu h).elim⟩
  choose k hk hu hv using h
  refine ⟨k,hk 0 rfl,hu,?_⟩
  filter_upwards [side_near p (-(1/2)),side_near p (1/2)] with z h₁ h₂
  exact hv z ⟨h₁,h₂⟩

end BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
