import CombUnipotent.Analysis.IntegralLeviDatum

/-! # Two admissible lines have equal first variation in every regular direction -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded BMSZ.Orbit.MYD _root_.ILS
open scoped Classical
universe u
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {x : Module.End ℂ V}
  {η : G →* ℂ} {E F : ILS} {b : Kind} {χ : G → ℂ}
  {A B : isotropy C x →* ℂ} {g : V ≃ₗ[ℂ] V}


def Velocity (r : ℂ → isotropy C x) (p : Module.End ℂ V) :=
  ∀ v : V, ∀ φ : Module.Dual ℂ V, HasDerivAt (fun z ↦ φ ((r z).val v)) (φ (p v)) 0

variable {r : ℂ → isotropy C x} {p : Module.End ℂ V}

omit [FiniteDimensional ℂ V] in
theorem Velocity.central (h : Velocity r p) (h' : Velocity (fun z ↦ (r z)⁻¹) (-p)) :
    p ∈ central C x := by
  have hm (q : Module.End ℂ V) (he : ∀ z v, q ((r z).val v) = (r z).val (q v)) (v : V) :
      q (p v) = p (q v) := by
    apply sub_eq_zero.mp
    apply C.nondegenerate.2
    intro w
    have h₀ := h v (C.B w ∘ₗ q)
    simp only [comp_apply,he] at h₀
    rw [map_sub,sub_eq_zero]
    exact h₀.unique (h (q v) (C.B w))
  rw [mem_central,C.mem_k]
  have hg := hm C.S (fun z ↦ (r z).prop.2.grade)
  refine ⟨⟨?_,LinearMap.ext fun v ↦ ?_⟩,LinearMap.ext fun v ↦ (hm x
    (fun z ↦ (r z).prop.2.commute) v).symm⟩
  · intro v w
    have he (z : ℂ) : C.B ((r z).val v) w = C.B v ((r z).val.symm w) := by
      have e := (C.mem_complexK.mp (r z).prop.1).1 v ((r z).val.symm w)
      rw [LinearEquiv.apply_symm_apply] at e
      exact e
    have h₀ := h v (C.B.flip w)
    change HasDerivAt (fun z ↦ C.B ((r z).val v) w) (C.B (p v) w) 0 at h₀
    simp_rw [he] at h₀
    have h₁ : C.B (p v) w = C.B v ((-p) w) := h₀.unique (h' w (C.B v))
    rw [h₁,LinearMap.neg_apply,map_neg,neg_add_cancel]
  rw [theta_apply,hg,C.S_sq]

omit [FiniteDimensional ℂ V] in
theorem Velocity.path (s : PolarOrbit.Cover G C) (h : Velocity r p) (h₀ : r 0 = 1) :
    ∃ k : ℂ → G, Curve s x p k ∧ ∀ z, s.rep (k z) = (r z).val := by
  have hv (z : ℂ) : ∃ i : G, (z = 0 → i = 1) ∧ s.rep i = (r z).val := by
    by_cases hz : z = 0
    · exact ⟨1,fun _ ↦ rfl,by rw [hz,h₀,map_one];rfl⟩
    obtain ⟨i,hi⟩ := s.onto _ (r z).prop.1
    exact ⟨i,fun h ↦ (hz h).elim,hi⟩
  choose k hk he using hv
  exact ⟨k,⟨hk 0 rfl,fun z ↦ by rw [he];exact (r z).prop.2,
    fun v φ ↦ by simp_rw [he];exact h v φ⟩,he⟩

omit [FiniteDimensional ℂ V] in
theorem Datum.same_derivative (e f : Datum s x) (h₀ : r 0 = 1)
    (h : Velocity r p) (h' : Velocity (fun z ↦ (r z)⁻¹) (-p))
    {a b : ℂ} (he : HasDerivAt (fun z ↦ e.twist (r z)) a 0)
    (hf : HasDerivAt (fun z ↦ f.twist (r z)) b 0) : a = b := by
  obtain ⟨k,hk,hr⟩ := h.path s h₀
  have hχ (d : Datum s x) (z : ℂ) :
      d.twist (r z) = s.vacuum (k z) * d.action (k z) := by
    rw [action,unvacuum_at _ (hk.central z)]
    exact congrArg d.twist (Subtype.ext (hr z).symm)
  have hu (d : Datum s x) {a : ℂ} (hd : HasDerivAt (fun z ↦ d.twist (r z)) a 0) :
      UnitDerivative (fun z ↦ d.twist (r z) ^ 2) (2*a) := by
    have hs : UnitDerivative (fun z ↦ d.twist (r z)) a := ⟨by rw [h₀,map_one],hd⟩
    simpa using hs.pow 2
  have ht (d : Datum s x) : UnitDerivative (fun z ↦ d.action (k z) ^ 2)
      (tr (ad p) (central C x)) :=
    ⟨by rw [hk.origin,d.action_one,one_pow],d.square p (h.central h') k hk⟩
  have eq : (fun z ↦ e.twist (r z) ^ 2 * f.action (k z) ^ 2) =
      (fun z ↦ f.twist (r z) ^ 2 * e.action (k z) ^ 2) := by
    funext z
    rw [hχ,hχ]
    ring
  have hv := ((hu e he).mul (ht f)).derivative
  rw [eq] at hv
  exact mul_left_cancel₀ two_ne_zero (add_right_cancel
    (hv.unique ((hu f hf).mul (ht e)).derivative))

end BMSZ.Analysis.SectionTen.Moment.Cycle
