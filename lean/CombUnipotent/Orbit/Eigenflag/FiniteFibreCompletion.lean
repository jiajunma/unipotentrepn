import CombUnipotent.Orbit.Eigenflag.FibreRadical

/-! # Splitting over the complex points above a base point -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {I : Ideal A}
  {ι : Type*} {x : ι → A →ₐ[k] k}

variable {B : Type*} [CommRing B] [Algebra k B]

/-- Vanishing on an extended point ideal is exactly the
condition of lying over the given point. -/
theorem over_point_iff (f : B →ₐ[k] A) (p : B →ₐ[k] k) (y : A →ₐ[k] k) :
    (RingHom.ker p.toRingHom).map f.toRingHom ≤ RingHom.ker y.toRingHom ↔
      y.comp f = p := by
  rw [Ideal.map_le_iff_le_comap]
  constructor
  · intro h
    ext b
    have hb : b - algebraMap k B (p b) ∈ RingHom.ker p.toRingHom := by
      change p _ = 0
      rw [map_sub,AlgHom.commutes,show algebraMap k k (p b) = p b from rfl,sub_self]
    have hm : (y.comp f) (b - algebraMap k B (p b)) = 0 := h hb
    rw [map_sub,AlgHom.commutes] at hm
    exact sub_eq_zero.mp hm
  · intro h b hb
    change (y.comp f) b = 0
    rw [h]
    exact hb

/-- Completion over a finite fibre of a map of affine schemes,
with every factor indexed by an actual point in the list x. -/
theorem finite_fibre_completion [IsAlgClosed k] [Algebra.FiniteType k A] [Finite ι]
    (f : B →ₐ[k] A) (p : B →ₐ[k] k) (hi : Function.Injective x)
    (hx : ∀ y : A →ₐ[k] k, y.comp f = p ↔ ∃ i, x i = y) :
    ∃ e : AdicCompletion ((RingHom.ker p.toRingHom).map f.toRingHom) A ≃ₐ[k]
        ∀ i, AdicCompletion (RingHom.ker (x i).toRingHom) A,
      ∀ b i, e (AdicCompletion.of _ _ b) i = AdicCompletion.of _ _ b := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  exact split_completion_algebra k (points_comaximal hi)
    (fibre_radical (fun y ↦ (over_point_iff f p y).trans (hx y)))

end BMSZ.Orbit.Eigenflag
