import CombUnipotent.Theory.GoodOscillatorTriangle

/-!
# The two triangular evaluations under an algebra isomorphism

Pull back the three subspaces and the two linear forms along the
inverse. In particular the half sum used in the two shifts is the
same on the corresponding diagonal generators.
-/

noncomputable section
namespace BMSZ.Theory.GoodOscillator.Triangle

variable {B C : Type} [Ring B] [Ring C] [Algebra ℂ B] [Algebra ℂ C]
  {g : Submodule ℂ B} {k : Submodule ℂ C} {n : ℕ}
  (T : Triangle g n) (e : B ≃ₐ[ℂ] C)
  (h : ∀ x, x ∈ k ↔ e.symm x ∈ g)

def back (U : Submodule ℂ B) : U.comap e.symm.toLinearMap →ₗ[ℂ] U :=
  (e.symm.toLinearMap.comp (U.comap e.symm.toLinearMap).subtype).codRestrict U
    (fun x ↦ x.prop)

def transport : Triangle k n where
  upper := T.upper.comap e.symm.toLinearMap
  lower := T.lower.comap e.symm.toLinearMap
  torus := T.torus.comap e.symm.toLinearMap
  pos := fun {x} hx ↦ (h x).mpr (T.pos hx)
  neg := fun {x} hx ↦ (h x).mpr (T.neg hx)
  diag := fun {x} hx ↦ (h x).mpr (T.diag hx)
  decompose x hx := by
    obtain ⟨p,m,t,he⟩ := T.decompose _ ((h x).mp hx)
    refine ⟨⟨e p,?_⟩,⟨e m,?_⟩,⟨e t,?_⟩,?_⟩
    · change e.symm (e p.val) ∈ T.upper
      rw [AlgEquiv.symm_apply_apply]
      exact p.prop
    · change e.symm (e m.val) ∈ T.lower
      rw [AlgEquiv.symm_apply_apply]
      exact m.prop
    · change e.symm (e t.val) ∈ T.torus
      rw [AlgEquiv.symm_apply_apply]
      exact t.prop
    · simpa only [AlgEquiv.apply_symm_apply,map_add] using congrArg e he
  coordinates := T.coordinates.comp (back e T.torus)
  rho := T.rho.comp (back e T.torus)

variable {T} {l : List ℂ}

def Evaluations.transport (F : T.Evaluations l) : (T.transport e h).Evaluations l where
  forward := F.forward.comp e.symm.toLinearMap
  backward := F.backward.comp e.symm.toLinearMap
  first := by change F.forward (e.symm 1) = 1; rw [map_one,F.first]
  second := by change F.backward (e.symm 1) = 1; rw [map_one,F.second]
  pos p x := by
    change F.forward (e.symm (x * p.val)) = 0
    rw [map_mul]
    exact F.pos (back e T.upper p) _
  neg m x := by
    change F.forward (e.symm (m.val * x)) = 0
    rw [map_mul]
    exact F.neg (back e T.lower m) _
  opposite_pos p x := by
    change F.backward (e.symm (p.val * x)) = 0
    rw [map_mul]
    exact F.opposite_pos (back e T.upper p) _
  opposite_neg m x := by
    change F.backward (e.symm (x * m.val)) = 0
    rw [map_mul]
    exact F.opposite_neg (back e T.lower m) _
  shift t x := by
    change F.forward (e.symm (x * t.val)) = _
    rw [map_mul]
    exact F.shift (back e T.torus t) _
  opposite_shift t x := by
    change F.backward (e.symm (t.val * x)) = _
    rw [map_mul]
    exact F.opposite_shift (back e T.torus t) _

theorem Evaluations.transport_forward (F : T.Evaluations l) (x : B) :
    (F.transport e h).forward (e x) = F.forward x := by
  change F.forward (e.symm (e x)) = _
  rw [AlgEquiv.symm_apply_apply]

theorem Evaluations.transport_backward (F : T.Evaluations l) (x : B) :
    (F.transport e h).backward (e x) = F.backward x := by
  change F.backward (e.symm (e x)) = _
  rw [AlgEquiv.symm_apply_apply]

end BMSZ.Theory.GoodOscillator.Triangle
