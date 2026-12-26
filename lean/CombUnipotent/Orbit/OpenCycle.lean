import CombUnipotent.Orbit.OpenOrbit
import CombUnipotent.Orbit.IndexTransport

/-! # Definition A.2 by relatively open intersections and centralizer indices -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace SYD

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {X Y : Module.End ℂ V} {l m : ℕ}
  {P : Submodule ℂ V} {A : Set (Module.End ℂ V)} {u v : Cycle}

theorem RealOrbit.iff_point (hx : RealElement C X) (hy : RealElement C Y)
    (he : X^l = 0) (hf : Y^m = 0) :
    RealOrbit C X Y ↔ point (hx.read l) = point (hy.read m) := by
  rw [← real_orbit_iff hx hy he hf]
  exact ⟨fun ⟨e,h⟩ ↦ ⟨e,h.toPreserves.group,h.act⟩,fun ⟨e,h,g⟩ ↦ ⟨e,⟨rfl,rfl,h.1,h.2⟩,g⟩⟩

omit [FiniteDimensional ℂ V] in
theorem RealOrbit.open_iff (h : RealOrbit C X Y) : OpenOrbit C X A ↔ OpenOrbit C Y A := by
  have he : {T | T ∈ A ∧ RealOrbit C X T} = {T | T ∈ A ∧ RealOrbit C Y T} := by
    ext T
    exact and_congr_right fun _ ↦ ⟨h.symm.trans,h.trans⟩
  unfold OpenOrbit
  rw [he]

/-- The intersection and its relative topology determine support. The
coefficient is tested at every point of the intersection. -/
structure OpenCycle (C : ClassicalSpace V) (P : Submodule ℂ V) (A : Set (Module.End ℂ V))
    (l : ℕ) (u : Cycle) : Prop where
  support : ∀ p, p ∈ u.support ↔ ∃ (X : Module.End ℂ V) (hx : RealElement C X),
    X ∈ A ∧ X^l = 0 ∧ OpenOrbit C X A ∧ point (hx.read l) = p
  weight : ∀ (X : Module.End ℂ V) (hx : RealElement C X), X ∈ A → OpenOrbit C X A →
    u (point (hx.read l)) = orbitIndex C X P

omit [FiniteDimensional ℂ V] in
theorem OpenCycle.unique (hu : OpenCycle C P A l u) (hv : OpenCycle C P A l v) : u = v := by
  ext p
  by_cases hp : p ∈ u.support
  · obtain ⟨X,hx,ha,_,ho,rfl⟩ := (hu.support p).mp hp
    exact (hu.weight X hx ha ho).trans (hv.weight X hx ha ho).symm
  · have hp' : p ∉ v.support := mt ((hv.support p).trans (hu.support p).symm).mp hp
    exact (Finsupp.notMem_support_iff.mp hp).trans (Finsupp.notMem_support_iff.mp hp').symm

theorem OpenCycle.orbit_iff (hu : OpenCycle C P A l u)
    (ha : ∀ Y ∈ A, RealElement C Y ∧ Y^l = 0) (hx : RealElement C X) (he : X^m = 0) :
    OpenOrbit C X A ↔ point (hx.read m) ∈ u.support := by
  rw [hu.support]
  constructor
  · intro h
    obtain ⟨Y,hy,ho⟩ := h.1
    obtain ⟨hr,hk⟩ := ha Y hy
    exact ⟨Y,hr,hy,hk,ho.open_iff.mp h,(RealOrbit.iff_point hr hx hk he).mp ho.symm⟩
  · rintro ⟨Y,hy,_,hk,ho,hp⟩
    exact ((RealOrbit.iff_point hy hx hk he).mpr hp).open_iff.mp ho

theorem OpenCycle.index_eq (hu : OpenCycle C P A l u)
    (ha : ∀ Z ∈ A, RealElement C Z ∧ Z^l = 0) (hx : X ∈ A) (hy : Y ∈ A)
    (ho : OpenOrbit C X A) (he : RealOrbit C X Y) :
    orbitIndex C X P = orbitIndex C Y P := by
  obtain ⟨hr,hk⟩ := ha X hx
  obtain ⟨hs,hf⟩ := ha Y hy
  have hi := hu.weight _ hr hx ho
  rw [(RealOrbit.iff_point hr hs hk hf).mp he,hu.weight _ hs hy (he.open_iff.mp ho)] at hi
  exact_mod_cast hi.symm

end BMSZ.Orbit
