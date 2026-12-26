import CombUnipotent.Orbit.RealFibre
import CombUnipotent.Orbit.WittCoordinates

/-! # The real parabolic family on the original classical space -/

noncomputable section

namespace BMSZ.Orbit.Isotropic
open Module LinearMap ClassicalSpace Analysis SYD

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} (hp : Isotropic C P) {s : Kind}
  {N : Module.End ℂ (middle C P)} {M : Set (Module.End ℂ (middle C P))}
  {X : Module.End ℂ (Blocks C P)} {Y : Module.End ℂ V}
  {l : ℕ} {xs : DualPart}

/-- The translate of the real nilradical by the given Levi element. -/
def realTranslate (N : Module.End ℂ (middle C P)) : Set (Module.End ℂ V) :=
  {Y | ∃ R ∈ Levi.strict C P, C.IsReal R ∧ Y = hp.diagonal 0 N + R}

def realFamily (M : Set (Module.End ℂ (middle C P))) : Set (Module.End ℂ V) :=
  {Y | ∃ N ∈ M, Y ∈ hp.realTranslate N}

def realInductionSet (N : Module.End ℂ (middle C P)) : Set (Module.End ℂ V) :=
  hp.realFamily {N' | RealOrbit hp.adapted.space N N'}

theorem diagonal_real (hn : RealElement hp.adapted.space N) : RealElement C (hp.diagonal 0 N) := by
  refine ⟨hp.diagonal_skew _ hn.skew,fun x ↦ ?_⟩
  have h₀ (w) : hp.partnerEnd 0 w = 0 := by
    apply hp.wittData.dual
    intro u
    rw [hp.partner_end]; simp
  obtain ⟨x,rfl⟩ := hp.coordinates.surjective x
  have hr := (C.rebase_preserves hp.coordinates).real
  rw [hp.diagonal_apply,hr,hr,hp.diagonal_apply,hp.wittData.action,hp.wittData.action]
  simp [h₀,hn.real x.2.1]

theorem realTranslate_iff (hn : RealElement hp.adapted.space N) :
    Y ∈ hp.realTranslate N ↔ RealElement C Y ∧
      (∀ x ∈ P, Y x = 0) ∧ ∀ v : middle C P, Y v - (N v).val ∈ P := by
  have hd := hp.diagonal_real hn
  constructor
  · rintro ⟨R,hr,he,rfl⟩
    refine ⟨⟨C.g.add_mem hd.skew hr.1,fun x ↦ ?_⟩,fun x hx ↦ ?_,fun v ↦ ?_⟩
    · rw [LinearMap.add_apply,map_add,hd.real,he,LinearMap.add_apply]
    · rw [LinearMap.add_apply,hr.2.1 _ hx,hp.diagonal_left 0 N ⟨x,hx⟩]
      simp
    · rw [LinearMap.add_apply,hp.diagonal_middle,add_sub_cancel_left]
      exact hr.2.2 _ (middle_le C P v.prop)
  rintro ⟨hy,hu,hv⟩
  refine ⟨Y - hp.diagonal 0 N,⟨C.g.sub_mem hy.skew hd.skew,?_,?_⟩,?_,by abel⟩
  · intro x hx
    rw [LinearMap.sub_apply,hu x hx,hp.diagonal_left 0 N ⟨x,hx⟩]
    simp
  · intro x hx
    obtain ⟨u,v,rfl⟩ := hp.split_perp hx
    rw [LinearMap.sub_apply,map_add,map_add,hp.diagonal_left,hp.diagonal_middle,hu _ u.prop]
    simpa using hv v
  · intro x
    rw [LinearMap.sub_apply,map_sub,hy.real,hd.real,LinearMap.sub_apply]

theorem coordinate_translate (hn : RealElement hp.adapted.space N) :
    X ∈ Parabolic.fibre hp.adapted.space (pair C P) (C.rebase hp.coordinates) N ↔
      hp.coordinates.conj X ∈ hp.realTranslate N := by
  have h := Conjugate.of_preserves (C.rebase_preserves hp.coordinates) X
  rw [hp.wittData.fibre_iff,hp.realTranslate_iff hn]
  refine and_congr ⟨h.realElement,h.symm.realElement⟩ (and_congr ?_ ?_)
  · have he (u : P) : hp.coordinates.conj X u = hp.coordinates (X (u,0,0)) := by
      simpa [coordinates_apply] using h.act (u,0,0)
    constructor
    · intro hu x hx
      rw [he ⟨x,hx⟩,hu,map_zero]
    · intro hu u
      apply hp.coordinates.injective
      rw [← he,hu u u.prop,map_zero]
  · apply forall_congr'
    intro v
    have he (x) : x ∈ Parabolic.axis P (middle C P) (opposite C P) ↔ hp.coordinates x ∈ P := by
      have ha := Submodule.mem_map_equiv (Parabolic.axis P (middle C P) (opposite C P))
        (e := hp.coordinates) (x := hp.coordinates x)
      rwa [hp.axis_eq,hp.coordinates.symm_apply_apply,iff_comm] at ha
    rw [he,map_sub,← h.act]
    simp [coordinates_apply]

theorem coordinate_family (hm : ∀ N ∈ M, RealElement hp.adapted.space N) (X) :
    X ∈ Parabolic.family hp.adapted.space (pair C P) (C.rebase hp.coordinates) M ↔
      hp.coordinates.conj X ∈ hp.realFamily M :=
  exists_congr fun N ↦ and_congr_right fun h ↦ hp.coordinate_translate (hm N h)

end BMSZ.Orbit.Isotropic
