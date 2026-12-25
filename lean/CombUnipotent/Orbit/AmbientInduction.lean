import CombUnipotent.Orbit.MatrixInduction
import CombUnipotent.Orbit.IndexTransport
import CombUnipotent.Orbit.WittIndex

/-!
# Matrix induction on the original classical space

The only initial geometric datum is the given real isotropic subspace E.
The representative is now an endomorphism of the original space, and the
weight uses the stabilizer of E in the original real centralizer.
-/

noncomputable section

namespace BMSZ.Orbit.Isotropic
open Module LinearMap Analysis ClassicalSpace Parabolic SYD

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V}
  {s : Kind} {l : ℕ} {N : Module.End ℂ (middle C P)} {L : Submodule ℂ (middle C P)}
  {Y : Module.End ℂ V} {v : Point} {m : Cycle}

def Presents (hp : Isotropic C P) (s : Kind) (N : Module.End ℂ (middle C P))
    (L : Submodule ℂ (middle C P)) (Y : Module.End ℂ V) : Prop :=
  ∃ (A : middle C P →ₗ[ℂ] P) (T : opposite C P →ₗ[ℂ] P),
    (assemble hp.adapted.space (pair C P) N A T).Representative hp.adapted.space
      (pair C P) (orthogonal s) ∧
    range (offDiagonal hp.adapted.space (pair C P) A) ≤ L ∧
    ∀ x : Blocks C P, Y (hp.coordinates x) =
      hp.coordinates ((assemble hp.adapted.space (pair C P) N A T).block x)

variable {hp : Isotropic C P}

/-- Pass from a real endomorphism expressed by (A.4) to a Witt block. -/
theorem witt_of_present {A : middle C P →ₗ[ℂ] P} {T : opposite C P →ₗ[ℂ] P}
    (hy : RealElement C Y)
    (hr : (assemble hp.adapted.space (pair C P) N A T).Representative hp.adapted.space
      (pair C P) (orthogonal s))
    (he : ∀ x, Y (hp.coordinates x) =
      hp.coordinates ((assemble hp.adapted.space (pair C P) N A T).block x)) :
    (assemble hp.adapted.space (pair C P) N A T).WittBlock hp.adapted.space
      (pair C P) (orthogonal s) (C.rebase hp.coordinates) := by
  have h : Conjugate _ _ _ _ _ := ⟨C.rebase_preserves hp.coordinates,he⟩
  refine ⟨⟨hr,hp.bilinear,rfl,(h.symm.realElement hy).real,?_⟩,rfl,?_⟩
  · intro x hx
    rw [mem_axis,hp.wittData.action,mem_axis.mp hx]; simp
  · intro x; rw [hp.wittData.action]

theorem Presents.nilpotent (hr : hp.Presents s N L Y) (he : N^l = 0) :
    Y^(l+2) = 0 := by
  obtain ⟨A,T,_,_,hb⟩ := hr
  have h : Conjugate _ _ _ _ _ := ⟨C.rebase_preserves hp.coordinates,hb⟩
  exact h.nilpotent (WittBlock.nilpotence_bound he)

theorem Presents.kills (hr : hp.Presents s N L Y) : P ≤ ker Y := by
  obtain ⟨A,T,_,_,hb⟩ := hr
  intro x hx
  have he := hb (⟨x,hx⟩,0,0)
  simpa [coordinates_apply] using he

theorem realizes_iff (hp : Isotropic C P) :
    RealizesIn hp.adapted.space (pair C P) (C.rebase hp.coordinates) N s l L v ↔
      ∃ (Y : Module.End ℂ V) (hy : RealElement C Y),
        hp.Presents s N L Y ∧ point (hy.read (l+2)) = v := by
  constructor
  · rintro ⟨A,T,h,ha,rfl⟩
    have e := Conjugate.of_preserves (C.rebase_preserves hp.coordinates)
      (assemble hp.adapted.space (pair C P) N A T).block
    exact ⟨_,e.realElement h.target,⟨A,T,h.toRepresentative,ha,e.act⟩,
      congrArg point (e.read h.target _ _).symm⟩
  · rintro ⟨Y,hy,⟨A,T,hr,ha,hb⟩,rfl⟩
    have e : Conjugate _ _ _ _ _ := ⟨C.rebase_preserves hp.coordinates,hb⟩
    exact ⟨A,T,witt_of_present hy hr hb,ha,congrArg point (e.read _ hy _)⟩

structure AmbientCycle (hp : Isotropic C P) (s : Kind) (N : Module.End ℂ (middle C P))
    (l : ℕ) (L : Submodule ℂ (middle C P)) (m : Cycle) : Prop where
  support : ∀ v, v ∈ m.support ↔ ∃ (Y : Module.End ℂ V) (hy : RealElement C Y),
    hp.Presents s N L Y ∧ point (hy.read (l+2)) = v
  weight : ∀ (Y : Module.End ℂ V) (hy : RealElement C Y), hp.Presents s N L Y →
    m (point (hy.read (l+2))) = orbitIndex C Y P

theorem ambient_iff (hp : Isotropic C P) :
    hp.AmbientCycle s N l L m ↔
      MatrixCycle hp.adapted.space (pair C P) (C.rebase hp.coordinates) N s l L m := by
  constructor
  · intro h
    refine ⟨fun v ↦ (h.support v).trans hp.realizes_iff.symm,?_⟩
    intro A T ha ht
    have e := Conjugate.of_preserves (C.rebase_preserves hp.coordinates)
      (assemble hp.adapted.space (pair C P) N A T).block
    have hy := e.realElement ha.target
    have hi := e.index (axis P (middle C P) (opposite C P))
    rw [hp.axis_eq] at hi
    rw [e.read ha.target hy,h.weight _ hy ⟨A,T,ha.toRepresentative,ht,e.act⟩,hi]
  · intro h
    refine ⟨fun v ↦ (h.support v).trans hp.realizes_iff,?_⟩
    rintro Y hy ⟨A,T,hr,ht,he⟩
    have e : Conjugate _ _ _ _ _ := ⟨C.rebase_preserves hp.coordinates,he⟩
    have hi := e.index (axis P (middle C P) (opposite C P))
    rw [hp.axis_eq] at hi
    have hh := witt_of_present hy hr he
    rw [← e.read hh.target hy,h.index A T hh ht,hi]

/-- The representative calculation of Proposition 9.5 starting with E
inside the given classical space. Neither the coordinates nor the
complement L in (A.7) need be supplied. -/
theorem ambient_induction (hp : Isotropic C P) (hs : RowType C s 0)
    (hn : RealElement hp.adapted.space N) (he : N^l = 0) (hk : 0 < finrank ℂ P)
    (hb : finrank ℂ (radical hp.adapted.space.B (ker N)) ≤ finrank ℂ P) :
    ∃ L, Slice hp.adapted.space N L ∧ ∀ m,
      hp.AmbientCycle s N l L m ↔ m = inductionMap s (finrank ℂ P) (basis (hn.read l)) := by
  obtain ⟨L,hL⟩ := hn.slice (hp.adapted.row hs)
  exact ⟨L,hL,fun _ ↦ hp.ambient_iff.trans
    (hp.wittData.matrix_cycle (hp.adapted.row hs) hn he hk hb hL)⟩

end BMSZ.Orbit.Isotropic
