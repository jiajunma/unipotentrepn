import CombUnipotent.AC.Transfer

/-! # Rational actions of the complex cover in short exact sequences -/

noncomputable section
namespace BMSZ.AC.Mixed
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}
  {L M N : Type} [AddCommGroup L] [Module (Poly V) L] [AddCommGroup M] [Module (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N]
  {u : G → L →+ L} {v : G → M →+ M} {w : G → N →+ N}

variable [Module ℂ L] [IsScalarTower ℂ (Poly V) L]
  [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  [Module ℂ N] [IsScalarTower ℂ (Poly V) N]

section
omit [FiniteDimensional ℂ V]
variable (d : Compatible s v) (e : Seq (S := Poly V) u v w)

include d e

omit [Module ℂ N] [IsScalarTower ℂ (Poly V) N] in
theorem compatible_left : Compatible s u where
  one x := e.inj (by rw [e.left,d.one])
  mul g h x := e.inj (by rw [e.left,d.mul,e.left,e.left])
  linear g a x := e.inj (by
    rw [e.left,LinearMap.map_smul_of_tower,d.linear,LinearMap.map_smul_of_tower,e.left])
  semi g p x := e.inj (by rw [e.left,map_smul,d.semi,map_smul,e.left])

omit [Module ℂ L] [IsScalarTower ℂ (Poly V) L] in
theorem compatible_right : Compatible s w where
  one y := by obtain ⟨x,rfl⟩ := e.onto y; rw [← e.right,d.one]
  mul g h y := by obtain ⟨x,rfl⟩ := e.onto y; rw [← e.right,d.mul,← e.right,← e.right]
  linear g a y := by
    obtain ⟨x,rfl⟩ := e.onto y
    rw [← LinearMap.map_smul_of_tower,← e.right,d.linear,LinearMap.map_smul_of_tower,e.right]
  semi g p y := by
    obtain ⟨x,rfl⟩ := e.onto y
    rw [← map_smul,← e.right,d.semi,map_smul,e.right]

omit [Module ℂ N] [IsScalarTower ℂ (Poly V) N] in
/-- The two coefficient vectors restrict by the same linear retraction.
No splitting in the category of equivariant modules is assumed. -/
theorem rational_left (hr : Rational s (compactOp d)) :
    Rational s (compactOp (compatible_left d e)) := by
  let j := e.j.restrictScalars ℂ
  obtain ⟨p,hp⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr e.inj)
  intro x
  obtain ⟨A,B,hA,hB,he⟩ := hr (e.j x)
  refine ⟨_,_,hA.post p,hB.post p,fun g ↦ ?_⟩
  have h := congrArg p (he g)
  have eq : p (compactOp d g (e.j x)) = u g x := by
    change p (v g (e.j x)) = _
    rw [← e.left]
    exact DFunLike.congr_fun hp _
  rw [map_smul,eq,map_add,map_smul] at h
  exact h

omit [Module ℂ L] [IsScalarTower ℂ (Poly V) L] in
theorem rational_right (hr : Rational s (compactOp d)) :
    Rational s (compactOp (compatible_right d e)) := by
  let q := e.q.restrictScalars ℂ
  intro y
  obtain ⟨x,rfl⟩ := e.onto y
  obtain ⟨A,B,hA,hB,he⟩ := hr x
  refine ⟨_,_,hA.post q,hB.post q,fun g ↦ ?_⟩
  have h := congrArg q (he g)
  have eq : q (compactOp d g x) = w g (q x) := e.right _ _
  rw [map_smul,eq,map_add,map_smul] at h
  exact h

end

end BMSZ.AC.Mixed
