import CombUnipotent.CountingProof.PrincipalConjugacy
import CombUnipotent.CountingProof.PrincipalElement
import CombUnipotent.Orbit.PolynomialRank

/-! # The principal orbit is relatively Zariski open

Use the polynomial lower-rank certificates on the ambient space.
Every dense nilpotent orbit meets this open orbit and hence equals it.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Model n f V} {xs : DualPart}

variable {X Y : lie D}

/-- The nilpotent locus in the specified Lie algebra, as a subset of
the affine space of endomorphisms. -/
def nilpotentCone (D : Model n f V) : Set (Module.End ℂ V) :=
  {T | T ∈ lie D ∧ IsNilpotent T}

def orbitSet (X : lie D) : Set (Module.End ℂ V) :=
  {T | ∃ Y : lie D, Conjugate X Y ∧ Y.val = T}

theorem orbitSet_eq_of_conjugate (h : Conjugate X Y) : orbitSet X = orbitSet Y := by
  ext T
  constructor
  · rintro ⟨Z, hz, rfl⟩
    exact ⟨Z, h.symm.trans hz, rfl⟩
  rintro ⟨Z, hz, rfl⟩
  exact ⟨Z, h.trans hz, rfl⟩

theorem principal_open (h : Rows X (principalRows n f)) :
    Zariski.OpenIn (nilpotentCone D) (orbitSet X) := by
  refine ⟨_, Zariski.ranks_open h.columns.nilpotent, ?_⟩
  ext T
  constructor
  · rintro ⟨Y, hy, rfl⟩
    exact ⟨⟨Y.property, (h.conjugate hy).columns.nilpotent⟩, fun r ↦ (hy.ranks r).le⟩
  rintro ⟨⟨ht, hn⟩, hr⟩
  let Y : lie D := ⟨T, ht⟩
  have hy : Rows Y (principalRows n f) := by
    apply (principal_ranks_iff Y hn).mpr
    intro Z hz r
    exact ((principal_ranks_iff X h.columns.nilpotent).mp h Z hz r).trans (hr r)
  exact ⟨Y, principal_conjugate h hy, rfl⟩

theorem principal_of_dense (h : Zariski.DenseIn (nilpotentCone D) (orbitSet X)) :
    Rows X (principalRows n f) := by
  obtain ⟨Y, hy⟩ := principal_element D
  obtain ⟨U, hu, e⟩ := principal_open hy
  have hc : Y.val ∈ nilpotentCone D := ⟨Y.property, hy.columns.nilpotent⟩
  have he : Y.val ∈ orbitSet Y := ⟨Y, ⟨1, by rw [map_one]; rfl⟩, rfl⟩
  rw [e] at he
  let : TopologicalSpace (Module.End ℂ V) := Zariski.topology _
  obtain ⟨T, ht, hT⟩ := mem_closure_iff.mp (h.2 hc) U hu he.2
  have hY : T ∈ orbitSet Y := e.symm ▸ (show T ∈ nilpotentCone D ∩ U from ⟨h.1 hT, ht⟩)
  obtain ⟨Z, hz, rfl⟩ := hT
  obtain ⟨Z', hz', hv⟩ := hY
  obtain rfl : Z' = Z := Subtype.ext hv
  exact (hy.conjugate hz').conjugate hz.symm

theorem dense_eq_principal (h : Zariski.DenseIn (nilpotentCone D) (orbitSet X))
    (hy : Rows Y (principalRows n f)) : orbitSet X = orbitSet Y :=
  orbitSet_eq_of_conjugate (principal_conjugate (principal_of_dense h) hy)

end BMSZ.Counting.DualGroup
