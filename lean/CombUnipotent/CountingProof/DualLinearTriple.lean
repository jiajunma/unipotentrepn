import CombUnipotent.CountingProof.DualRows

/-! # Triples with a prescribed nilpotent in the linear cases

Transport the whole string triple along a similarity of the raising
operators. In all four linear cases the Lie algebra is the entire
endomorphism algebra, even for the quotient by scalar signs.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {D : Model n f V} {xs : DualPart}

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

def inside (A : Neutral.Triple V) (hh : A.H ∈ lie D) (he : A.E ∈ lie D) (hf : A.F ∈ lie D) :
    Triple D where
  H := ⟨A.H, hh⟩
  E := ⟨A.E, he⟩
  F := ⟨A.F, hf⟩
  ef := Subtype.ext (LinearMap.ext A.ef)
  he := Subtype.ext (LinearMap.ext A.he)
  hf := Subtype.ext (LinearMap.ext A.hf)

def transport (A : Neutral.Triple W) (e : W ≃ₗ[ℂ] V) : Neutral.Triple V where
  H := e.conj A.H
  E := e.conj A.E
  F := e.conj A.F
  ef v := by
    obtain ⟨x, rfl⟩ := e.surjective v
    simp only [LinearEquiv.conj_apply_apply, e.symm_apply_apply, ← map_sub, A.ef]
  he v := by
    obtain ⟨x, rfl⟩ := e.surjective v
    simp only [LinearEquiv.conj_apply_apply, e.symm_apply_apply, ← map_sub, A.he, map_smul]
  hf v := by
    obtain ⟨x, rfl⟩ := e.surjective v
    simp only [LinearEquiv.conj_apply_apply, e.symm_apply_apply, ← map_sub, A.hf, map_smul]

theorem transport_raising (A : Neutral.Triple W) {e : W ≃ₗ[ℂ] V}
    {X : Module.End ℂ V} (hx : ∀ x, X (e x) = e (A.E x)) :
    (transport A e).E = X := by
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := e.surjective v
  change e.conj A.E (e x) = _
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply, hx]

theorem linear_completion (hd : formKind f = .linear) (X : lie D) (hn : IsNilpotent X.val) :
    ∃ A : Triple D, A.E = X := by
  obtain ⟨xs, h⟩ := rows_exist hn
  obtain ⟨e, he⟩ := (Jordan.similar_iff (Neutral.string_columns xs h.sorted)).mpr h.columns
  have hall (Y : Module.End ℂ V) : Y ∈ lie D := by rw [lie_linear D hd]; trivial
  exact ⟨inside (transport (Neutral.strings xs) e) (hall _) (hall _) (hall _),
    Subtype.ext (transport_raising (Neutral.strings xs) he)⟩

end BMSZ.Counting.DualGroup
