import CombUnipotent.Orbit.LeviResidual

/-! # The middle block as an endomorphism of an actual subquotient -/

noncomputable section

namespace BMSZ.Orbit.Levi
open Module LinearMap ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P Q : Submodule ℂ V}
  {xs bs : DualPart}

theorem stable_perp (ht : T ∈ C.g) (hp : ∀ x ∈ P, T x ∈ P) :
    ∀ x ∈ C.B.orthogonal P, T x ∈ C.B.orthogonal P := by
  intro x hx y hy
  have := ht y x
  rw [hx _ (hp y hy),zero_add] at this
  exact this

abbrev Middle (P Q : Submodule ℂ V) := Q ⧸ P.submoduleOf Q

def quotientEnd (hp : ∀ x ∈ P, T x ∈ P) (hq : ∀ x ∈ Q, T x ∈ Q) :
    Module.End ℂ (Middle P Q) :=
  (P.submoduleOf Q).mapQ _ (T.restrict hq) (fun x hx ↦ hp x hx)

theorem quotient_pow (hp : ∀ x ∈ P, T x ∈ P) (hq : ∀ x ∈ Q, T x ∈ Q) (i : ℕ) (x : Q) :
    (quotientEnd hp hq ^ i) ((P.submoduleOf Q).mkQ x) =
      (P.submoduleOf Q).mkQ ((T.restrict hq ^ i) x) :=
  HalfFlag.intertwine_pow (f := (P.submoduleOf Q).mkQ)
    (T := T.restrict hq) (U := quotientEnd hp hq) (fun _ ↦ rfl) i x

theorem quotient_range (hp : ∀ x ∈ P, T x ∈ P) (hq : ∀ x ∈ Q, T x ∈ Q) (i : ℕ) :
    range (quotientEnd hp hq ^ i) =
      (range (T.restrict hq ^ i)).map (P.submoduleOf Q).mkQ := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := (P.submoduleOf Q).mkQ_surjective x
    exact ⟨_,⟨x,rfl⟩,(quotient_pow hp hq i x).symm⟩
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,quotient_pow hp hq i x⟩

variable [FiniteDimensional ℂ V]

theorem quotient_rank (hp : ∀ x ∈ P, T x ∈ P) (hq : ∀ x ∈ Q, T x ∈ Q) (i : ℕ) :
    powerRank (quotientEnd hp hq) i = modDim (Q.map (T^i)) P := by
  have h := Parabolic.dim_image (range (T.restrict hq ^ i)) (P.submoduleOf Q).mkQ
  rw [Submodule.ker_mkQ,inf_comm,← quotient_range hp hq] at h
  rw [powerRank,modDim,HalfFlag.restrict_image hq,Submodule.map_inf_eq_map_inf_comap,
    Submodule.finrank_map_subtype_eq,Submodule.finrank_map_subtype_eq]
  exact Nat.eq_sub_of_add_eq h

/-- Both blocks are characterized by the ranks of powers of their
endomorphisms, with the second acting on P-perp modulo P. -/
theorem blocks_iff (ht : T ∈ C.g) :
    Flag C T xs bs P ↔ C.Null P ∧ ∃ hp : ∀ x ∈ P, T x ∈ P,
      HasColumns (T.restrict hp) bs ∧ HasColumns (quotientEnd hp (stable_perp ht hp)) xs := by
  constructor
  · intro h
    exact ⟨h.null,h.invariant,h.block,fun i ↦ (quotient_rank _ _ i).trans (h.residual i)⟩
  · rintro ⟨hn,hp,hb,hs⟩
    exact ⟨hn,hp,hb,fun i ↦ (quotient_rank hp (stable_perp ht hp) i).symm.trans (hs i)⟩

end BMSZ.Orbit.Levi
