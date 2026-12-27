import CombUnipotent.Cartans.RealParameterBorelWeight

/-! # An explicit reflection and the orbit argument in Counting Lemma 4.9 -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

namespace Borel

/-- The integral weight lattice of A₁, with ρ = 1. -/
def rankOne : Borel ℤ ℤ ℤ ℤ Bool where
  j := AddMonoidHom.id _
  inj := fun _ _ h ↦ h
  ξ := AddEquiv.refl _
  d := id
  character _ _ := rfl
  w k := if k then AddEquiv.neg _ else AddEquiv.refl _
  lattice k := if k then AddEquiv.neg _ else AddEquiv.refl _
  square _ _ := rfl
  base := 0
  half := 1

theorem printed_fails : ¬ ∃ Γ : ℤ → ℤ,
    (∀ ν, rankOne.d (Γ ν) = rankOne.weight true ν) ∧
    ∀ ν β, Γ (ν + β) = β +ᵥ Γ ν := by
  rintro ⟨Γ,hd,he⟩
  have h := rankOne.printed hd he 1
  change (-1 : ℤ) = 1 at h
  norm_num at h

theorem corrected_exists : ∃ Γ : ℤ → ℤ, rankOne.Rules true Γ :=
  ⟨_,rankOne.extend_rules true (y := -1) (by norm_num [weight,rankOne])⟩

variable {Q A H Y K : Type} [AddCommGroup Q] [AddCommGroup A]
  [AddCommGroup H] [AddAction Q Y] (D : Borel Q A H Y K)

/-- The parameters immediately before (4.13). -/
abbrev Label := Σ k : K, {Γ : Q → Y // D.Rules k Γ}

def orbit (u : D.Label) : AddAction.orbitRel.Quotient Q Y :=
  Quotient.mk (AddAction.orbitRel Q Y) (u.2.val 0)

theorem orbit_all (u : D.Label) (ν : Q) :
    Quotient.mk (AddAction.orbitRel Q Y) (u.2.val ν) = D.orbit u := by
  apply Quotient.sound
  apply AddAction.orbitRel_apply.mpr
  apply AddAction.mem_orbit_iff.mpr
  exact ⟨D.lattice u.1 ν,by simpa only [zero_add] using (u.2.property.shift 0 ν).symm⟩

theorem distinct {x y : Y} (h : x ∈ AddAction.orbit Q y) (e : D.d x = D.d y) :
    x = y := by
  obtain ⟨β,rfl⟩ := AddAction.mem_orbit_iff.mp h
  rw [D.character] at e
  have he : D.ξ (D.j β) = 0 := add_right_cancel (e.trans (zero_add _).symm)
  have hb := D.inj (D.ξ.injective (he.trans (by rw [map_zero,map_zero])))
  rw [hb,zero_vadd]

theorem orbit_injective : Function.Injective (fun u : D.Label ↦ (D.orbit u,u.1)) := by
  rintro ⟨k,f⟩ ⟨l,g⟩ h
  obtain ⟨ho,hk⟩ := Prod.mk.inj h
  change k = l at hk
  subst l
  have he : f.val 0 = g.val 0 :=
    D.distinct (AddAction.orbitRel_apply.mp (Quotient.exact ho))
      ((f.property.weight 0).trans (g.property.weight 0).symm)
  exact congrArg (Sigma.mk k) ((D.seeds k).injective (Subtype.ext he))

end Borel

end BMSZ.Counting.Continuation.Wall
