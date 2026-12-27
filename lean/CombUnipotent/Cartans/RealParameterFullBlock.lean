import CombUnipotent.Cartans.RealParameterExtremal

/-! # Schmid--Zuckerman surjectivity and irreducibility on the entire block -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

open Module Representation

variable {G I K T V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
  {b : Basis I ℂ V} {c : Basis K ℂ W}

open RealTorus.Coherent (Coset)
variable {L : Type} [AddCommGroup L] {A : Coset G L}

variable {H : Type} [Group H] {φ : H →* G} {P : Chart A ρ} {ν : L}

namespace Chart

variable (P : Chart A ρ)

def level (ν : L) : V →ₗ[ℂ] P.equations.block ν :=
  P.equations.evaluation ν ∘ₗ P.equiv.toLinearEquiv.toLinearMap

theorem level_val (ν : L) (x : V) : (P.level ν x).val = P.value ν x := rfl

theorem level_onto (ν : L) (h : Function.Surjective (P.equations.evaluation ν)) :
    Function.Surjective (P.level ν) := h.comp P.equiv.toLinearEquiv.surjective

end Chart

/-- Inclusion on the Grothendieck groups of the specified irreducibles. -/
def includeBasis (b : Basis I ℂ V) (c : Basis K ℂ W) (e : I ↪ K) : V →ₗ[ℂ] W :=
  b.constr ℂ (c ∘ e)

theorem includeBasis_apply (e : I ↪ K) (i : I) : includeBasis b c e (b i) = c (e i) :=
  b.constr_basis ℂ _ i

theorem includeBasis_injective (e : I ↪ K) : Function.Injective (includeBasis b c e) := by
  have h : extract c b e ∘ₗ includeBasis b c e = LinearMap.id := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply,includeBasis_apply,extract_on,LinearMap.id_apply]
  exact Function.LeftInverse.injective (g := extract c b e) (fun x ↦ LinearMap.congr_fun h x)

/-- Schmid--Zuckerman on the unrestricted block and the first alternative
of the Vogan rule. No cutoff or unique lift is part of this input. -/
structure FullBlock (P : Chart A ρ) (b : Basis I ℂ V) (ν : L) where
  irr : Type
  simple : Basis irr ℂ (P.equations.block ν)
  onto : Function.Surjective (P.equations.evaluation ν)
  value (i : I) : P.value ν (b i) ≠ 0 → ∃ u, P.level ν (b i) = simple u

theorem FullBlock.hit (B : FullBlock P b ν) (u : B.irr) : ∃ i, P.level ν (b i) = B.simple u := by
  by_contra! hn
  have he : B.simple.coord u ∘ₗ P.level ν = 0 := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply,LinearMap.zero_apply]
    by_cases h : P.value ν (b i) = 0
    · have hz : P.level ν (b i) = 0 := Subtype.ext h
      rw [hz,map_zero]
    obtain ⟨v,hv⟩ := B.value i h
    have hne : v ≠ u := fun e ↦ hn i (by rw [hv,e])
    rw [hv]
    simp [Basis.coord_apply,hne]
  obtain ⟨x,hx⟩ := P.level_onto ν B.onto (B.simple u)
  have hu := LinearMap.congr_fun he x
  rw [LinearMap.comp_apply,hx] at hu
  simp [Basis.coord_apply] at hu

end BMSZ.Counting.Continuation.Wall
