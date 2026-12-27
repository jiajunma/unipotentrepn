import CombUnipotent.Theory.FineExteriorWeights
import CombUnipotent.Theory.GoodUnitary

/-! # The total multiplicity of fine compact types in Counting, Proposition 9.3 -/

noncomputable section

namespace BMSZ.Theory.FineExterior
open scoped Classical

variable {I J G H K : Type} [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J]
    [Group G] [Group H] [Group K] [TopologicalSpace K]

/-- Counting uses the number of trivial coordinates as index, with
exterior degree equal to the number of sign coordinates. -/
def types (ρ : K →* Matrix I I ℂ) (χ : K →* ℂ) (l : Fin (Fintype.card I + 1)) : Action K :=
  fine ρ χ (Fintype.card I - l.val)

instance typesFinite (ρ : K →* Matrix I I ℂ) (χ : K →* ℂ) (l : Fin (Fintype.card I + 1)) :
    FiniteDimensional ℂ (types ρ χ l).V :=
  fineFinite _ _

/-- The index associated to the compact inducing character. -/
def position (a : I → J) (ε : J → Bool) : Fin (Fintype.card I + 1) :=
  ⟨Fintype.card I - (selected a ε).card, by omega⟩

omit [LinearOrder I] in
theorem position_eq (a : I → J) (ε : J → Bool) :
    (position a ε).val = ∑ j, if ε j then 0 else Fintype.card {i // a i = j} := by
  have hd : Fintype.card I =
      (∑ j, if ε j then 0 else Fintype.card {i // a i = j}) + (selected a ε).card := by
    rw [selected_card,← Finset.sum_add_distrib]
    have h := Fintype.sum_fiberwise' a (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro j _
    cases ε j <;> simp
  change Fintype.card I - (selected a ε).card = _
  omega

variable {a : I → J} {ε : J → Bool} {i : K →* G} {r : H →* K}
    {ρ : K →* Matrix I I ℂ} {χ : K →* ℂ} {X : Action G}

namespace Picture
variable (P : Picture i r (inducing a ε r ρ χ) X)
    (L : Levi a r ρ) (hρ : Continuous ρ) (hχ : Continuous χ)

include P in
theorem types_finite (l : Fin (Fintype.card I + 1)) :
    FiniteDimensional ℂ (Hom i (types ρ χ l) X) :=
  P.finite _

include P L hρ hχ

/-- The exact compact multiplicity for each of the paper's indices. -/
theorem types_rank (l : Fin (Fintype.card I + 1)) :
    Module.finrank ℂ (Hom i (types ρ χ l) X) =
      if l = position a ε then 1 else 0 := by
  unfold types
  rw [(P.reciprocity _ (fine_continuous ρ χ hρ hχ)).finrank_eq,L.weight_rank]
  have hb := Finset.card_le_univ (selected a ε)
  have he : Fintype.card I - l.val = (selected a ε).card ↔ l = position a ε := by
    rw [Fin.ext_iff]
    change _ ↔ l.val = Fintype.card I - (selected a ε).card
    omega
  simp only [he]

/-- One occurrence in total, even when several blocks have the same size. -/
theorem types_mass : mass i (types ρ χ) X = 1 := by
  unfold mass
  simp_rw [P.types_rank L hρ hχ]
  simp
end Picture

open GoodUnitary (trivialLine)

/-- The family needed when the inducing factors are quaternionic. -/
def spherical (K : Type) [Group K] (_ : Unit) : Action K := trivialLine K

instance sphericalFinite (j : Unit) : FiniteDimensional ℂ (spherical K j).V :=
  inferInstanceAs (FiniteDimensional ℂ ℂ)

namespace Picture
variable (P : Picture i r (fun _ ↦ 1) X)
include P

theorem spherical_finite (j : Unit) :
    FiniteDimensional ℂ (Hom i (spherical K j) X) :=
  P.finite _

theorem spherical_rank (j : Unit) :
    Module.finrank ℂ (Hom i (spherical K j) X) = 1 := by
  rw [(P.reciprocity _ (fun _ ↦ continuous_const)).finrank_eq]
  have he : Weight r (fun _ ↦ 1) (spherical K j) = ⊤ := by
    apply top_unique
    intro f _ _ v
    exact (one_mul (f v)).symm
  rw [he,finrank_top]
  change Module.finrank ℂ (Module.Dual ℂ ℂ) = 1
  simp

theorem spherical_mass : mass i (spherical K) X = 1 := by
  unfold mass
  simp [P.spherical_rank]

end Picture

end BMSZ.Theory.FineExterior
