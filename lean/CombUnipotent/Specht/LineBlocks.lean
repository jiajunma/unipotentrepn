import CombUnipotent.Specht.EvenAverage
import CombUnipotent.CountingProof.RootBlocks

/-! # Linear characters on signed Young subgroups -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Roots

variable {G H K L I J : Type} [Group G] [Group H] [Group K] [Group L]

theorem line_mult (φ : K →* G) (χ : K →* ℂ) (ψ : G →* ℂ) :
    inducedMultiplicity φ χ (characterLine ψ) = if ψ.comp φ = χ then 1 else 0 := by
  rw [inducedMultiplicity_eq]
  split
  next he =>
    have e : characterSpace χ ((characterLine ψ).comp φ) = ⊤ := by
      apply top_unique
      intro z _ k
      change ψ (φ k) • z = χ k • z
      rw [← he]; rfl
    rw [e,finrank_top,finrank_self]
  next he =>
    have e : characterSpace χ ((characterLine ψ).comp φ) = ⊥ := by
      apply bot_unique
      intro z hz
      change z = 0
      by_contra hn
      exact he (MonoidHom.ext fun k ↦ mul_right_cancel₀ hn (hz k))
    rw [e,finrank_bot]

theorem pairChar_inj {χ χ' : G →* ℂ} {ψ ψ' : H →* ℂ} :
    pairChar χ ψ = pairChar χ' ψ' ↔ χ = χ' ∧ ψ = ψ' := by
  refine ⟨fun he ↦ ⟨MonoidHom.ext fun g ↦ ?_,MonoidHom.ext fun h ↦ ?_⟩,?_⟩
  · simpa [pairChar] using DFunLike.congr_fun he (g,1)
  · simpa [pairChar] using DFunLike.congr_fun he (1,h)
  · rintro ⟨rfl,rfl⟩; rfl

theorem pairChar_one : pairChar (1 : G →* ℂ) (1 : H →* ℂ) = 1 := by
  ext; simp [pairChar]

theorem line_prod (φ : K →* G) (ι : L →* H) (χ : K →* ℂ) (ψ : L →* ℂ)
    (a : G →* ℂ) (b : H →* ℂ) :
    inducedMultiplicity (φ.prodMap ι) (pairChar χ ψ) (characterLine (pairChar a b)) =
      inducedMultiplicity φ χ (characterLine a) * inducedMultiplicity ι ψ (characterLine b) := by
  rw [line_mult,line_mult,line_mult,show (pairChar a b).comp (φ.prodMap ι) =
    pairChar (a.comp φ) (b.comp ι) from rfl,pairChar_inj]
  split_ifs <;> simp_all

def join (φ : K →* SignedPerm I) (ι : L →* SignedPerm J) : K × L →* SignedPerm (I ⊕ J) :=
  blocks.comp (φ.prodMap ι)

def power [Fintype I] (p : Bool) : SignedPerm I →* ℂ := if p then parity else 1

@[simp] theorem power_false [Fintype I] : power (I := I) false = 1 := rfl
@[simp] theorem power_true [Fintype I] : power (I := I) true = parity := rfl

theorem line_join [Fintype I] [Fintype J] (p : Bool)
    (φ : K →* SignedPerm I) (ι : L →* SignedPerm J) (χ : K →* ℂ) (ψ : L →* ℂ) :
    inducedMultiplicity (join φ ι) (pairChar χ ψ) (characterLine (power p)) =
      inducedMultiplicity φ χ (characterLine (power p)) *
      inducedMultiplicity ι ψ (characterLine (power p)) := by
  rw [← line_prod,line_mult,line_mult]
  have he : (power p).comp (join φ ι) =
      (pairChar (power p) (power p)).comp (φ.prodMap ι) := by
    refine MonoidHom.ext ?_
    rintro ⟨x,y⟩
    cases p
    · change (1:ℂ) = 1*1
      simp
    · exact blocks_parity _ _
  rw [he]

theorem twist_one (χ : G →* ℂ) :
    twist χ (characterLine 1) = characterLine χ := by
  refine MonoidHom.ext fun g ↦ LinearMap.ext fun v ↦ ?_
  change χ g • ((1:ℂ) • v) = χ g • v
  rw [one_smul]

end BMSZ.Counting.Wreath
