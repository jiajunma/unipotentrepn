import CombUnipotent.AC.UniformColons
import CombUnipotent.AC.LeadingIdeal
import CombUnipotent.AC.ColonImage
import CombUnipotent.AC.RightPieces

/-! # Lift both Noetherian conditions from the commutative special fibre -/

noncomputable section
namespace BMSZ.AC.Saturation
open Module

variable {B : Type} [Ring B] {z : Parameter B}

variable {A : Type} [CommRing A] (p : SpecialFibre z A) [IsNoetherianRing A]

include p in
theorem left_noetherian (D : Pieces z) : IsNoetherianRing B := by
  apply monotone_stabilizes_iff_noetherian.mp
  intro L
  let f : ℕ → ℕ → Ideal A := fun i ↦ p.colonImage (D.initial (L i))
  have hf : Monotone f := p.colon_mono.comp (D.initial_mono.comp L.monotone)
  obtain ⟨n,h⟩ := uniform_colons f hf (fun i ↦ p.colon_step _)
  refine ⟨n,fun m hnm ↦ ?_⟩
  have hl := L.monotone hnm
  exact D.of_initial hl (D.of_colons p (D.initial_mono hl) (D.initial_homogeneous _) (h m hnm))

include p in
/-- Issue 355. No finite generation of the filtered pieces and no
commutativity or primality of B is assumed. -/
theorem noetherian_of_fibre (D : Pieces z) :
    IsNoetherianRing B ∧ IsNoetherianRing Bᵐᵒᵖ :=
  ⟨left_noetherian p D,left_noetherian p.opposite D.opposite⟩

end BMSZ.AC.Saturation
