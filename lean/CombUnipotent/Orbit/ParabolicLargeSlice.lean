import CombUnipotent.Orbit.ParabolicLargeIndex

/-! # Existence of the surjection used in (A.8) -/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {A A' : V →ₗ[ℂ] U}
  {T T' : W →ₗ[ℂ] U} {s : Kind}

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

namespace WittData
variable (Z : WittData C D H) {l : ℕ} {L : Submodule ℂ V}

theorem surjection_exists (hs : RowType C s 0) (hn : RealElement C N)
    (he : N^l = 0) (hk : 0 < finrank ℂ U)
    (hu : finrank ℂ (ker N) ≤ finrank ℂ U) (hL : Slice C N L) :
    ∃ S, Z.IsMaximal N s S ∧ range S = L := by
  have hb := bound_of_large C hu
  obtain ⟨X,hx,hr⟩ := Z.fibre_exists hs hn he hk hb
  have hm : Z.IsMaximal N s (project U V W X) := by
    change _ ∈ {S | Z.IsMaximal N s S}
    rw [← Z.leading_image hs hn he hk hb hL]
    exact ⟨X,(Z.regular_locus_iff hs hn hL).mpr ⟨hx,hr⟩,rfl⟩
  obtain ⟨S,hS,hl,_⟩ := Z.meets_slice hs hn he hk hb hL hm
  exact ⟨S,hS,(Z.maximal_iff_onto hn hu hL hl hS.1).mp hS⟩

end WittData
end BMSZ.Orbit.Parabolic
