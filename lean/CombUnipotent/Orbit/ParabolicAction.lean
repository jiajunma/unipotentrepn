import CombUnipotent.Orbit.ParabolicStabilizer
import CombUnipotent.Orbit.ParabolicLocus

/-! # JAMS A.5 for the stabilizer on the fixed fibre -/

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

variable {L : Submodule ℂ V} {X Y : Module.End ℂ (U × V × W)} {l : ℕ}

namespace WittData
variable (Z : WittData C D H)
include Z

/-- The saturation uses all real corners with regular restriction.
There is no zero-extension condition here. -/
theorem locus_eq :
    RegularLocus C D H N s L =
      {X | ∃ (A : V →ₗ[ℂ] U) (T : W →ₗ[ℂ] U),
        RealElement H (assemble C D N A T).block ∧
        range (offDiagonal C D A) ≤ L ∧ MaxLeading (orthogonal s) C N A ∧
        RegularForm (!orthogonal s) (D.comp T) (ker (offDiagonal C D A)) ∧
        SameOrbit C H N (assemble C D N A T).block X} := by
  ext X
  constructor
  · rintro ⟨hx,A,T,hy,hd,ha,ht,h⟩
    exact ⟨A,T,hy,hd,ha,ht,(Z.over_iff_same ⟨hy,A,T,rfl⟩ hx).mp h.symm⟩
  · rintro ⟨A,T,hy,hd,ha,ht,h⟩
    have hf : (assemble C D N A T).block ∈ fibre C D H N := ⟨hy,A,T,rfl⟩
    have hx := Z.same_fibre hf h
    exact ⟨hx,A,T,hy,hd,ha,ht,((Z.over_iff_same hf hx).mpr h).symm⟩

theorem prop_A_5 (hs : RowType C s 0) (hn : RealElement C N) (he : N^l = 0)
    (hk : 0 < finrank ℂ U) (hb : finrank ℂ (radical C.B (ker N)) ≤ finrank ℂ U)
    (hL : Slice C N L) :
    Euclidean.OpenIn (fibre C D H N) (RegularLocus C D H N s L) ∧
    Euclidean.DenseIn (fibre C D H N) (RegularLocus C D H N s L) ∧
    (∀ X ∈ RegularLocus C D H N s L,
      Euclidean.OpenIn (fibre C D H N) {Y | SameOrbit C H N X Y}) ∧
    ∀ (A : V →ₗ[ℂ] U) (T T' : W →ₗ[ℂ] U), range (offDiagonal C D A) ≤ L →
      ∀ hx : RealElement H (assemble C D N A T).block,
        RealElement H (assemble C D N A T').block →
        (SameOrbit C H N (assemble C D N A T).block (assemble C D N A T').block ↔
        CornerOrbit D (Z.off_real (Z.raw hx).1).ker T T') := by
  obtain ⟨ho,hd,ha⟩ := Z.prop_A_5_a hs hn hL he hk hb
  refine ⟨ho,hd,fun X hx ↦ ?_,fun A T T' hl hx hy ↦ ?_⟩
  · have hh : {Y | SameOrbit C H N X Y} = {Y | Y ∈ fibre C D H N ∧ Over H X Y} := by
      ext Y
      constructor
      · intro hy
        have hf := Z.same_fibre hx.1 hy
        exact ⟨hf,(Z.over_iff_same hx.1 hf).mpr hy⟩
      · exact fun ⟨hf,h⟩ ↦ (Z.over_iff_same hx.1 hf).mp h
    rw [hh]
    exact ha _ hx
  · exact (Z.over_iff_same ⟨hx,A,T,rfl⟩ ⟨hy,A,T',rfl⟩).symm.trans
      (Z.prop_A_5_b hs hn (hL.compl.disjoint.mono_right hl) hx hy)

end WittData
end BMSZ.Orbit.Parabolic
