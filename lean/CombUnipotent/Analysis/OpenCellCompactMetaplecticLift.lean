import CombUnipotent.Analysis.OpenCellCompactMetaplecticSquare

/-! # Lifting homomorphisms that preserve the positive grade determinant -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open RootDensity Symplectic Symplectic.Two

namespace NativeMiddle

variable {A U : ClassicalGroup}

variable (a : A.CoverData) (d : U.CoverData) (ha : A.sig.kind = .M) (hu : U.sig.kind = .M)
  (f : A.G →* U.H) (hf : Continuous f)
  (hK : ∀ k : A.native.K, f k ∈ U.matrix.compact)
  (hdet : ∀ k : A.native.K, ∀ u, U.native.cover.proj u = f k →
    gradeDet U.native.defining u = gradeDet A.native.defining k)

include a d ha hu hf hK hdet

theorem compact_lift :
    ∃ ψ : A.native.K →* U.native.K, Continuous ψ ∧
      ∀ k : A.native.K, compactPair d (ψ k) = (f k,a.standard.line.value k) := by
  have h (k : A.native.K) : ∃ y, compactPair d y = (f k,a.standard.line.value k) := by
    obtain ⟨u,he⟩ := U.native.cover.onto (f k)
    let x : U.native.K := ⟨u,show U.native.cover.proj u ∈ U.matrix.compact from he.symm ▸ hK k⟩
    rw [← he]
    exact compactPair_image d hu x _ (a.standard.line.ne k.prop)
      ((a.standard.line.square ha _ k.prop).trans (hdet k u he).symm)
  choose w hw using h
  let ψ : A.native.K →* U.native.K :=
    { toFun := w
      map_one' := compactPair_injective d hu (by
        rw [hw,map_one,Subgroup.coe_one,map_one,a.standard.line.one]
        rfl)
      map_mul' x y := compactPair_injective d hu (by
        rw [hw,map_mul,hw,hw,Subgroup.coe_mul,map_mul,a.standard.line.mul _ x.prop _ y.prop]
        rfl) }
  refine ⟨ψ,(compactPair_embedding d hu).continuous_iff.mpr ?_,hw⟩
  have h := A.native.continuous_active a.finite a.standard.line (Or.inr (Or.inl ha))
  have hc : Continuous (fun k : A.native.K ↦ (f k,a.standard.line.value k)) :=
    (hf.comp continuous_subtypeVal).prodMk h
  exact hc.congr (fun k ↦ (hw k).symm)

theorem lift :
    ∃ m : A.G →* U.G, Continuous m ∧
      (∀ g, U.native.cover.proj (m g) = f g) ∧
      ∀ k : A.native.K, d.standard.line.value (m k) = a.standard.line.value k := by
  obtain ⟨ψ,hψ,he⟩ := compact_lift a d ha hu f hf hK hdet
  obtain ⟨m,hm,hp,hq⟩ := a.lift d f hf (U.native.K.subtype.comp ψ)
    (continuous_subtypeVal.comp hψ) (fun k ↦ congrArg Prod.fst (he k))
  refine ⟨m,hm,hp,fun k ↦ ?_⟩
  rw [hq]
  exact congrArg Prod.snd (he k)

end NativeMiddle
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
