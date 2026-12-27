import CombUnipotent.Theory.FineSectionsDescend

/-! # The compact extension theorem for normalized induction -/

noncomputable section

namespace BMSZ.Theory.FineSections
open Analysis.OpenCell.Compact
open FineExterior (RightFinite)
open scoped Classical

open GLUnitary (FromCharacter)
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X : Action G} {Q : Subgroup G} {φ : Q →* ℂ}
    (M : FromCharacter Q φ X)

/-- Character in the transformation law of the section, including
normalization. -/
def total : Q →* ℂ where
  toFun q := (Real.sqrt (M.split.δ q) : ℂ) * φ q
  map_one' := by simp
  map_mul' q b := by
    rw [map_mul,map_mul,Real.sqrt_mul (M.split.positive q).le,Complex.ofReal_mul]
    exact mul_mul_mul_comm _ _ _ _

omit [IsTopologicalGroup G] in
theorem total_continuous (hδ : Continuous M.split.δ) (hφ : Continuous φ) :
    Continuous (total M) :=
  (Complex.continuous_ofReal.comp hδ.sqrt).mul hφ

/-- Identification with the global smooth scalar model. Smoothness is
tested on the surjective submersion $Q\times K\to G$. -/
def Global : Prop :=
  ∀ F : C(G,ℂ), (∀ q : Q, ∀ g : G, F (q*g) = total M q * F g) →
    PullbackSmooth Q M.K.subtype F → ∃ v, ∀ x, M.sections.realize v x = F x

omit [IsTopologicalGroup G] in
theorem compact_intersection (hQ : IsClosed (Q : Set G)) :
    CompactSpace ↥(Q.comap M.K.subtype) :=
  isCompact_iff_compactSpace.mp (hQ.preimage continuous_subtypeVal).isCompact

omit [IsTopologicalGroup G] in
theorem total_restrict (hQ : IsClosed (Q : Set G)) (hδ : Continuous M.split.δ)
    (u : Q.comap M.K.subtype) :
    onCompact M.K.subtype (total M) u = φ (toParabolic _ _ u) := by
  have := compact_intersection M hQ
  let j := toParabolic Q M.K
  have hc : Continuous (M.split.δ.comp j) :=
    hδ.comp ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
  have e : M.split.δ (j u) = 1 :=
    FineExterior.modulus _ (fun x ↦ M.split.positive (j x)) hc u
  change (Real.sqrt (M.split.δ (j u)) : ℂ) * φ (j u) = _
  rw [e,Real.sqrt_one,Complex.ofReal_one,one_mul]

/-- Every right finite compact vector extends to a global section. -/
theorem extends_global (hQ : IsClosed (Q : Set G)) (hδ : Continuous M.split.δ)
    (hφ : Continuous φ) (hs : Global M) :
    FineExterior.Extends M M.K.subtype (Q.comap M.K.subtype).subtype
      (fun h ↦ φ (toParabolic _ _ h)) := by
  intro f hc hf hcov
  obtain ⟨F,hc',hd,he⟩ := descend (i := M.K.subtype) hQ continuous_subtypeVal
    (fun g ↦ ⟨_,_,(M.split.factor g).symm⟩) (total_continuous M hδ hφ)
    (f := ⟨f,hc⟩) hf (fun u k ↦ by rw [total_restrict _ hQ hδ]; exact hcov u k)
  obtain ⟨v,hv⟩ := hs F hc' hd
  exact ⟨v,fun k ↦ (hv _).trans (he k)⟩

/-- Direct compact picture from global normalized induction. -/
def globalPicture (hQ : IsClosed (Q : Set G)) (hδ : Continuous M.split.δ)
    (hφ : Continuous φ) (hs : Global M) :
    FineExterior.Picture M.K.subtype (Q.comap M.K.subtype).subtype
      (fun h ↦ φ (toParabolic _ _ h)) X :=
  letI := compact_intersection M hQ
  FineExterior.normalized M (fun x ↦ ⟨x,rfl⟩) (toParabolic Q M.K) (fun _ ↦ rfl)
    (hδ.comp ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _))
    (fun _ ↦ rfl) (extends_global M hQ hδ hφ hs)

end BMSZ.Theory.FineSections
