import CombUnipotent.LeviExtension.Filtration

/-! # Compact finite vectors for the restriction of a Levi representation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.SectionTen.HarishChandra Analysis.StarExact.Decay
open GoodIntegral.Generation GoodOscillator
open scoped Classical

variable {S : ClassicalGroup} {d : S.CoverData} {E : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {H L : Type} [Group H] [Group L]
  (p : S.G × H →* L) (τ : L →* (E →L[ℂ] E))

open Analysis.QuotientDual

/-- Use the group map from the product, including in the case of a
finite central kernel. Neither factor has to be a subgroup of the quotient. -/
def restriction : S.G →* (E →L[ℂ] E) :=
  τ.comp (p.comp (MonoidHom.inl _ _))

def linearAction : H →* (E →L[ℂ] E) :=
  τ.comp (p.comp (MonoidHom.inr _ _))

def compactImage (U : Subgroup H) : Subgroup L := (S.native.K.prod U).map p

theorem factors (g : S.G) (b : H) (x : E) :
    τ (p (g,b)) x = restriction p τ g (linearAction p τ b x) := by
  have hp : p (g,b) = p (g,1) * p (1,b) := by rw [← map_mul]; simp
  rw [hp,map_mul]
  rfl

theorem commuting (b : H) (g : S.G) (x : E) :
    linearAction p τ b (restriction p τ g x) = restriction p τ g (linearAction p τ b x) := by
  rw [← factors]
  have hp : p (g,b) = p (1,b) * p (g,1) := by rw [← map_mul]; simp
  rw [hp,map_mul]
  rfl

variable {p τ} {F : Layers S.V E}
  (hf : Layers.Good (S.native.paths d.finite) S.native.K.subtype (restriction p τ) F)
  (ht : Invariant (restriction p τ) F)

include ht in
theorem linear_preserves (b : H) (n : ℕ) :
    ∀ x ∈ F.space n, linearAction p τ b x ∈ F.space n :=
  ht _ (commuting p τ b) _

include ht hf

theorem compact_preserves (U : Subgroup H) (n : ℕ) :
    ∀ g : compactImage p U, ∀ x ∈ F.space n, τ g x ∈ F.space n := by
  rintro ⟨_,⟨⟨g,b⟩,⟨hg,_⟩,rfl⟩⟩ x hx
  change τ (p (g,b)) x ∈ F.space n
  rw [factors]
  exact hf.stable n ⟨g,hg⟩ _ (linear_preserves ht b n x hx)

theorem finite_iff (U : Subgroup H) (x : E) :
    FiniteOrbit (compactImage p U).subtype τ x ↔
      FiniteOrbit S.native.K.subtype (restriction p τ) x := by
  constructor
  · intro hx
    unfold FiniteOrbit at hx ⊢
    refine @Submodule.finiteDimensional_of_le ℂ E _ _ _ _ _ hx ?_
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact Submodule.subset_span ⟨⟨p (k.val,1),(k.val,1),⟨k.prop,U.one_mem⟩,rfl⟩,rfl⟩
  intro hx
  obtain ⟨n,hn⟩ := hf.exhaustive x hx
  exact in_finite (i := (compactImage p U).subtype) (t := τ) (S := F.space n) (x := x)
    (compact_preserves (d := d) hf ht U n) (hf.finite n) hn

end BMSZ.Theory.LeviExtension
