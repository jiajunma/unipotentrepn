import CombUnipotent.AC.Deck
import CombUnipotent.AC.Source

/-! # Local algebraicity in the matrix and vacuum coordinates -/

noncomputable section
namespace BMSZ.AC.Mixed
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}
  {L M N : Type} [AddCommGroup L] [Module (Poly V) L] [AddCommGroup M] [Module (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N]
  {u : G → L →+ L} {v : G → M →+ M} {w : G → N →+ N}

open Module

variable {X : Type} [AddCommGroup X] [Module ℂ X] {k : G → Module.End ℂ X}

/-- For a representation the span of an orbit is stable. Every vector
must have a finite orbit span, and every scalar coefficient must belong
to the actual coordinate ring of the cover. -/
def LocallyAlgebraic (s : Cover G Q) (k : G → Module.End ℂ X) : Prop :=
  ∀ x : X, (∃ U : Submodule ℂ X, FiniteDimensional ℂ U ∧ ∀ g, k g x ∈ U) ∧
    ∀ l : Dual ℂ X, (fun g ↦ l (k g x)) ∈ CoverRing.ring s

theorem local_of_rational (hr : Rational s k) : LocallyAlgebraic s k := by
  intro x
  refine ⟨?_,CoverRing.rational s hr x⟩
  obtain ⟨_,_,ha,hb,he⟩ := hr x
  obtain ⟨A,_,hA⟩ := HC.finite_values ha
  obtain ⟨B,_,hB⟩ := HC.finite_values hb
  refine ⟨A ⊔ B,inferInstance,fun g ↦ ?_⟩
  have h := (A ⊔ B).smul_mem (s.vacuum g⁻¹)
    (show s.vacuum g • k g x ∈ A ⊔ B by
      rw [he]; exact Submodule.add_mem_sup (hA _) (B.smul_mem _ (hB _)))
  rwa [← mul_smul,← map_mul,inv_mul_cancel,map_one,one_smul] at h

theorem vector_expansion (hs : ClassicalCover s) {f : G → X}
    (U : Submodule ℂ X) [FiniteDimensional ℂ U] (hf : ∀ g, f g ∈ U)
    (h : ∀ l : Dual ℂ X, (fun g ↦ l (f g)) ∈ CoverRing.ring s) :
    ∃ a b : G → X, MatrixMap s a ∧ MatrixMap s b ∧
      ∀ g, f g = a g + s.vacuum g • b g := by
  obtain ⟨p,hp⟩ := U.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  let B := Module.finBasis ℂ U
  choose a b ha hb he using fun i ↦ Joint.expand hs (h ((B.coord i).comp p))
  have hu := MatrixMap.sum Finset.univ (fun i ↦ (ha i).smul (MatrixMap.constant (B i)))
  have hv := MatrixMap.sum Finset.univ (fun i ↦ (hb i).smul (MatrixMap.constant (B i)))
  refine ⟨_,_,hu.post U.subtype,hv.post U.subtype,fun g ↦ ?_⟩
  have heq : p (f g) = (⟨f g,hf g⟩ : U) := DFunLike.congr_fun hp ⟨_,hf g⟩
  have eq : f g = U.subtype (p (f g)) := by rw [heq]; rfl
  calc
    _ = U.subtype (∑ i, (B.coord i) (p (f g)) • B i) := by
      simpa only [Basis.coord_apply,B.sum_repr] using eq
    _ = _ := by
      rw [← map_smul,← map_add,Finset.smul_sum,← Finset.sum_add_distrib]
      apply congrArg U.subtype
      apply Finset.sum_congr rfl
      intro i _
      have e : B.coord i (p (f g)) = a i g + s.vacuum g * b i g := he i g
      rw [e,add_smul,mul_smul]

theorem local_iff (hs : ClassicalCover s) : LocallyAlgebraic s k ↔ Rational s k := by
  refine ⟨fun h x ↦ ?_,local_of_rational⟩
  obtain ⟨⟨U,_,hU⟩,hr⟩ := h x
  let f := fun g ↦ s.vacuum g • k g x
  have hv (l : Dual ℂ X) : (fun g ↦ l (f g)) ∈ CoverRing.ring s := by
    simp only [f,map_smul,smul_eq_mul]
    exact (CoverRing.ring s).mul_mem (CoverRing.coord s (.inr true)).prop (hr l)
  obtain ⟨a,b,⟨A,hA,ha⟩,⟨B,hB,hb⟩,he⟩ :=
    vector_expansion hs U (fun g ↦ U.smul_mem _ (hU g)) hv
  exact ⟨A,B,hA,hB,fun g ↦ by rw [ha,hb]; exact he g⟩

end BMSZ.AC.Mixed
