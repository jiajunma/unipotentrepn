import CombUnipotent.Howe.DenseGraph
import CombUnipotent.Howe.SourceModerate
import CombUnipotent.Howe.JointExpansion

/-!
# Continuous scalar coefficients in a specified smooth dual

At a compact-finite oscillator vector the pairing identity comes
from the finite expansion. Its graph on the whole space is closed
and equivariant. Strictness on the source group gives existence on
all oscillator vectors, with continuity in the oscillator variable.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.GoodCoinvariant Theory.InducedUnitary Symplectic
open QuotientDual BMSZ.Howe
open Theory.GoodIntegral.OscillatorChoice.Rallis.Ladder

attribute [local instance] Two.model_poly

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {X U : Action A.G} {Y : Action S.G} {J : Pairing X.V U.V}
  (a : Contragredient P.source (operators X) (operators U) J)
  (b : P.howePair.Joint U Y) (hy : CasselmanWallach P.target (operators Y))

include a hy in
theorem scalar_coefficient (M : Y.V →L[ℂ] ℂ) :
    ∃ T : Model P.dim →L[ℂ] X.V, ∀ w u, M (b.B u w) = J (T w) u := by
  let L : Submodule ℂ (Model P.dim × X.V) :=
    { carrier := {z | ∀ u, M (b.B u z.1) = J z.2 u}
      zero_mem' := by
        intro u
        exact (congrArg M (map_zero (b.B u))).trans ((map_zero M).trans (by simp))
      add_mem' := by
        rintro z v hz hv u
        refine (congrArg M (map_add (b.B u) z.1 v.1)).trans ?_
        rw [map_add,Prod.snd_add,map_add,LinearMap.add_apply]
        exact congrArg₂ (· + ·) (hz u) (hv u)
      smul_mem' := by
        rintro c z hz u
        refine (congrArg M (map_smul (b.B u) c z.1)).trans ?_
        rw [map_smul,Prod.smul_snd,map_smul,LinearMap.smul_apply]
        exact congrArg (c • ·) (hz u) }
  have hc : IsClosed (L : Set (Model P.dim × X.V)) := by
    change IsClosed {z : Model P.dim × X.V | ∀ u, M (b.B u z.1) = J z.2 u}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun u ↦ isClosed_eq
      (M.continuous.comp ((b.continuous_right u).comp continuous_fst))
      (a.pairing.continuous.comp (continuous_snd.prodMk continuous_const))
  have hs (g : A.G) w x (h : (w,x) ∈ L) :
      (P.sourceOperators g w,operators X g x) ∈ L := by
    intro u
    change M (b.B u (P.howePair.W.act (1,g) w)) = J (operators X g x) u
    refine (congrArg M (b.source_act g u w)).trans ((h (operators U g⁻¹ u)).trans ?_)
    rw [a.pairing.adjoint,inv_inv]
  have hd : DenseRange (fun z : L ↦ z.val.1) := by
    have h : algebraic P.dim ≤ L.map (LinearMap.fst ℂ _ _) := by
      apply iSup_le
      intro d w hw
      have hf : FiniteOrbit A.native.K.subtype P.sourceOperators w := by
        apply Submodule.finiteDimensional_of_le (S₂ := grade P.dim d)
        exact Submodule.span_le.mpr (by rintro _ ⟨k,rfl⟩; exact P.gradeSource d k w hw)
      obtain ⟨n,x,y,e⟩ := joint_expansion a b hy w hf
      refine ⟨(w,∑ i, M (y i) • x i),?_,rfl⟩
      intro u
      change M (b.B u w) = J (∑ i, M (y i) • x i) u
      simp only [e,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
        mul_comm]
    intro w
    refine closure_mono ?_ (dense P.dim w)
    intro z hz
    obtain ⟨v,hv,hvz⟩ := h hz
    exact ⟨⟨v,hv⟩,hvz⟩
  exact dense_graph P.source_moderate a.left L hc hs hd (by
    intro x hx
    exact a.pairing.left x (fun u ↦ (hx u).symm.trans
      ((congrArg M (map_zero (b.B u))).trans (map_zero M))))

def scalarMap (M : Y.V →L[ℂ] ℂ) : Model P.dim →L[ℂ] X.V :=
  (scalar_coefficient a b hy M).choose

theorem scalar_apply (M : Y.V →L[ℂ] ℂ) (w) (u) :
    J (scalarMap a b hy M w) u = M (b.B u w) :=
  ((scalar_coefficient a b hy M).choose_spec w u).symm

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
