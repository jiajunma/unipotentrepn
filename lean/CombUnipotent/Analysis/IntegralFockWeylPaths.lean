import CombUnipotent.Analysis.IntegralFockSchrodinger
import CombUnipotent.Analysis.IntegralFockMatch

/-! # Weak Weyl differentiation along real one-parameter subgroups -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
open Module Finset Symplectic Heisenberg Real
open scoped Classical InnerProductSpace
open Complex (I)

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}

open Fock.Analytic

variable {D : Adapted C l} {I V G : Type*} [Group G] [Fintype I]
  [AddCommGroup V] [Module ℂ V] {P : Paths V G I}
  {S : G → Model l →L[ℂ] Model l}

omit [Group G] [Fintype I] in
theorem smooth_action (B : Differential P S)
    (hm : ∀ i s t v, S (P.line i (s+t)) v = S (P.line i s) (S (P.line i t) v)) :
    SmoothAlong P S := by
  intro i u L
  have hd (v t) : HasDerivAt (fun x ↦ L (S (P.line i x) v))
      (L (S (P.line i t) (B.atLine i v))) t := by
    have he : HasDerivAt (fun z ↦ L (S (P.line i (t+z)) v))
        (L (S (P.line i t) (B.atLine i v))) (t-t) := by
      simp only [sub_self,hm]
      exact B.deriv i v (L.comp (S (P.line i t)))
    simpa only [add_sub_cancel] using he.comp_sub_const t t
  apply contDiff_infty.mpr
  intro n
  induction n generalizing u with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun t ↦ (hd u t).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hd u t).differentiableAt,by simp,?_⟩
    rw [show deriv (fun x ↦ L (S (P.line i x) u)) =
      fun t ↦ L (S (P.line i t) (B.atLine i u)) from funext fun t ↦ (hd u t).deriv]
    exact ih _

variable [FiniteDimensional ℂ E]

/-- A real path system, the infinitesimal matrices of its phase action,
and the Weyl normalization before any passage to the Fock space. -/
structure WeylAlong (D : Adapted C l) (P : Paths V G I)
    (S : G → Model l →L[ℂ] Model l) (A : Coordinate V → Module.End ℂ E) where
  zero : ∀ i, P.line i 0 = 1
  add : ∀ i s t, P.line i (s+t) = P.line i s * P.line i t
  tangent : I → Module.End ℂ E
  reads : ∀ z, ∑ k, P.coeff z k • tangent k = A z
  test : ∀ k v (L : Model l →L[ℂ] ℂ),
    HasDerivAt (fun t ↦ L (S (P.line k t) v))
      (L (Quantization.quantize C (op D) (tangent k) v)) 0

variable {A : Coordinate V → Module.End ℂ E} (h : WeylAlong D P S A)

def WeylAlong.diff (h : WeylAlong D P S A) : Differential P S :=
  ⟨fun k ↦ Quantization.quantize C (op D) (h.tangent k),h.test⟩

theorem WeylAlong.act (z : Coordinate V) :
    h.diff.act z = Quantization.quantize C (op D) (A z) := by
  simp only [Differential.act,diff,← h.reads,Quantization.quantize,Quantization.block_apply,
    LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,sum_mul,smul_mul_assoc,
    Finset.smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ smul_comm ..

include h in
theorem WeylAlong.combine (z : Coordinate V) (v : Model l) (L : Model l →L[ℂ] ℂ) :
    L (Quantization.quantize C (op D) (A z) v) =
    ∑ k, P.coeff z k * deriv (fun t ↦ L (S (P.line k t) v)) 0 := by
  rw [← h.act,Differential.act_apply,map_sum]
  exact sum_congr rfl fun k _ ↦ by rw [map_smul,smul_eq_mul,(h.diff.deriv k v L).deriv]


variable {H X : Type*} [TopologicalSpace G] [TopologicalSpace H] [Group H]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  {r : G →* (X →L[ℂ] X)} {Ω : Heisenberg.Oscillator (H × G) l}

theorem WeylAlong.source (h : WeylAlong D P (Symplectic.source Ω) A)
    (B : Differential P r) (z : Coordinate V) (v : Model l) (x : X) :
    (Quantization.quantize C (op D) (A z) v,B.act z x) ∈ directions Ω r v x := by
  have he (k : I) : (h.diff.atLine k v,B.atLine k x) ∈ directions Ω r v x := by
    refine Submodule.subset_span ⟨P.line k,h.zero k,h.diff.deriv k v,?_⟩
    intro L
    have hinv (t : ℝ) : (P.line k t)⁻¹ = P.line k (-t) :=
      inv_eq_of_mul_eq_one_right (by rw [← h.add,add_neg_cancel,h.zero])
    simp only [hinv,map_neg]
    have hi := (B.deriv k x L).scomp_of_eq (0 : ℝ) (hasDerivAt_id' (0:ℝ)).neg
      (by simp)
    simp only [Function.comp_def,Pi.neg_apply,neg_smul,one_smul] at hi
    exact hi
  rw [← h.act]
  convert (directions Ω r v x).sum_mem (t := Finset.univ) (f := fun k ↦ P.coeff z k • (h.diff.atLine k v,B.atLine k x))
    (fun k _ ↦ (directions Ω r v x).smul_mem (P.coeff z k) (he k)) using 1
  exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])

end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
