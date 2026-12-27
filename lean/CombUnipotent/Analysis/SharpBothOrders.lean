import CombUnipotent.Analysis.SharpWindowLift

/-! # The split family on both actual integral quotients -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open SectionTen.InductionStep Symplectic Heisenberg Two QuotientDual
open Heisenberg.TensorIdentification ActualMargins
variable {S A U R : ClassicalGroup} {l m n : ℕ} (d : ClassicalGroup.Diagram S A U R l m n)

open ActualMargins
attribute [local instance] CompletedTensor.polynormable Two.model_poly
variable {κ : ℕ} {τ : ℝ} (e : Split S.sig A.sig U.sig κ) (k : S.sig.kind = .Cstar)
  (hv : S.sig.p = S.sig.q) (z : d.Phases) (hs : 0 < S.sig.rank) (ha : 0 < A.sig.rank)
  (hν : 0 < A.sig.kind.nu A.sig.dim)
  (hτ : 0 ≤ τ) (ht : τ < 3) (hν' : (κ:ℝ)+τ ≤ A.sig.kind.nu A.sig.dim)

variable {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
  (Z : SphericalModel A (parameter A κ τ) π J)

def BothOrders (d : ClassicalGroup.Diagram S A U R l m n) (κ : ℕ) (τ : ℝ)
    (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V) : Prop :=
  Bounded A.native.geometry A.sig.kind.mult (-(κ:ℝ)-τ) A.native.profile π J ∧
  LiftInterval d.first U τ π J ∧
  (∃ x y, (Integrable (integrand d.first (fun g ↦ J (π g x) y)
    (fun g ↦ d.second.vacuum (1,g))) (S.dg.prod A.dg) ↔ τ < 1)) ∧
  ∃ p q c, ∃ I : MatrixIntegral S.dg (coefficients (unitRep S) (LinearMap.mul ℂ ℂ))
    (fun g ↦ d.ambient.coeff (1,g)) p q c,
    0 < c ∧ Projects d.ambient I (unitRep S) ∧
    QuotientDual.Paired ((Symplectic.target d.ambient).onQuotient I)
      ((Symplectic.target d.ambient).onRight I) (Pairing.reduce I.form) ∧
    IsGreatest {η | Bounded R.native.geometry R.sig.kind.mult η R.native.profile
      ((Symplectic.target d.ambient).onQuotient I) (Pairing.reduce I.form)}
      (ambientOrder S.sig A.sig U.sig) ∧
    (ConvergentPair A.native.geometry R.native.geometry S.sig.kind.mult U.sig.dim
      A.native.profile R.native.profile π J
      ((Symplectic.target d.ambient).onQuotient I) (Pairing.reduce I.form) ↔ τ < 1)

include e k hv z hs ha hν hτ ht hν'

include Z in
theorem both_orders : BothOrders d κ τ π J := by
  obtain ⟨h₀,h₁,horder⟩ := parameter_bounds hν (add_nonneg (Nat.cast_nonneg _) hτ) hν'
  obtain ⟨hb,hL⟩ := interval d.D Z h₀ h₁ hs ha z.first z.middle z.source e k hv horder hτ ht
  obtain ⟨x,y,hxy,_⟩ := Z.witness h₀
  have hm := ((ClassicalGroup.pairing hb).comp ((Z.cont x).prodMk
    (continuous_const (y := y)))).measurable
  rw [horder] at hxy
  have he : 0 < second S.sig A.sig U.sig := by rw [(split_exponents e k τ).2.1]; norm_num
  have hv' := Or.inl (balanced_split d e) (b := ¬ unitaryGrade S.sig.kind)
  obtain ⟨p,q,c,I,hc,hp,hq,_⟩ := ambient_integral d he
  have hr : -(κ:ℝ)-1 < -(κ:ℝ)-τ ↔ τ < 1 := by constructor <;> intro h <;> linarith
  refine ⟨hb,hL,⟨x,y,?_⟩,p,q,c,I,hc,hp,hq,ambient_greatest d I z he hv' hs ha,?_⟩
  · exact (split_iff d.D d.src d.D' d.tgt hs ha e (upper_of_bounded hb x y) hxy hm).trans hr
  · exact (lemma_7_11_pair_iff d I z he hv' hs ha e hb x y hm hxy).trans hr

theorem induced_window :
    QuotientDual.Paired (induced A (parameter A κ τ)) (induced A (2-parameter A κ τ))
      (inducedPairing A) ∧
    BothOrders d κ τ (induced A (parameter A κ τ)) (inducedPairing A) :=
  ⟨induced_paired A _,both_orders d e k hv z hs ha hν hτ ht hν' (inducedModel A _)⟩

end BMSZ.Analysis.Sharp
