import CombUnipotent.Howe.OneModel

/-!
# The two signs at the first step

The negative form on a line contributes one determinant, as does
the indicated painting bit. Their product selects the oscillator
character. At dimension zero the full oscillator survives.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters


open Analysis.SectionTen
open Analysis.Heisenberg
open GoodIntegral.OscillatorChoice.Rallis.OrdinaryPair (unit)
attribute [local instance] Two.model_poly Analysis.CompletedTensor.polynormable
  Analysis.QuotientDual.polynormable_quotient
local instance (n : ℕ) : UniformContinuousConstSMul ℂ (Model n) :=
  ⟨fun c ↦ (c • ContinuousLinearMap.id ℂ (Model n)).uniformContinuous⟩

variable {x : ℕ} (p : Paint [x]) (Q : SchrödingerPair (TargetGroup p) (SourceGroup p))

def lineSign (g : (SourceGroup p).G) : ℂ :=
  (if p.before then fullDet (SourceGroup p) g else 1) *
    (if (SourceGroup p).sig.p = 0 then fullDet (SourceGroup p) g else 1)

variable {χ : UnitaryCharacter (SourceGroup p).G} (hc : InitialCharacter (S := SourceGroup p) χ)
include hc

theorem sign_line (hd : (SourceGroup p).sig.dim = 1) (g : (SourceGroup p).G) :
    (pre p).val g * χ.val g = lineSign p g := by
  have hk : (SourceGroup p).sig.kind = .B := by
    rw [source_kind,source_one_kind p hd];rfl
  unfold lineSign
  congr 1
  · cases h : p.before with
    | false => rw [pre_off p h];rfl
    | true => rw [(pre_on p h).2];rfl
  split
  next h => exact hc.negative hk h g
  next h => exact hc.ordinary (by rw [hk];decide) (fun _ ↦ h) g

theorem sign_zero (hd : (SourceGroup p).sig.dim = 0) (u : Model Q.dim) (g : (SourceGroup p).G) :
    ((pre p).val g * χ.val g) • Q.sourceOperators g u = u := by
  obtain ⟨z,rfl⟩ := (unit (Model Q.dim)).surjective u
  have h := twist_genuine (pre p) (op_kernel _ _ _) (line_genuine χ hc)
  exact (Q.scalar_diagonal (input_scalar p χ) g z).symm.trans
    (congrArg (unit (Model Q.dim)) (Q.zero_diagonal hd h g z))

def firstSpace : Set (Model Q.dim) :=
  if (SourceGroup p).sig.dim = 0 then Set.univ
  else {u | ∀ k, lineSign p k • Q.sourceOperators k u = u}

theorem first_space_eq :
    {u | ∀ k, ((pre p).val k * χ.val k) • Q.sourceOperators k u = u} = firstSpace p Q := by
  unfold firstSpace
  split
  next h => exact Set.eq_univ_of_forall (fun u ↦ sign_zero p Q hc h u)
  next h =>
    have hd : (SourceGroup p).sig.dim = 1 := by have := first_source p; omega
    simp only [sign_line p hc hd]

omit hc in
theorem one_model (P : Choices) :
    ∃ (δ : UnitaryCharacter (SourceGroup p).G), InitialCharacter (S := SourceGroup p) δ ∧
      ∃ (e : row P p.tail = tag p.kind.dual p.tail.sign (label (GLUnitary.line δ.val))),
      ∃ j : (row_rep P p).V →L[ℂ] Model Q.dim,
        Function.RightInverse j (scalarProjection P p Q δ e) ∧
        Set.range j = firstSpace p Q ∧
        ∀ g y, j ((row_rep P p).act g y) =
          (post p).val g • (Analysis.Symplectic.target Q.ω).act g (j y) := by
  have := (SourceGroup p).compact_iff_rank.mpr (small_rank (first_source p))
  obtain ⟨δ,h,e⟩ := initial_label P p
  obtain ⟨j,hj,hr,he⟩ := scalar_model P p Q δ e
  exact ⟨δ,h,e,j,hj,hr.trans (first_space_eq p Q h),he⟩

end BMSZ.Howe.SmoothTower
