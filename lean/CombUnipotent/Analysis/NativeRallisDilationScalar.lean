import CombUnipotent.Analysis.NativeRallisDilationPower

/-! # A compact-finite section whose normalized dilations concentrate -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open RootDensity Symplectic StarExact StarExact.Dilation QuotientDual
open Filter Topology MeasureTheory
open scoped Classical


attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv

variable {R : ClassicalGroup}
open StarExact.IntegralTests Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open OpenCell OpenCell.Compact Family Theory.GoodIntegral
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
    {F : Family A U R s xs q} {k : Cases s xs}
    {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
    {Y : Sections R} (B : ScalarSection u ψ Y)

/-- Concentration is a statement about a single scalar compact model.
All data are independent of the representation being mapped to this model. -/
def Concentrates : Prop :=
  let χ := Extension.restriction R.native.K.subtype (u.frame.native.char ψ)
  ∃ (v : Y.X) (g : R.G) (w : ℕ → ℂ)
    (D : Finset (ℝ → R.native.K)) (b : C(R.native.K,ℂ)) (δ : R.native.K → ℝ)
    (C₁ C₂ : ℝ),
    FiniteOrbit R.native.K.subtype Y.τ v ∧
    (∃ a r : ℝ, 0 ≤ a ∧ 0 ≤ r ∧ ∀ n : ℕ, ‖w n‖ ≤ a * r^n) ∧
    Continuous δ ∧ (∀ d ∈ D, Direction d) ∧ 0 ≤ C₁ ∧ Variation χ D b δ C₁ ∧
    Moments R.dk χ (fun n ↦ B.compact (w n • Y.τ (g^n) v)) b δ C₂

theorem move_formula (x : Y.X) (k : R.native.K) :
    B.compact (Y.τ k.val⁻¹ x) = move (B.compact x) k := by
  ext z
  rw [← B.translate]
  change B.compact ((Y.τ z.val * Y.τ k.val⁻¹) x) 1 = B.compact x (z*k⁻¹)
  rw [← map_mul,← B.translate _ (z*k⁻¹)]
  rfl

variable {X : Type} [AddCommGroup X] [Module ℂ X] [UniformSpace X]
  [IsUniformAddGroup X] [PolynormableSpace ℂ X] [CompleteSpace X]
    [FirstCountableTopology X] [T2Space X] {t : R.G → X →L[ℂ] X}
  {W : Type} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [T2Space W]
  [SeparatingDual ℂ W] {L : X →L[ℂ] W} {j : C(R.native.K,ℂ) →L[ℂ] W}

theorem lift_scalar (hp : Concentrates B)
    (hc : ∀ x, Continuous fun g ↦ t g x)
    (ht : Moderate (RadialGrowth.weight R.native.coord) t)
    (hf : ∀ v, FiniteOrbit R.native.K.subtype Y.τ v →
      ∃ x, ∀ g, L (t g x) = j (B.compact (Y.τ g v))) (y : Y.X) :
    ∃ x, L x = j (B.compact y) := by
  obtain ⟨v,g,w,D,b,δ,a,c,hv,hw,hδ,hD,ha,he,h⟩ := hp
  obtain ⟨x,hx⟩ := hf v hv
  let z := fun (n : ℕ) (k : R.native.K) ↦ w n • t (k.val⁻¹ * g^n) x
  have hz : Translates L j (fun n ↦ B.compact (w n • Y.τ (g^n) v)) z := by
    refine ⟨fun n ↦ ?_,fun n k ↦ ?_,dilated_cost ht x g w hw⟩
    · exact continuous_const.smul
        ((hc x).comp (continuous_subtypeVal.inv.mul continuous_const))
    unfold z
    rw [map_smul,hx,← move_formula B,
      map_smul,map_smul,map_smul,map_mul]
    rfl
  obtain ⟨hs,hu⟩ := (B.full _).mp ⟨y,rfl⟩
  exact lift_sections h hδ hD ha he hz _ hs hu

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
