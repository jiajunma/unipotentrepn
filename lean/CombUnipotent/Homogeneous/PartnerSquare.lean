import CombUnipotent.Homogeneous.PartnerAction
import CombUnipotent.Analysis.IntegralCycleReflectionVacuum

/-! # The derivative in Lemma 8.23 on an arbitrary incident pair of representatives -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {s : Cover G C} {t : Cover H P}
  {xs ys : DualPart} {b : Analysis.Kind}
  {i : (orbitRanks C ys).points} {j : (orbitRanks P xs).points}
  {f : W →ₗ[ℂ] V}

variable (hd : P.IsHoweDual C) (hr : DualPart.RegularDescent xs (finrank ℂ V))
  (hv : Stabilizer.VacuumSquares s t C.gradingSignature P.gradingSignature)
  {p x : Module.End ℂ W} {y : Module.End ℂ V} {k : ℂ → H}

include hd hr hv

theorem partner_derivative (hf : f ∈ P.polarization C)
    (hl : P.momentLeft C f = x) (hu : P.momentRight C f = y)
    (hx : HasColumns x xs) (hy : HasColumns y (DualPart.momentDescent xs (finrank ℂ V)))
    (e : Cycle.Datum s y) (hp : p ∈ central P x) (hk : Curve (dualCover t) x p k) :
    ∃ l : ℂ → G, (∀ z, s.Matches t f (l z) (k z)) ∧
      UnitDerivative (fun z ↦ (t.vacuum (k z) * s.vacuum (l z) * e.action (l z))^2)
        (tr (ad p) (central P x)) := by
  subst x y
  have hb : Below (P.momentRight C f) (DualPart.momentDescent xs (finrank ℂ V)) :=
    fun r ↦ (hy r).le
  obtain ⟨q,l,m,hv',hm⟩ := Stabilizer.curve_partner hd hf hx hb hr hp hk s
  exact ⟨l,hm,Stabilizer.output_derivative hd hf hx hb hr hv m hk hv' e⟩

variable {a : (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).points}
  {B : AC.Generator (dualCover t) xs}

theorem partner_square
    (hf : f ∈ AC.incident P C a B.base)
    (e : Cycle.Datum s ((orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).matrix a))
    (h : PartnerAction s t f e.action B) :
    EntrySquare (dualCover t) (orbitRanks P xs) B := by
  intro p hp k hk
  obtain ⟨l,hm,hd'⟩ := partner_derivative hd hr hv hf.1 hf.2.1 hf.2.2
    ((orbitRanks P xs).column _ B.base.prop) ((orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).column _ a.prop) e hp hk
  let T (z : ℂ) := B.action ⟨k z,(dualCover t).compact _,hk.central z⟩
  let c (z : ℂ) := t.vacuum (k z) * s.vacuum (l z) * e.action (l z)
  have hs (z : ℂ) (v : B.space) : T z v = c z • v := h _ _ (hm z) v
  intro v φ
  have he (z : ℂ) : φ (((T z)^2) v) = c z ^ 2 * φ v := by
    rw [pow_two,mul_apply_eq_comp,hs,hs,smul_smul,← pow_two,map_smul,smul_eq_mul]
  change HasDerivAt (fun z ↦ φ (((T z)^2) v)) _ _
  simp only [he,LinearMap.smul_apply,one_apply_eq_self,map_smul,smul_eq_mul]
  exact hd'.derivative.mul_const _

end BMSZ.Homogeneous
