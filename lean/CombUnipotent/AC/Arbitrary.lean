import CombUnipotent.AC.ModelComparison
import CombUnipotent.AC.DualVacuum

/-! # Transport to every good target filtration on the actual full lift -/

noncomputable section
namespace BMSZ.AC.Model
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres TensorProduct

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}

open Fock
variable {ι : Type} [Fintype ι] [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {L : KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ KGroup (dualCover t) xs}
variable
  [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]

variable (Z : Model s t α β b) (hs : ClassicalCover s) (ht : ClassicalCover t)

variable (hL : OnGenerators L) (h : DualPart.RegularDescent xs (finrank ℂ V))
  (hx : (shape P xs).Nonempty)

include hs ht hL h hx

/-- All choices of good filtrations on the source and the realized
target give the same upper bound. The class on the target is read
in the coordinates of the dual vacuum of the geometric map. -/
theorem arbitrary_upper {X : Type} [AddCommGroup X] [Module ℂ X] (M : HC s X)
    (T : HC t (Z.Full M)) (hr : Z.Realizes M T)
    {F : Layers V X} (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (HC.direction Q u))
    {U : Layers W (Z.Full M)} (hU : Good U T.K)
    (hb : ∀ u, U.act u = T.D (HC.direction P u))
    (hp : ∃ n, power F.Gr (sliceIdeal Q (DualPart.momentDescent xs (finrank ℂ V))) n = ⊥) :
    let D := Mixed.classes s (DualPart.momentDescent xs (finrank ℂ V))
    let E := Mixed.classes (dualCover t) xs
    D.valid hF.graded ∧ E.valid hU.graded ∧ (∃ r, power U.Gr (sliceIdeal P xs) r = ⊥) ∧
      E.value hU.graded ≤ L (D.value hF.graded) := by
  have hk : (T.K : H → Module.End ℂ (Z.Full M)) = Z.K M := funext hr.1
  have up := Z.graded_upper hs ht (Z.polar h hx) hL M hF ha (rank_power hp.choose_spec)
  obtain ⟨hB,hv,_,hb',hl⟩ := up
  have change_action {k k' : H → Module.End ℂ (Z.Full M)} {B : Layers W (Z.Full M)}
      (e : k = k') (a : Good B k) : ∃ a' : Good B k', a.graded = a'.graded := by
    subst k'
    exact ⟨a,rfl⟩
  obtain ⟨hT,he⟩ := change_action hk.symm hB
  rw [he] at hl
  obtain ⟨hu,hw,eq⟩ := Commutative.independent_dual ht T hT hU
    (fun u ↦ (hr.2 _).symm) hb hb'
  refine ⟨hv,hw,?_,eq.symm.le.trans hl⟩
  rwa [slice_rank hx]

end BMSZ.AC.Model
