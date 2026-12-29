import CombUnipotent.AC.ExactProjection
import CombUnipotent.AC.ClassLoss
import CombUnipotent.AC.BundleBound
import CombUnipotent.AC.RealizedLength

/-! # Combining the geometric losses with two ordinary quotients -/

noncomputable section
namespace BMSZ.AC
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open Homogeneous hiding Poly
open scoped Classical Fibres TensorProduct

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}

namespace Bundles
open Fock
variable {ι : Type} [Fintype ι] [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {L : KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ KGroup (dualCover t) xs}
variable
  [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]


variable (Z : Model s t α β b) (hs : ClassicalCover s) (ht : ClassicalCover t)
  {X : Type} [AddCommGroup X] [Module ℂ X] (M : HC s X)

section

variable (T : HC t (Z.Full M)) (F : HC.Filtration M) (U : HC.Filtration T)

/-- Work on the prescribed action of the full quotient. Only a change of
compact action along an equality precedes filtration independence. -/
theorem realized_cycle (hr : Z.Realizes M T) (hx : (shape P xs).Nonempty)
    (good : Good ((Z.presentation M F.agrees).raising Z.onto Z.tgt).layers (Z.K M))
    (hv : (Mixed.classes (dualCover t) xs).valid good.graded) :
    U.Supported xs ∧ cycle (dual_classical ht) xs good.graded = U.targetCycle ht xs := by
  have hk : (T.K : H → Module.End ℂ (Z.Full M)) = Z.K M := funext hr.1
  have change_action {k k' : H → Module.End ℂ (Z.Full M)} {D : Layers W (Z.Full M)}
      (e : k = k') (g : Good D k) : ∃ g' : Good D k', g.graded = g'.graded := by
    subst k'
    exact ⟨g,rfl⟩
  obtain ⟨g,e⟩ := change_action hk.symm good
  obtain ⟨hu,_,eq⟩ := Commutative.independent_dual ht T g U.good
    (fun u ↦ (hr.2 _).symm) U.agrees ((Mixed.domain _ _ _).mp hv).2.1
  refine ⟨?_,?_⟩
  · unfold HC.Filtration.Supported
    rwa [slice_rank hx]
  · rw [e]
    exact congrArg (extend (dual_classical ht) xs) eq

end

section

variable {R : Type} [AddCommGroup R] [Module ℂ R] (T : HC t R)
  {Y J : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup J] [Module ℂ J]
  {S : HC t Y} {I : HC t J} (p : HC.Projection T S) (q : HC.Projection S I)
  (F : HC.Filtration M) (U : HC.Filtration T) (A : HC.Filtration S) (B : HC.Filtration I)
  (K : HC.Filtration (HC.sub p.respects.ker)) (N : HC.Filtration (HC.sub q.respects.ker))

/-- The classes used here are those of the five specified target
filtrations, including independently chosen filtrations on the kernels.
The two other losses use the canonical map and the actual layer maps. -/
def Measurements (xs : DualPart)
    (u : GroupOf s (DualPart.momentDescent xs (finrank ℂ V)) →ₗ[ℂ] GroupOf (dualCover t) xs) :
    Prop :=
  let ys := DualPart.momentDescent xs (finrank ℂ V)
  let D := Z.presentation M F.agrees
  let f := D.comparison Z.onto Z.src Z.tgt Z.actions F.good
  let h := dual_classical ht
  let E := Mixed.classes (dualCover t) xs
  let loss := fun i ↦ extend h xs (layerLoss E b xs (M.compatible F.good F.agrees) i)
  F.Supported ys ∧ cycle hs ys F.good.graded ∈ Homogeneous.actual (orbitBundles s ys) ∧
  U.Supported xs ∧ A.Supported xs ∧ B.Supported xs ∧ K.Supported xs ∧ N.Supported xs ∧
  ∃ (r : ℕ) (_ : power F.levels.Gr (input Q xs) r = ⊥)
      (g : Good (D.raising Z.onto Z.tgt).layers (Z.K M))
      (e : ∀ k z, f (b.action F.good.graded k z) = g.graded k (f z)),
    Function.Surjective f ∧
    Chain (orbitBundles (dualCover t) xs) r (u (cycle hs ys F.good.graded))
      (U.targetCycle ht xs) (A.targetCycle ht xs) (B.targetCycle ht xs)
      (K.targetCycle ht xs) (N.targetCycle ht xs) (cycle h xs (onKernel f e)) loss

/-- Change the realization of the first term without changing the two
projections or the filtrations on their kernels. -/
theorem measurements_of_cycle (T₀ : HC t (Z.Full M)) (U₀ : HC.Filtration T₀)
    (hr : Z.Realizes M T₀)
    (he : U₀.Supported xs → U.Supported xs ∧ U₀.targetCycle ht xs = U.targetCycle ht xs)
    (hL : OnGenerators L)
    (h : DualPart.RegularDescent xs (finrank ℂ V)) (hx : (shape P xs).Nonempty)
    (hp : F.Supported (DualPart.momentDescent xs (finrank ℂ V))) :
    Measurements Z hs ht M T p q F U A B K N xs (transferComplex hs ht L) := by
  have pow := rank_power hp.choose_spec
  obtain ⟨g,e,hf,hv,hw,hd,hl,eq⟩ :=
    graded_loss Z hs ht (Z.polar h hx) hL M F.good F.agrees pow
  obtain ⟨hu₀,ea⟩ := realized_cycle Z ht M T₀ F U₀ hr hx g hw
  obtain ⟨hu,ec⟩ := he hu₀
  obtain ⟨hk,ha,ep⟩ := p.formula ht hx U hu A K
  obtain ⟨hn,hb,eq'⟩ := q.formula ht hx A ha B N
  rw [ea,ec] at eq
  exact ⟨hp,cycle_actual hs hv,hu,ha,hb,hk,hn,hp.choose,pow,g,e,hf,
    chain (B.actual_target ht hb) (K.actual_target ht hk) (N.actual_target ht hn)
      hd hl ep eq' eq⟩

end

variable (T : HC t (Z.Full M))
  {Y J : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup J] [Module ℂ J]
  {S : HC t Y} {I : HC t J} (p : HC.Projection T S) (q : HC.Projection S I)
  (F : HC.Filtration M) (U : HC.Filtration T) (A : HC.Filtration S) (B : HC.Filtration I)
  (K : HC.Filtration (HC.sub p.respects.ker)) (N : HC.Filtration (HC.sub q.respects.ker))

theorem measurements (hr : Z.Realizes M T) (hL : OnGenerators L)
    (h : DualPart.RegularDescent xs (finrank ℂ V)) (hx : (shape P xs).Nonempty)
    (hp : F.Supported (DualPart.momentDescent xs (finrank ℂ V))) :
    Measurements Z hs ht M T p q F U A B K N xs (transferComplex hs ht L) :=
  measurements_of_cycle Z hs ht M T p q F U A B K N T U hr (fun hu ↦ ⟨hu,rfl⟩) hL h hx hp

end Bundles

end BMSZ.AC
