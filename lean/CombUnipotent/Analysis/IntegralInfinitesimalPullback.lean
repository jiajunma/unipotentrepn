import CombUnipotent.Analysis.IntegralInfinitesimalOrbit
import CombUnipotent.Analysis.IntegralThetaRadical

/-! # Quadratic moment maps and differentiation of pullbacks -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Infinitesimal
open Module LinearMap BMSZ.Orbit MvPolynomial

variable {V W ι : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Fintype ι] (a : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)) (b : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V))
  {x v : ι → ℂ} {L : MvPolynomial ι ℂ → ℂ}

theorem crossing (l : Coordinate V) (u v : ι → ℂ) :
    (∑ i, ∑ j, u i * (v j * l ((b (Pi.basisFun ℂ ι i)).comp (a (Pi.basisFun ℂ ι j))))) =
      l ((b u).comp (a v)) := by
  let w := Pi.basisFun ℂ ι
  have he (z : ι → ℂ) : (∑ i, z i • w i) = z := by
    simpa only [w,Pi.basisFun_repr] using w.sum_repr z
  calc
    _ = l (LinearMap.llcomp ℂ V W V (b (∑ i, u i • w i)) (a (∑ j, v j • w j))) := by
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
        Finset.smul_sum,smul_eq_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      exact mul_left_comm _ _ _
    _ = _ := by rw [he,he]; rfl

theorem Jet.crossing (h : Jet x v L) (l : Coordinate V) :
    L (quadratic a b l) = l ((b v).comp (a x) + (b x).comp (a v)) := by
  rw [quadratic,h.sum,map_add,← Infinitesimal.crossing a b l v x,
    ← Infinitesimal.crossing a b l x v,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [h.sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [h.mul,h.mul,h.coord,h.coord,h.const,eval_X,eval_X,map_mul,eval_X,eval_C]
  ring

theorem Jet.pullback (h : Jet x v L) :
    Jet (point ((b x).comp (a x))) (point ((b v).comp (a x) + (b x).comp (a v)))
      (fun p ↦ L (Moment.pullback a b p)) := by
  refine h.substitute (quadratic a b) ?_ (h.crossing a b)
  intro i
  rw [← aeval_eq_eval,quadratic_eval]
  rfl

def linearField (F : Module.End ℂ (ι → ℂ)) : Jacobian.VectorField ι :=
  mkDerivation ℂ (fun i ↦ ∑ j, X j * C (F (Pi.basisFun ℂ ι j) i))

theorem linearField_jet (F : Module.End ℂ (ι → ℂ)) (x : ι → ℂ) :
    Jet x (F x) (fun p ↦ eval x (linearField F p)) := by
  apply jet_eval
  intro i
  rw [linearField,mkDerivation_X,map_sum]
  conv_rhs => rw [← (Pi.basisFun ℂ ι).sum_repr x]
  simp only [map_mul,eval_X,eval_C,map_sum,map_smul,Pi.basisFun_repr,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]

theorem pullback_commutes (F : Module.End ℂ (ι → ℂ)) (q : Module.End ℂ V)
    (h : ∀ x, (b (F x)).comp (a x) + (b x).comp (a (F x)) =
      q * ((b x).comp (a x)) - ((b x).comp (a x)) * q) (p : Poly V) :
    linearField F (pullback a b p) = pullback a b (field q p) := by
  apply MvPolynomial.funext
  intro z
  have hh := (linearField_jet F z).pullback a b
  rw [h] at hh
  have he := pullback_eval a b (field q p) z
  rw [aeval_eq_eval] at he
  exact (congrFun (hh.ext (field_jet q _)) p).trans
    he.symm

end BMSZ.Analysis.SectionTen.Moment.Infinitesimal
