import CombUnipotent.Analysis.ThetaEnergy

/-! # Compact positivity for the two independently scaled tensor factors -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra

open Module LinearMap OpenCell.Compact MeasureTheory BMSZ.ClassicalSpace

variable {I K V X : Type} [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] (s : K →* Module.End ℂ V) (r : K →* Module.End ℂ X)

def homAction : K →* Module.End ℂ (V →ₗ[ℂ] X) where
  toFun k := homEnd (s k⁻¹) (r k)
  map_one' := by rw [inv_one,map_one,map_one]; rfl
  map_mul' x y := by rw [mul_inv_rev,map_mul,map_mul,homEnd_mul]

theorem homAction_apply (g : K) (f : V →ₗ[ℂ] X) (v : V) :
    homAction s r g f v = r g (f (s g⁻¹ v)) := rfl

variable {s r} [FiniteDimensional ℂ V]

theorem expand_hom (L : Dual ℂ (V →ₗ[ℂ] X)) :
    ∃ M : Fin (finrank ℂ V) → Dual ℂ X, ∀ f : V →ₗ[ℂ] X,
      L f = ∑ i, M i (f (finBasis ℂ V i)) := by
  let e := finBasis ℂ V
  let t (i) : X →ₗ[ℂ] (V →ₗ[ℂ] X) := {
    toFun x := (e.coord i).smulRight x
    map_add' x y := by ext; simp [smul_add]
    map_smul' c x := by ext v; exact smul_comm ((e.coord i) v) c x }
  refine ⟨fun i ↦ L.comp (t i),fun f ↦ ?_⟩
  simp only [LinearMap.comp_apply,← map_sum]
  congr 1
  ext x
  simp only [t,LinearMap.sum_apply,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smulRight_apply,
    Module.Basis.coord_apply,← map_smul,← map_sum]
  exact congrArg f (e.sum_repr x).symm

theorem expand_apply (A : Module.End ℂ V) (B : Module.End ℂ X)
    (f : V →ₗ[ℂ] X) (v : V) (L : Dual ℂ X) :
    L (homEnd A B f v) =
      ∑ j, (finBasis ℂ V).coord j (A v) * L (B (f (finBasis ℂ V j))) := by
  simpa only [Module.Basis.coord_apply,map_sum,map_smul,smul_eq_mul] using!
    (congrArg (fun w ↦ L (B (f w))) ((finBasis ℂ V).sum_repr (A v))).symm

variable [TopologicalSpace K]

theorem weakContinuous.hom [IsTopologicalGroup K] (hs : weakContinuous s)
    (hr : weakContinuous r) : weakContinuous (homAction s r) := by
  intro f L
  obtain ⟨M,hm⟩ := expand_hom L
  simp only [hm,homAction,MonoidHom.coe_mk,OneHom.coe_mk,expand_apply]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  exact ((hs _ _).comp continuous_inv).mul (hr _ _)

variable {A : Module.End ℂ V} {B : Module.End ℂ X} {p : ℝ → K}

theorem velocity.hom (hp : Direction p) (hs : velocity s p A) (hr : velocity r p B) :
    velocity (homAction s r) p (diagonal A B) := by
  have inv (t : ℝ) : (p t)⁻¹ = p (-t) := by
    rw [inv_eq_iff_mul_eq_one,← hp.add,add_neg_cancel,hp.zero]
  intro f L
  obtain ⟨M,hm⟩ := expand_hom L
  simp only [hm]
  apply HasDerivAt.fun_sum
  intro i _
  let v := finBasis ℂ V i
  let e := finBasis ℂ V
  have hh (t : ℝ) : M i (homAction s r (p t) f v) =
      ∑ j, e.coord j (s (p (-t)) v) * M i (r (p t) (f (e j))) := by
    rw [← show (p t)⁻¹ = _ from inv t]
    exact expand_apply _ _ _ _ _
  have he : M i (diagonal A B f v) =
      ∑ j, (-e.coord j (A v) * M i (r (p 0) (f (e j))) +
        e.coord j (s (p (-0)) v) * M i (B (f (e j)))) := by
    rw [neg_zero,hp.zero,map_one,map_one]
    simp only [diagonal,LinearMap.sub_apply,map_sub,expand_apply,Finset.sum_add_distrib,
      neg_mul,Finset.sum_neg_distrib]
    rw [sub_eq_neg_add]
  change HasDerivAt (fun t ↦ M i (homAction s r (p t) f v)) (M i (diagonal A B f v)) 0
  simp only [hh,he]
  apply HasDerivAt.fun_sum
  intro j _
  have hd := hs.scaled (-1) v (e.coord j)
  simp only [neg_one_mul,Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,
    LinearMap.neg_apply,map_neg] at hd
  exact hd.fun_mul (hr _ _)

variable [Fintype I] {a : I → Module.End ℂ V} {b : I → Module.End ℂ X}

theorem compact_spectrum [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] (dk : Measure K) [IsFiniteMeasure dk]
    [dk.IsMulRightInvariant] [dk.IsOpenPosMeasure] [Nontrivial X]
    {line : I → ℝ → K} (hp : ∀ i, Direction (line i))
    (hs : weakContinuous s) (hr : weakContinuous r)
    (ha : ∀ i, velocity s (line i) (a i)) (hb : ∀ i, velocity r (line i) (b i))
    (hf : ∀ x, FiniteDimensional ℂ (orbit r x))
    (hc : ∀ k, Commute (laplace b) (r k)) : CompactSpectrum a b := by
  refine ⟨compact_eigenvalue hb hf,fun _ ↦ compact_piece hb hf hc,compact_positive dk hr hp hb,?_⟩
  intro u
  let P : I → ℝ → K × K := fun i t ↦ (line i t, line i (u*t))
  have hP (i) : Direction (P i) :=
    ⟨(hp i).cont.prodMk ((hp i).cont.comp (continuous_const.mul continuous_id)),
      by simp [P,(hp i).zero],
      fun x y ↦ by simp only [P,mul_add,(hp i).add]; rfl⟩
  have h₁ : weakContinuous (s.comp (MonoidHom.fst K K)) :=
    fun x L ↦ (hs x L).comp continuous_fst
  have h₂ : weakContinuous (r.comp (MonoidHom.snd K K)) :=
    fun x L ↦ (hr x L).comp continuous_snd
  apply compact_positive (dk.prod dk) (h₁.hom h₂) hP
  intro i
  exact velocity.hom (hP i) (ha i) ((hb i).scaled u)

end BMSZ.Analysis.SectionTen.HarishChandra
