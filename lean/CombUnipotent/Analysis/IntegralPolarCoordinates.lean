import CombUnipotent.Analysis.IntegralPolarTransfer

/-! # Polynomial representatives for transport of redundant linear coordinates -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Regular
open Module MvPolynomial
open scoped Classical TensorProduct

variable {ι M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P]

open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit

variable {V G : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {k : (ι → ℂ) → G} {z : ι → ℂ} {Z : Set (ι → ℂ)}

def symbols (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    Coordinate V →ₗ[ℂ] Poly V :=
  (Module.finBasis ℂ (Coordinate V)).constr ℂ
    (fun i ↦ X (Module.finBasis ℂ (Coordinate V) i))

theorem symbol_eval (Y : Module.End ℂ V) (l : Coordinate V) : ev Y (symbols V l) = l Y := by
  let B := Module.finBasis ℂ (Coordinate V)
  conv => lhs; rw [← B.sum_repr l]
  rw [map_sum,map_sum]
  conv_rhs => rw [← B.sum_repr l]
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,← Jacobian.Cmul,map_mul,LinearMap.smul_apply,smul_eq_mul]
  have hh : symbols V (B i) = X (B i) := B.constr_basis ℂ _ _
  rw [hh]
  simp [ev]

theorem inv_rep (s : Cover G Q) (g : G) :
    (s.rep g⁻¹).toLinearMap = Q.bilAdjoint Q (s.rep g).toLinearMap := by
  apply Q.bilAdjoint_unique
  intro x y
  obtain ⟨w,rfl⟩ := (s.rep g).surjective y
  rw [map_inv]
  change Q.B (s.rep g x) (s.rep g w) = Q.B x ((s.rep g).symm (s.rep g w))
  rw [(s.compact g).1,LinearEquiv.symm_apply_apply]

theorem Local.inverse (hk : Local Z z (fun x ↦ (s.rep (k x)).toLinearMap)) :
    Local Z z (fun x ↦ (s.rep (k x)⁻¹).toLinearMap) := by
  simp only [inv_rep]
  exact hk.post _

theorem Local.coordinate (hk : Local Z z (fun x ↦ (s.rep (k x)).toLinearMap))
    (l : Coordinate V) : Local Z z (fun x ↦ conjugate (s.rep (k x)⁻¹) l) := by
  let B : Module.End ℂ V →ₗ[ℂ] Module.End ℂ V →ₗ[ℂ] Coordinate V :=
    LinearMap.mk₂ ℂ (fun r u ↦
      l.comp ((LinearMap.llcomp ℂ V V V r).comp ((LinearMap.llcomp ℂ V V V).flip u)))
      (by intro r q u; ext; simp [LinearMap.add_comp])
      (by intro c r u; ext; simp [LinearMap.smul_comp])
      (by intro r u v; ext; simp [LinearMap.comp_add])
      (by intro c r u; ext; simp [LinearMap.comp_smul])
  have he (x) : conjugate (s.rep (k x)⁻¹) l =
      B (s.rep (k x)⁻¹).toLinearMap (s.rep (k x)).toLinearMap := by
    rw [map_inv]
    rfl
  simp only [he]
  exact pair B hk.inverse hk

theorem Local.changePolynomial (hk : Local Z z (fun x ↦ (s.rep (k x)).toLinearMap))
    (p : Poly V) : ∃ F : (ι → ℂ) → Poly V, Local Z z F ∧
      ∀ x Y, ev Y (F x) = ev ((s.rep (k x)⁻¹).conj Y) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨_,(Expression.constant (C c)).local,fun _ _ ↦ by simp [ev]⟩
  | add p q hp hq =>
    obtain ⟨f,hf,he⟩ := hp
    obtain ⟨g,hg,hh⟩ := hq
    exact ⟨_,hf.add hg,fun x Y ↦ by simp only [map_add,he,hh]⟩
  | mul_X p l hp =>
    obtain ⟨f,hf,he⟩ := hp
    refine ⟨_,pair (LinearMap.mul ℂ (Poly V)) hf ((hk.coordinate l).post (symbols V)),?_⟩
    intro x Y
    change ev Y (f x * symbols V _) = _
    rw [map_mul,map_mul,he,symbol_eval]
    simp only [ev,eval_X]
    rfl

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Regular
