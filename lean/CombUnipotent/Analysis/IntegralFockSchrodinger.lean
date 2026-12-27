import CombUnipotent.Analysis.IntegralFockCanonical
import CombUnipotent.Analysis.IntegralFockVacuum

/-! # The algebraic Fock space inside the Schwartz representation -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
open Module Finset Symplectic Heisenberg Real
open scoped Classical InnerProductSpace
open Complex (I)

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}

theorem momentum_axis (F : Adapted C l) (v : Coord l) :
    op F (F.vec (Symplectic.join 0 v)) = (momentum v).toLinearMap := by
  rw [op_vec]
  change (generator 0 v).toLinearMap = _
  ext u x
  change position 0 u x + momentum v u x = _
  rw [position_apply,map_zero,mul_zero,zero_add]
  rfl

theorem covariance (F : Adapted C l) (g : C.realGroup) (T : Implementer l)
    (h : ∀ x s, T.sym (Symplectic.point x s) = Symplectic.point (F.act g x) s)
    (w : E) :
    T.op.toLinearEquiv.toLinearMap * op F w =
    op F (g.val w) * T.op.toLinearEquiv.toLinearMap := by
  have he (x : Phase l) :
      T.op.toLinearEquiv.toLinearMap * op F (F.vec x) =
      op F (g.val (F.vec x)) * T.op.toLinearEquiv.toLinearMap := by
    rw [← F.act_vec,op_vec,op_vec]
    let a := Symplectic.point x 0
    let b := Symplectic.point (F.act g x) 0
    have hb (t) : T.sym (rayPoint a.q a.p t) = rayPoint b.q b.p t := by
      change T.sym (Symplectic.point (t • x) 0) = _
      rw [h,map_smul]
      rfl
    apply LinearMap.ext
    intro u
    exact (T.derived (rayPoint b.q b.p) (generator b.q b.p) hb u (rayPoint_deriv _ _ _)).symm
  obtain ⟨x,y,rfl⟩ := split_vec F w
  simp only [map_add,map_smul,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,he]

variable {ι V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {hd : P.IsHoweDual Q}
  {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  (F : Adapted (P.howeSpace Q hd) l) (R : Fock.Oscillator P Q β)

/-- The Schwartz topology is used in the density assertion. -/
theorem embedding (hi : LinearMap.ker β = ⊥) (ho : LinearMap.range β = P.polarization Q) :
    ∃ φ : Pol ι →ₗ[ℂ] Model l, Function.Injective φ ∧ DenseRange φ ∧
      φ 1 = Vacuum.vector l ∧ ∀ w p, φ (R.op w p) = op F w (φ p) := by
  obtain ⟨φ,h1,hφ⟩ := R.realize hd hi (op F) (ccr F rfl) (Vacuum.vector l)
    (fun z ↦ kills F ((P.mem_polarization_iff_eigen Q _).mp
      (ho ▸ LinearMap.mem_range_self β z))) ho
  refine ⟨φ,Oscillator.realize_injective hφ (h1 ▸ vector_nonzero l),?_,h1,hφ⟩
  refine Packets.dense_range φ ⟨1,h1⟩ fun v p ↦
    ⟨R.op (F.vec (Symplectic.join 0 v)) p,?_⟩
  rw [hφ,momentum_axis]
  rfl

end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
