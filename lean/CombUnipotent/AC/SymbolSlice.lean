import CombUnipotent.AC.SliceAlgebra
import CombUnipotent.AC.Graded

/-! # Descent of good filtration symbols to the Cartan slice -/

noncomputable section
namespace BMSZ.AC.Symbols
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X : Type} [AddCommGroup X] [Module ℂ X] {M : HC s X} {F : Layers V X}

open MvPolynomial

theorem expand_symbol {ι : Type} [Fintype ι]
    (l : ι → Coordinate V) (u : Coordinate V) (r : ι → ℂ)
    (h : F.act u = ∑ i, r i • F.act (l i)) (x : F.Gr) :
    (MvPolynomial.X u : Poly V) • x =
      (∑ i, C (r i) * MvPolynomial.X (l i) : Poly V) • x := by
  obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective x
  have hz : F.shift u z = ∑ i, r i • F.shift (l i) z := by
    apply Subtype.ext
    funext k
    cases k with
    | zero => simp [Layers.shift]
    | succ k =>
      simp only [Layers.shift,LinearMap.coe_mk,AddHom.coe_mk,Layers.move,Submodule.coe_sum,
        Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply,h,
        LinearMap.sum_apply,LinearMap.smul_apply]
  rw [Finset.sum_smul]
  simp only [mul_smul,← algebraMap_eq,IsScalarTower.algebraMap_smul,Layers.X_smul,
    Layers.symbol_mk,hz,map_sum,map_smul]

theorem substitute (r : Coordinate V → Poly V)
    (hr : ∀ u, ∀ x : F.Gr, (MvPolynomial.X u : Poly V) • x = r u • x)
    (p : Poly V) (x : F.Gr) : p • x = aeval r p • x := by
  induction p using MvPolynomial.induction_on generalizing x with
  | C c => rw [aeval_C,algebraMap_eq]
  | add p q hp hq => rw [map_add,add_smul,add_smul,hp,hq]
  | mul_X p i hp => rw [map_mul,aeval_X,mul_smul,mul_smul,hr,hp]

variable [FiniteDimensional ℂ V]

theorem direction_sum {ι : Type} [Fintype ι] (b : Basis ι ℂ Q.p)
    (l : ι → Coordinate V) (hl : ∀ i, (l i).comp Q.p.subtype = b.coord i)
    (u : Coordinate V) :
    HC.direction Q u = ∑ i, u (b i).val • HC.direction Q (l i) := by
  have h : u.comp Q.p.subtype = ∑ i, u (b i).val • (l i).comp Q.p.subtype := by
    apply LinearMap.ext
    intro x
    have e := congrArg (u.comp Q.p.subtype) (b.sum_repr x)
    simp only [map_sum,map_smul,smul_eq_mul] at e
    simp only [hl,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Basis.coord_apply]
    exact e.symm.trans (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
  apply Subtype.ext
  simp only [HC.direction,traceDirection,h,map_sum,map_smul,Submodule.coe_sum,
    Submodule.coe_smul_of_tower]

/-- A polynomial vanishing on the whole Cartan slice annihilates
every symbol. No power bound or choice of orbit is used. -/
theorem on_slice (ha : ∀ u, F.act u = M.D (HC.direction Q u)) :
    Mixed.OnSlice Q F.Gr := by
  let b := Module.finBasis ℂ Q.p
  choose l hl using fun i ↦ (b.coord i).exists_extend (p := Q.p)
  let r : Coordinate V → Poly V := fun u ↦ ∑ i, C (u (b i).val) * MvPolynomial.X (l i)
  have hr (u : Coordinate V) (x : F.Gr) : (MvPolynomial.X u : Poly V) • x = r u • x := by
    apply expand_symbol (r := fun i ↦ u (b i).val) (l := l)
    rw [ha,direction_sum b l hl]
    simp only [ha,map_sum,map_smul]
  intro p hp
  have hv : aeval r p = 0 := by
    apply MvPolynomial.funext
    intro z
    let w : Q.p := ∑ i, z (l i) • b i
    have he (u : Coordinate V) : eval z (r u) = u w.val := by
      simp only [r,w,map_sum,map_mul,eval_C,eval_X,Submodule.coe_sum,
        Submodule.coe_smul_of_tower,map_smul,smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have evp : eval z (aeval r p) = ev w.val p := by
      change aeval z (aeval r p) = aeval (fun u : Coordinate V ↦ u w.val) p
      have hrz : (fun i ↦ aeval z (r i)) = fun u : Coordinate V ↦ u w.val :=
        _root_.funext he
      rw [comp_aeval_apply,hrz]
    rw [evp,hp _ w.prop,map_zero]
  exact Module.mem_annihilator.mpr fun x ↦ by rw [substitute r hr,hv,zero_smul]

end BMSZ.AC.Symbols
