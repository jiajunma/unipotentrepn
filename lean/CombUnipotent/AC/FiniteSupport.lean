import CombUnipotent.AC.GrowthInputs
import CombUnipotent.Annihilator.NormalImages

/-! # The actual symbol support in basis coordinates -/

noncomputable section
namespace BMSZ.AC.Growth
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical
open BMSZ.Theory.MixedBound Symbols Fock

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X : Type} [AddCommGroup X] [Module ℂ X] {M : HC s X} {F : Layers V X}

variable [FiniteDimensional ℂ V]

open MvPolynomial

variable {r : ℕ} (b : Basis (Fin r) ℂ Q.p)
    (l : Fin r → Coordinate V) (hl : ∀ i, (l i).comp Q.p.subtype = b.coord i)

def equations (F : Layers V X) (l : Fin r → Coordinate V) : Ideal (MvPolynomial (Fin r) ℂ) :=
  Ideal.comap (rename l).toRingHom (Module.annihilator (Poly V) F.Gr)

def expansion (u : Coordinate V) : MvPolynomial (Fin r) ℂ :=
  ∑ i, C (u (b i).val) * MvPolynomial.X i

include hl in
theorem expands (ha : ∀ u, F.act u = M.D (HC.direction Q u))
    (u : Coordinate V) (x : F.Gr) :
    (MvPolynomial.X u : Poly V) • x = rename l (expansion b u) • x := by
  simp only [expansion,map_sum,map_mul,rename_X,rename_C]
  apply expand_symbol (r := fun i ↦ u (b i).val) (l := l)
  rw [ha,direction_sum b l hl]
  simp only [ha,map_sum,map_smul]

include hl in
theorem support_equations (ha : ∀ u, F.act u = M.D (HC.direction Q u)) (z : Fin r → ℂ) :
    z ∈ zeroLocus ℂ (equations F l) ↔
    (b.equivFun.symm z).val ∈ Symbols.support Q F.Gr := by
  let w := b.equivFun.symm z
  have hv (u : Coordinate V) : aeval z (expansion b u) = u w.val := by
    simp only [w,expansion,b.equivFun_symm_apply,map_sum,map_mul,aeval_C,aeval_X,
      Submodule.coe_sum,Submodule.coe_smul_of_tower,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  constructor
  · intro hz
    refine ⟨w.prop,fun p hp ↦ ?_⟩
    have he : aeval z (aeval (expansion b) p) = ev w.val p := by
      rw [comp_aeval_apply,show (fun i ↦ aeval z (expansion b i)) = fun i ↦
        i w.val from _root_.funext hv]
      rfl
    rw [← he]
    apply mem_zeroLocus_iff.mp hz
    change rename l (aeval (expansion b) p) ∈ Module.annihilator (Poly V) F.Gr
    rw [rename_eq_aeval,comp_aeval_apply]
    refine Module.mem_annihilator.mpr fun x ↦ ?_
    have hr := expands b l hl ha
    rw [rename_eq_aeval] at hr
    rw [← substitute _ hr]
    exact Module.mem_annihilator.mp hp x
  · intro hw
    apply mem_zeroLocus_iff.mpr
    intro p hp
    have he := hw.2 _ (show rename l p ∈ Module.annihilator (Poly V) F.Gr from hp)
    change eval (fun u : Coordinate V ↦ u w.val) (rename l p) = 0 at he
    have ht : (fun u : Coordinate V ↦ u w.val) ∘ l = z := by
      funext i
      change ((l i).comp Q.p.subtype) w = _
      rw [hl,b.coord_equivFun_symm]
    rw [eval_rename,ht] at he
    exact he

include hl in
theorem restricted (ha : ∀ u, F.act u = M.D (HC.direction Q u)) :
    AV.NormalImages.Restricted (equations F l)
      (AV.DualSpace.dim (tracePoint Q '' Symbols.support Q F.Gr)) := by
  intro e
  let S := tracePoint Q '' Symbols.support Q F.Gr
  let d := AV.DualSpace.dim S
  let a : Fin (d+1) → matrixLie Q := fun j ↦ HC.direction Q (l (e j))
  have hn : ¬ AV.DualSpace.Dense S a :=
    fun h ↦ Nat.not_succ_le_self d ((AV.DualSpace.dim_spec _).1 _ _ h)
  unfold AV.DualSpace.Dense at hn
  push Not at hn
  obtain ⟨p,hp,he⟩ := hn
  refine ⟨p,he,fun z hz ↦ ?_⟩
  let w := b.equivFun.symm z
  have hw := (support_equations b l hl ha z).mp hz
  have h : tracePoint Q w.val ∘ a = z ∘ e := by
    funext j
    change LinearMap.trace ℂ V (w.val * (a j).val) = z (e j)
    rw [LinearMap.trace_mul_comm]
    refine (trace_direction Q (l (e j)) w.prop).trans ?_
    change ((l (e j)).comp Q.p.subtype) w = _
    rw [hl,b.coord_equivFun_symm]
  rw [← h]
  exact hp _ ⟨_,hw,rfl⟩

end BMSZ.AC.Growth
