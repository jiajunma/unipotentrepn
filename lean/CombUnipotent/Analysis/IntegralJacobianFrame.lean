import CombUnipotent.Analysis.IntegralJacobianProbe

/-! # Constructing a polynomial Euler field from pointwise lifts -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Jacobian
open Module LinearMap MvPolynomial

variable {ι : Type*} {I : Ideal (MvPolynomial ι ℂ)} {x : ι → ℂ}

abbrev VectorField (ι : Type*) :=
  Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ)

variable [Fintype ι]

theorem Lifts.frame (h : Lifts I x) :
    ∃ D : ι → VectorField ι, (∀ i, Stable I (D i)) ∧
      ∀ L ∈ ann I x, ∀ j, ∑ i, coords x L i * eval x (D i (X j)) = coords x L j := by
  let T := (ann I x).map (coords x)
  obtain ⟨U,hU⟩ := T.exists_isCompl
  let P := T.subtype.comp (T.projectionOnto U hU)
  let e := Pi.basisFun ℂ ι
  have hs (i : ι) : ∃ D : VectorField ι, Stable I D ∧
      ∀ j, eval x (D (X j)) = P (e i) j := by
    have hmem : P (e i) ∈ T := (T.projectionOnto U hU (e i)).property
    obtain ⟨L,hL,he⟩ := Submodule.mem_map.mp hmem
    obtain ⟨D,hD,hg⟩ := h L hL
    exact ⟨D,hD,fun j ↦ by rw [← he]; exact hg j⟩
  choose D hD hX using hs
  refine ⟨D,hD,?_⟩
  intro L hL j
  have hmem : coords x L ∈ T := Submodule.mem_map.mpr ⟨L,hL,rfl⟩
  have hp : P (coords x L) = coords x L := by
    exact congrArg T.subtype (Submodule.projectionOnto_apply_left hU ⟨_,hmem⟩)
  have hh := congrArg P (e.sum_repr (coords x L))
  rw [map_sum,hp] at hh
  simp only [hX]
  simpa only [e,map_smul,Pi.basisFun_repr,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
    congrFun hh j

theorem expand {D : ι → VectorField ι}
    {L : Module.Dual ℂ (MvPolynomial ι ℂ)} (hL : L ∈ ann I x)
    (h : ∀ j, ∑ i, coords x L i * eval x (D i (X j)) = coords x L j) (f : MvPolynomial ι ℂ) :
    ∑ i, coords x L i * eval x (D i f) = L (offset x f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have hz (i : ι) : D i (C c) = 0 := (D i).map_algebraMap c
    simp [offset,hz]
  | add f g hf hg =>
    rw [show offset x (f+g) = offset x f + offset x g by
          rw [offset,offset,offset,map_add,map_add]; abel,map_add,← hf,← hg]
    simp only [map_add,mul_add,Finset.sum_add_distrib]
  | mul_X f j hf =>
    rw [leibniz hL,← hf,show L (offset x (X j)) = coords x L j from rfl,← h j,
        Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]
    ring

omit [Fintype ι] in
theorem apply_sum {κ : Type*} (s : Finset κ) (F : κ → VectorField ι)
    (f : MvPolynomial ι ℂ) : (∑ i ∈ s, F i) f = ∑ i ∈ s, F i f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi,_root_.add_apply,ih,Finset.sum_insert hi]

theorem Lifts.euler (h : Lifts I x) : ∃ D, Euler I (maxAt x) D := by
  obtain ⟨D,hD,hX⟩ := h.frame
  refine ⟨∑ i, offset x (X i) • D i,?_,?_⟩
  · intro f hf
    apply ann_separate
    intro L hL
    rw [map_sub,apply_sum,map_sum,sub_eq_zero]
    have hh := expand hL (hX L hL) f
    rw [offset_zero hf] at hh
    rw [← hh]
    apply Finset.sum_congr rfl
    intro i _
    rw [_root_.smul_apply,smul_eq_mul,first_order hL (offset_mem x _),mul_comm]
    rfl
  intro f hf
  rw [apply_sum]
  apply Submodule.sum_mem
  intro i _
  rw [_root_.smul_apply,smul_eq_mul]
  exact Ideal.mul_mem_mul (offset_mem x _) ((hD i).radical f hf)

end BMSZ.Analysis.SectionTen.Moment.Jacobian
