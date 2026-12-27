import CombUnipotent.Analysis.DefiningCartanProper

/-! # Invariance and the compact zero fiber -/

noncomputable section
namespace BMSZ.ClassicalSpace
open Analysis

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {n : ℕ} {a : C.realGroup}

def PositiveDiagonal.transport (D : PositiveDiagonal a n) (u : C.realGroup) :
    PositiveDiagonal (u * a * u⁻¹) n where
  b := D.b.map u.val
  d := D.d
  pos := D.pos
  eigen i := by
    change u.val (a.val (u.val.symm (u.val (D.b i)))) = (D.d i : ℂ) • u.val (D.b i)
    rw [LinearEquiv.symm_apply_apply, D.eigen, map_smul]

def PositiveDiagonal.inv (D : PositiveDiagonal a n) :
    PositiveDiagonal a⁻¹ n where
  b := D.b
  d i := (D.d i)⁻¹
  pos i := inv_pos.mpr (D.pos i)
  eigen i := by
    change a.val.symm (D.b i) = (((D.d i)⁻¹ : ℝ) : ℂ) • D.b i
    apply a.val.injective
    rw [LinearEquiv.apply_symm_apply, map_smul, D.eigen, smul_smul,
      Complex.ofReal_inv,inv_mul_cancel₀ (by exact_mod_cast (D.pos i).ne'), one_smul]

namespace MatrixModel
variable {G : Type*} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)
  (R : RootDensity.Signature) [FiniteDimensional ℂ V]

theorem coord_compact (hf : R.Fits C) (k k' : M.compact) (g : G) :
    M.coord R hf (k * g * k') = M.coord R hf g := by
  have h (u : M.compact) : C.inverter * M.rep u = M.rep u * C.inverter :=
    Subtype.ext (LinearEquiv.ext ((M.mem_compact u).mp u.property).2)
  have he (u : M.compact) : C.inverter⁻¹ * (M.rep u)⁻¹ = (M.rep u)⁻¹ * C.inverter⁻¹ := by
    rw [← mul_inv_rev, ← mul_inv_rev,h]
  have ha : C.polarGram (M.rep (k * g * k')) =
      (M.rep k')⁻¹ * C.polarGram (M.rep g) * ((M.rep k')⁻¹)⁻¹ := by
    simp only [polarGram, map_mul, mul_inv_rev, inv_inv]
    rw [← mul_assoc C.inverter⁻¹, he, mul_assoc, mul_assoc (M.rep k' : C.realGroup)⁻¹]
    simp only [mul_assoc]
    rw [← mul_assoc C.inverter (M.rep k), h]
    simp only [mul_assoc,inv_mul_cancel_left]
  obtain ⟨a,D,hs,hd⟩ := M.coord_singular R hf g
  obtain ⟨ht,hp⟩ := M.coord_ordered R hf g
  have h' : M.Singular R (k * g * k') (M.coord R hf g) := by
    refine ⟨_,D.transport (M.rep k')⁻¹,?_,hd⟩
    rw [ha, ← hs]
    simp [mul_assoc]
  exact (h'.ordered_eq ht hp hf).symm

theorem coord_inv (hf : R.Fits C) (g : G) :
    M.coord R hf g⁻¹ = M.coord R hf g := by
  obtain ⟨a,D,hs,⟨s⟩⟩ := M.coord_singular R hf g
  obtain ⟨ht,hp⟩ := M.coord_ordered R hf g
  have h' : M.Singular R g⁻¹ (M.coord R hf g) := by
    refine ⟨_,D.inv.transport (M.rep g),?_,⟨s.dual⟩⟩
    have hi := congrArg Inv.inv hs
    rw [mul_inv_rev] at hi
    calc
      _ = M.rep g * (a⁻¹ * a⁻¹) * (M.rep g)⁻¹ := by simp [mul_assoc]
      _ = _ := by rw [hi]; simp [polarGram,mul_assoc]
  exact (h'.ordered_eq ht hp hf).symm

theorem coord_zero (hf : R.Fits C) (g : G) :
    M.coord R hf g = 0 ↔ g ∈ M.compact := by
  have hr : C.polarGram (M.rep g) = 1 ↔ g ∈ M.compact := by
    constructor
    · intro hg
      have he : C.inverter * M.rep g = M.rep g * C.inverter := by
        rw [polarGram,mul_assoc,mul_assoc,inv_mul_eq_one] at hg
        exact inv_mul_eq_iff_eq_mul.mp hg.symm
      exact (M.mem_compact g).mpr ⟨(M.rep g).property,
        fun x ↦ congrArg (fun v : C.realGroup ↦ v.val x) he⟩
    · intro hg
      simpa using polarGram_of_compact (b := 1) ((M.mem_compact g).mp hg) (by simp)
  rw [← hr]
  obtain ⟨a,D,ha,⟨s⟩⟩ := M.coord_singular R hf g
  constructor
  · intro ht
    have hd (i) : D.d i = 1 := by
      rw [s.value]
      rcases s.enum i with ⟨i,j,b⟩|i <;> simp [ht,Weights.axis,Weights.pm]
    have he : a = 1 := by
      apply Subtype.ext
      apply LinearEquiv.toLinearMap_injective
      apply D.b.ext
      intro i
      change a.val (D.b i) = D.b i
      rw [D.eigen,hd,Complex.ofReal_one,one_smul]
    rw [← ha,he,one_mul]
  · intro hg
    let E : PositiveDiagonal (1 : C.realGroup) (Module.finrank ℂ V) :=
      ⟨C.polarBasis,fun _ ↦ 1,fun _ ↦ one_pos,fun i ↦ by simp⟩
    have hs : M.Singular R g 0 := by
      refine ⟨_,E,by rw [hg,one_mul],⟨s.enum,fun i ↦ ?_⟩⟩
      rcases s.enum i with ⟨i,j,b⟩|i <;> simp [E,Weights.axis,Weights.pm]
    exact (hs.ordered_eq (fun _ _ _ ↦ le_rfl) (fun _ ↦ le_rfl) hf).symm

theorem Native.compact {M : C.MatrixModel G} (h : M.Native) (hf : R.Fits C) :
    IsCompact (M.compact : Set G) := by
  have he : (M.compact : Set G) = (M.coord R hf) ⁻¹' {0} := by
    ext g
    exact (M.coord_zero R hf g).symm
  rw [he]
  exact (h.proper_coord R hf).isCompact_preimage isCompact_singleton

end MatrixModel
end BMSZ.ClassicalSpace
