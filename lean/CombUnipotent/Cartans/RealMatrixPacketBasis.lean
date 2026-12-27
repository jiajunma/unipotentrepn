import CombUnipotent.Cartans.RealMatrixPacketCount

/-! # The character identity from a basis with the prescribed returns -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  (T : OrbitTable G) (ρ : Representation ℂ G V)

/-- The basis is allowed to be transported through a module isomorphism.
The normalization of a moved vector is unrestricted. -/
def MonomialBasis : Prop :=
  ∃ b : Basis T.Space ℂ V, ∀ (g : G) (x : T.Space), ∃ c : ℂ,
    ρ g (b x) = c • b (PointsOf.move T.fullRow (T.incl g) x) ∧
    ∀ a : T.stab x.1, (T.row x.1).line.Returns x.2 (T.incl g) a → c = T.sign x.1 a

theorem diagonal_weight (b : Basis T.Space ℂ V) (g : G) (x : T.Space)
    (h : ∃ c : ℂ, ρ g (b x) = c • b (PointsOf.move T.fullRow (T.incl g) x) ∧
      ∀ a : T.stab x.1, (T.row x.1).line.Returns x.2 (T.incl g) a → c = T.sign x.1 a) :
    b.repr (ρ g (b x)) x = (T.row x.1).line.weight x.2 (T.incl g) := by
  obtain ⟨c,hc,hr⟩ := h
  rw [hc,map_smul,Basis.repr_self,smul_apply,smul_eq_mul,Finsupp.single_apply]
  by_cases hf : (T.row x.1).line.move (T.incl g) x.2 = x.2
  · have hp : x = PointsOf.move T.fullRow (T.incl g) x := congrArg (Sigma.mk x.1) hf.symm
    obtain ⟨a,ha⟩ := ((T.row x.1).line.fixed _ _).mp hf
    rw [ite_eq_left hp,mul_one,hr _ ha,Line.weight_fixed _ ha]
    rfl
  · have hp : x ≠ PointsOf.move T.fullRow (T.incl g) x :=
      fun he ↦ hf (eq_of_heq (Sigma.mk.inj he.symm).2)
    rw [ite_eq_right hp,mul_zero,Line.weight_moved _ hf]

theorem standard_of_basis (h : T.MonomialBasis ρ) : T.Standard ρ := by
  obtain ⟨b,hb⟩ := h
  intro g
  let _ : ∀ c : T.C, Fintype (T.fullRow c).line.Points := fun _ ↦ Fintype.ofFinite _
  change LinearMap.trace ℂ V (ρ g) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ b,Matrix.trace,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro c _
  rw [← T.row_trace]
  change _ = (T.fullRow c).line.induced.character (T.incl g)
  refine Eq.trans ?_ ((T.fullRow c).line.fixed_formula (T.incl g)).symm
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  exact T.diagonal_weight ρ b g ⟨c,x⟩ (hb g _)

end BMSZ.Counting.Cartans.OrbitTable
