import CombUnipotent.Analysis.CompactVacuumComponent

/-! # Metaplectic lifts on the determinant-one subgroup -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two

open RootDensity Heisenberg ClassicalSpace OrthogonalSum

variable {G H : Type*} [Group G] [Group H]
  {S T : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {A : Defining S t} {X : Defining T r}

variable {l : ℕ} [TopologicalSpace H] [TopologicalSpace G]
  {B : Oscillator (H × G) l} (D : DualPair A X B)
  {h h' : H} {g g' : G}


namespace Fock
open Matrix

/-- A compact inverse action and its implementer arise from the same
Weyl evolution, up to the two possible signs of the lift. No value
on a vector or line is specified. -/
structure Lift (D : DualPair A X B) (h : H) (g : G) where
  path : Evolution l
  action : ∀ z x, D.basis.e (modes l (path.M 1 *ᵥ z)) x =
    ((X.data.rep g)⁻¹).val (D.basis.e (modes l z) ((A.data.rep h).val x))
  sign : ℂ
  choice : sign = 1 ∨ sign = -1
  implements : ∀ u, path.op 1 u = sign • (B.atPoint (h,g)).op u

variable {D}

theorem Lift.square (L : Lift D h g)
    (hh : h ∈ Kernel.compact A.data.rep) (hg : g ∈ Kernel.compact X.data.rep) :
    B.vacuum (h,g) ^ 2 = LinearMap.det (inverse D.howe (A.data.rep h) (X.data.rep g) hh hg) := by
  have he := L.path.eigenvalue 1 (L.sign * B.vacuum (h,g))
    (by rw [L.implements,(vacuum_line D hh hg).1,smul_smul])
  rw [mul_pow,sq L.sign,mul_self_eq_one_iff.mpr L.choice,one_mul] at he
  exact he.trans (det_coordinates D.basis _ _ hh hg _ L.action)

/-- The two restrictions to individual determinant-one factors suffice.
This is a condition on the metaplectic realization. -/
structure Weyl (D : DualPair A X B) : Prop where
  first : ∀ h ∈ Kernel.compact A.data.rep, full (A.data.rep h) = 1 → Nonempty (Lift D h 1)
  last : ∀ g ∈ Kernel.compact X.data.rep, full (X.data.rep g) = 1 → Nonempty (Lift D 1 g)

namespace Weyl
theorem left_even (W : Weyl D) (hh : h ∈ Kernel.compact A.data.rep)
    (he : full (A.data.rep h) = 1) :
    B.vacuum (h,1) ^ 2 = squareValue D.howe (A.data.rep h) 1 hh X.space.compactGroup.one_mem := by
  obtain ⟨L⟩ := W.first h hh he
  have e (b : X.space.realGroup) (hb : b.val ∈ X.space.compactGroup)
      (hf : full b = 1) : LinearMap.det (inverse D.howe (A.data.rep h) b hh hb) =
        squareValue D.howe (A.data.rep h) b hh hb := by
    unfold squareValue
    rw [he,hf,one_pow,one_pow,mul_one,mul_one]
  have hh' := L.square hh (Kernel.compact _).one_mem
  have h' : ∀ hk : (X.data.rep 1).val ∈ X.space.compactGroup,
      B.vacuum (h,1)^2 = LinearMap.det (inverse D.howe (A.data.rep h) (X.data.rep 1) hh hk) :=
    fun _ ↦ hh'
  rw [map_one] at h'
  exact (h' X.space.compactGroup.one_mem).trans (e 1 _ (full_one _))

theorem right_even (W : Weyl D) (hg : g ∈ Kernel.compact X.data.rep)
    (he : full (X.data.rep g) = 1) :
    B.vacuum (1,g) ^ 2 = squareValue D.howe 1 (X.data.rep g) A.space.compactGroup.one_mem hg := by
  obtain ⟨L⟩ := W.last g hg he
  have e (a : A.space.realGroup) (ha : a.val ∈ A.space.compactGroup)
      (hf : full a = 1) : LinearMap.det (inverse D.howe a (X.data.rep g) ha hg) =
        squareValue D.howe a (X.data.rep g) ha hg := by
    unfold squareValue
    rw [he,hf,one_pow,one_pow,mul_one,mul_one]
  have hg' := L.square (Kernel.compact _).one_mem hg
  have h' : ∀ hk : (A.data.rep 1).val ∈ A.space.compactGroup,
      B.vacuum (1,g)^2 = LinearMap.det (inverse D.howe (A.data.rep 1) (X.data.rep g) hk hg) :=
    fun _ ↦ hg'
  rw [map_one] at h'
  exact (h' A.space.compactGroup.one_mem).trans (e 1 _ (full_one _))

theorem left (W : Weyl D) (p : Standard A) (hh : h ∈ Kernel.compact A.data.rep) :
    B.vacuum (h,1) ^ 2 = squareValue D.howe (A.data.rep h) 1 hh X.space.compactGroup.one_mem := by
  by_cases he : full (A.data.rep h) = 1
  · exact W.left_even hh he
  have hu : ¬unitaryGrade S.kind := fun e ↦ he (full_active _ hh (p.line.phase e))
  have h' := inactive_phase p.matched hu
  apply Eq.trans _ (square_left_inactive D.howe (A.data.rep h) hh h').symm
  exact extend_from_even p _ (vacuum_one B) (left_mult D)
    (fun _ hk he ↦ (W.left_even hk he).trans (square_left_inactive D.howe _ hk h')) hh he

theorem right (W : Weyl D) (q : Standard X) (hg : g ∈ Kernel.compact X.data.rep) :
    B.vacuum (1,g) ^ 2 = squareValue D.howe 1 (X.data.rep g) A.space.compactGroup.one_mem hg := by
  by_cases he : full (X.data.rep g) = 1
  · exact W.right_even hg he
  have hu : ¬unitaryGrade T.kind := fun e ↦ he (full_active _ hg (q.line.phase e))
  have h' := inactive_phase q.matched hu
  apply Eq.trans _ (square_right_inactive D.howe (X.data.rep g) hg h').symm
  exact extend_from_even q _ (vacuum_one B) (right_mult D)
    (fun _ hk he ↦ (W.right_even hk he).trans (square_right_inactive D.howe _ hk h')) hg he

theorem square (W : Weyl D) (p : Standard A) (q : Standard X)
    (hh : h ∈ Kernel.compact A.data.rep) (hg : g ∈ Kernel.compact X.data.rep) :
    B.vacuum (h,g) ^ 2 = squareValue D.howe (A.data.rep h) (X.data.rep g) hh hg := by
  rw [vacuum_product D hh hg,mul_pow,W.left p hh,W.right q hg]
  exact (square_product D.howe (A.data.rep h) (X.data.rep g) hh hg).symm

end Weyl
end Fock
end BMSZ.Analysis.Symplectic.Two
