import CombUnipotent.Theory.DistributionDifferential

/-! # Opposite Pfaffian eigenvalues separate the conjugate blocks -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen
namespace CharacterSpace
variable {S : Stage} {H : Type} [Group H] {X Y : Action H}
    {j : H →* S.G} {g : S.G} {f : H →* H}

variable {D : LocalData} {Z : CharacterSpace H} {I : Type}
    {P : Central.Parameters D S} {b : Z.Block I}

/-- The central character of the *ordinary* irreducible coordinate
system on the connected group, before any orbit cut. -/
structure PfaffianBlock (P : Central.Parameters D S) (j : H →* S.G) (b : Z.Block I) where
  d : ∀ i, Differential S j (b.π i)
  eval : ∀ i v, (d i).d P.F.w.val v = P.χ P.F.w • v

theorem PfaffianBlock.separate (c : PfaffianBlock P j b) (A : P.Action)
    (nonzero : P.χ P.F.w ≠ 0) (odd : Central.det S g = -1)
    (lift : ∀ r, ∃ a : ℝ → H, ∀ u, j (a u) = S.dirs.curve r u)
    (conjugates : ∀ h, j (f h) = g * j h * g⁻¹) : b.DisjointPull f := by
  rintro i l ⟨m⟩
  let := (b.simple i).1
  obtain ⟨v,hv⟩ := exists_ne (0 : (b.π i).V)
  have he := (c.d i).intertwine (c.d l) (A.adj g) lift conjugates m P.F.w.val v
  rw [c.eval,map_smul,A.pfaffian,odd,neg_one_smul,map_neg] at he
  have neg : P.χ P.F.w • m.f v = -(P.χ P.F.w • m.f v) :=
    he.trans (congrArg Neg.neg (c.eval l (m.f v)))
  have hz : (2 : ℂ) • (P.χ P.F.w • m.f v) = 0 := by
    rw [two_smul,← neg_eq_iff_add_eq_zero]
    exact neg.symm
  have q := (smul_eq_zero.mp hz).resolve_left (by norm_num)
  exact hv (m.top.injective (((smul_eq_zero.mp q).resolve_left nonzero).trans (map_zero m.f).symm))

end CharacterSpace

end BMSZ.Theory
