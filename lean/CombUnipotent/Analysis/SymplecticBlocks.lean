import CombUnipotent.Analysis.SymplecticCompactLine

/-! # The determinant on a sum and its uniquely determined genuine lift -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology

namespace Two
open Heisenberg.TensorIdentification OrthogonalSum

variable {G H L Y : Type*} [Group G] [Group H] [Group L] [Group Y]
  {S T U R : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {u : Y → Coord U.rank} {s : L → Coord R.rank}
  {A : Defining S t} {X : Defining T r} {D : Defining R s} {Z : Defining U u}
  {j : G →* L} {ι : Y →* L}


/-- Block inclusions on the defining spaces and injectivity on the metaplectic
factors. The product homomorphism may have a nontrivial kernel. -/
structure Blocks (X : Defining T r) (Z : Defining U u) (D : Defining R s)
    (j : G →* L) (ι : Y →* L) where
  src : Function.Surjective X.data.rep
  tgt : Function.Surjective Z.data.rep
  space : OrthogonalSum D.space X.space Z.space
  diagonal : ∀ g y, space.Diagonal (D.data.rep (j g * ι y)) (X.data.rep g) (Z.data.rep y)
  genuine : T.kind = .M → Function.Injective j ∧ Function.Injective ι

namespace Blocks
variable (P : Blocks X Z D j ι)

include P
theorem compact {g : G} {y : Y} (hg : g ∈ Kernel.compact X.data.rep)
    (hy : y ∈ Kernel.compact Z.data.rep) :
    j g * ι y ∈ Kernel.compact D.data.rep :=
  diagonal_compact P.space (P.diagonal g y) hg hy

theorem left_compact {g : G} (hg : g ∈ Kernel.compact X.data.rep) :
    j g ∈ Kernel.compact D.data.rep := by
  simpa using P.compact hg (Kernel.compact Z.data.rep).one_mem

theorem right_compact {y : Y} (hy : y ∈ Kernel.compact Z.data.rep) :
    ι y ∈ Kernel.compact D.data.rep := by
  simpa using P.compact (Kernel.compact X.data.rep).one_mem hy

theorem ker {g : G} {y : Y} (hg : X.data.rep g = 1) (hy : Z.data.rep y = 1) :
    D.data.rep (j g * ι y) = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  apply P.space.e.injective
  rw [P.diagonal g y x,hg,hy]
  rfl

theorem det {g : G} {y : Y}
    (hd : X.space.d = -1) (hd' : Z.space.d = -1) (hd₀ : D.space.d = -1)
    (hg : g ∈ Kernel.compact X.data.rep) :
    gradeDet D (j g * ι y) = (gradeDet X g)⁻¹ * gradeDet Z y := by
  unfold gradeDet
  rw [block_det P.space (hd₀.trans hd.symm) (hd₀.trans hd'.symm) (P.diagonal g y),
    opposite_det X.space hd _ hg]

theorem line (b : CompactLine X) (c : CompactLine Z) (a : CompactLine D)
    (ht : unitaryGrade T.kind) (hu : U.kind = T.kind) (hr : R.kind = T.kind)
    {g : G} {y : Y} (hg : g ∈ Kernel.compact X.data.rep)
    (hy : y ∈ Kernel.compact Z.data.rep) :
    a.value (j g * ι y) = (b.value g)⁻¹ * c.value y := by
  have h₁ := b.phase ht
  have h₂ := c.phase (hu.symm ▸ ht)
  have h₃ := a.phase (hr.symm ▸ ht)
  by_cases hm : T.kind = .M
  · obtain ⟨hj,hι⟩ := P.genuine hm
    have left (x : G) (hx : x ∈ Kernel.compact X.data.rep) :
        gradeDet D (j x) = gradeDet X x ^ (-1:ℤ) := by
      simpa [gradeDet_kernel (A := Z) (map_one Z.data.rep)] using
        P.det (y := 1) h₁ h₂ h₃ hx
    have right (v : Y) (_ : v ∈ Kernel.compact Z.data.rep) :
        gradeDet D (ι v) = gradeDet Z v ^ (1:ℤ) := by
      simpa [gradeDet_kernel (A := X) (map_one X.data.rep)] using
        P.det (y := v) h₁ h₂ h₃ (Kernel.compact X.data.rep).one_mem
    rw [a.mul _ (P.left_compact hg) _ (P.right_compact hy)]
    rw [b.lift a hm (hr.trans hm) P.src hj
          (fun _ h ↦ by simpa using P.ker h (map_one Z.data.rep)) (fun _ ↦ P.left_compact)
          _ left (.inr rfl) hg,
        c.lift a (hu.trans hm) (hr.trans hm) P.tgt hι
          (fun _ h ↦ by simpa using P.ker (map_one X.data.rep) h) (fun _ ↦ P.right_compact)
          _ right (.inl rfl) hy,zpow_neg_one,zpow_one]
  · have he : T.kind = .C ∨ T.kind = .Dstar :=
      ht.imp_right (fun h ↦ h.resolve_left hm)
    rw [b.det he _ hg,c.det (by rw [hu]; exact he) _ hy,
      a.det (by rw [hr]; exact he) _ (P.compact hg hy),P.det h₁ h₂ h₃ hg]

end Blocks

end Two
end BMSZ.Analysis.Symplectic
