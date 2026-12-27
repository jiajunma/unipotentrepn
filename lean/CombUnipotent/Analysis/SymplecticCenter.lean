import CombUnipotent.Analysis.SymplecticBlocks

/-! # Commuting block inclusions on covering groups -/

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


namespace CompactLine
variable (a : CompactLine D)

theorem deck_eq (hm : R.kind = .M) {v w : L}
    (h : D.data.rep v = 1) (h' : D.data.rep w = 1)
    (he : a.value v = a.value w) : v = w := by
  have hu := a.mul _ (ker_compact h) _ ((Kernel.compact _).inv_mem (ker_compact h'))
  rw [he,← a.mul _ (ker_compact h') _ ((Kernel.compact _).inv_mem (ker_compact h')),
    mul_inv_cancel,a.one] at hu
  exact mul_inv_eq_one.mp (a.genuine hm _ (by rw [map_mul,map_inv,h,h',inv_one,mul_one]) hu)

include a in
theorem central (hm : R.kind = .M) {z : L} (hz : D.data.rep z = 1) (v : L) :
    Commute z v := by
  by_cases he : z = 1
  · rw [he]; exact Commute.one_left _
  have hk : D.data.rep (v*z*v⁻¹) = 1 := by rw [map_mul,map_mul,map_inv,hz,mul_one,mul_inv_cancel]
  have hn : v*z*v⁻¹ ≠ 1 := by
    intro e
    apply he
    have e' := mul_inv_eq_one.mp e
    exact mul_left_cancel (e'.trans (mul_one v).symm)
  have hu := a.deck_eq hm hk hz ((a.deck hm hk hn).trans (a.deck hm hz he).symm)
  exact (mul_inv_eq_iff_eq_mul.mp hu).symm

include a in
theorem involution (hm : R.kind = .M) {z : L} (hz : D.data.rep z = 1) :
    z * z = 1 := by
  apply a.genuine hm _ (by rw [map_mul,hz,one_mul])
  rw [a.mul _ (ker_compact hz) _ (ker_compact hz),← sq,
    a.square hm _ (ker_compact hz),gradeDet_kernel hz]

include a in
theorem commute_sq (hm : R.kind = .M) {v w : L} (hw : Commute (D.data.rep v) (D.data.rep w)) :
    Commute (v*v) w := by
  let z := (v*w) * (w*v)⁻¹
  have hz : D.data.rep z = 1 := by
    unfold z
    rw [map_mul,map_mul,map_inv,map_mul,hw.eq,mul_inv_cancel]
  have hh : v*w = z * (w*v) := (inv_mul_cancel_right _ _).symm
  show v * v * w = w * (v*v)
  calc
    _ = v * (z * (w*v)) := by rw [mul_assoc,← hh]
    _ = z * (v * w) * v := by simp only [← mul_assoc,(a.central hm hz v).eq.symm]
    _ = w * (v*v) := by rw [hh,← mul_assoc z, a.involution hm hz,one_mul,mul_assoc]

end CompactLine

namespace Blocks
variable (P : Blocks X Z D j ι)
include P

theorem proj_commute (g : G) (y : Y) :
    Commute (D.data.rep (j g)) (D.data.rep (ι y)) := by
  have hx := P.diagonal g 1
  have hy := P.diagonal 1 y
  rw [map_one,mul_one,map_one] at hx
  rw [map_one,one_mul,map_one] at hy
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  change (D.data.rep (j g)).val ((D.data.rep (ι y)).val v) =
    (D.data.rep (ι y)).val ((D.data.rep (j g)).val v)
  apply P.space.e.injective
  rw [hx,hy,hy,hx]
  rfl

theorem commute (a : CompactLine D) (b : CompactLine X)
    (e : ActualExtension.Ambient T U R)
    (hlinear : R.kind ≠ .M → Function.Injective D.data.rep) (g : G) (y : Y) :
    Commute (j g) (ι y) := by
  by_cases hm : R.kind = .M
  swap
  · apply hlinear hm
    rw [map_mul,map_mul,(P.proj_commute g y).eq]
  have ht : T.kind = .M := by
    rcases e.kinds with h|h
    · have ho := h.1
      simp [ActualExtension.orth,hm] at ho
    exact h.1.symm.trans hm
  have hc (k : G) (hk : k ∈ Kernel.compact X.data.rep) : Commute (j k) (ι y) := by
    obtain ⟨z,u,hz,_,rfl⟩ := b.square_deck (Or.inr (Or.inl ht)) P.src hk
    have he : D.data.rep (j z) = 1 := by simpa using P.ker hz (map_one Z.data.rep)
    rw [map_mul,map_mul]
    exact (a.central hm he _).mul_left (a.commute_sq hm (P.proj_commute u y))
  obtain ⟨k,r,hk,hg,_,_,hd,_⟩ := X.space.polar_decomposition (X.data.rep g)
  obtain ⟨D'⟩ := hd 1
  obtain ⟨u,hu⟩ := P.src (D'.power (1/2))
  have hx : g * (u*u)⁻¹ ∈ Kernel.compact X.data.rep := by
    change (X.data.rep _).val ∈ X.space.compactGroup
    rw [map_mul,map_inv,map_mul,hu,D'.power_square,hg,mul_inv_cancel_right]
    exact hk
  have hf : Commute (j (g * (u*u)⁻¹) * (j u * j u)) (ι y) :=
    (hc _ hx).mul_left (a.commute_sq hm (P.proj_commute u y))
  rwa [← map_mul,← map_mul,inv_mul_cancel_right] at hf

end Blocks


end Two
end BMSZ.Analysis.Symplectic
