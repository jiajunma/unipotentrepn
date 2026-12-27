import CombUnipotent.Analysis.QuaternionFourUnique

/-! # Weyl normalization on the doubled axis -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QFour
open QMat (Ostar Column)

def exchangeOp : Space →L[ℝ] Space :=
  (ContinuousLinearEquiv.prodComm ℝ Column Column).toContinuousLinearMap

def exchange : K := by
  refine ⟨⟨(exchangeOp,exchangeOp),⟨fun _ ↦ rfl,fun _ ↦ rfl,?_,fun _ _ ↦ rfl⟩⟩,?_⟩
  · intro x y
    change dot x.swap (J y.swap) = dot x (J y)
    exact add_comm _ _
  · intro x y
    change dot x.swap y.swap = dot x y
    exact add_comm _ _

theorem act_exchange (x : Space) : act exchange.val x = x.swap := rfl

theorem exchange_block (x y : Ostar) :
    exchange.val * block (x,y) * exchange.val = block (y,x) := by
  apply act_ext
  intro z
  rw [act_mul,act_mul,act_exchange,act_block,act_exchange,act_block]
  rfl

theorem coord_exchange (x y : Ostar) : coord (block (x,y)) = coord (block (y,x)) := by
  rw [← exchange_block,coord_compact]

theorem coord_second (g : Ostar) : coord (block (1,g)) = pad 1 (QMat.orthCoord.coord g) := by
  rw [coord_exchange,coord_block]

theorem coord_pair (x y : Ostar) :
    coord (block (x,y)) = ![max (QMat.orth.radial x) (QMat.orth.radial y),
      min (QMat.orth.radial x) (QMat.orth.radial y)] := by
  rcases le_total (QMat.orth.radial x) (QMat.orth.radial y) with h|h
  · rw [max_eq_right h,min_eq_left h,coord_exchange]
    exact (block_double _ _).coord_eq ⟨h,QMat.orth.radial_nonneg _⟩
  · rw [max_eq_left h,min_eq_right h]
    exact (block_double _ _).coord_eq ⟨h,QMat.orth.radial_nonneg _⟩

theorem axis_abs (t : ℝ) : QMat.orth.radial (QMat.orth.a t) = |t| := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h,QMat.orth.radial_a h]
  let k : QMat.K .orthogonal := ⟨QMat.weyl _,QMat.weyl_unitary _⟩
  have he : k.val * QMat.orth.a t = QMat.orth.a (-t) * k.val := QMat.commute _ _
  rw [abs_of_nonpos h,← QMat.orth.radial_left k,he,QMat.orth.radial_right,
    QMat.orth.radial_a (neg_nonneg.mpr h)]

theorem coord_axis (t : Coord 2) :
    coord (a t) = ![max |t 0| |t 1|,min |t 0| |t 1|] := by
  rw [a,coord_pair,axis_abs,axis_abs]

theorem coord_idem (g : G) : coord (a (coord g)) = coord g := coord_a (sorted g)

theorem radial_sq (t : Coord 2) :
    ∑ i, (coord (a t) i)^2 = ∑ i, t i ^ 2 := by
  rw [coord_axis,Fin.sum_univ_two,Fin.sum_univ_two]
  rcases le_total |t 0| |t 1| with h|h
  · rw [max_eq_right h,min_eq_left h]
    change |t 1| ^ 2 + |t 0| ^ 2 = _
    rw [sq_abs,sq_abs,add_comm]
  · rw [max_eq_left h,min_eq_right h]
    change |t 0| ^ 2 + |t 1| ^ 2 = _
    rw [sq_abs,sq_abs]

end BMSZ.Analysis.Principal.Model.QFour
