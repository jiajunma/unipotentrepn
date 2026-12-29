import CombUnipotent.LeviExtension.BaseInvariant

/-! # Regularity of the averaged coefficient on both sheets -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular
open MeasureTheory

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

variable {H : Subgroup G} (R : Dual ℂ (H → ℂ))

/-- The mean of the restriction after multiplication by a fixed weight. -/
def weighted (d : H → ℂ) : Dual ℂ (G → ℂ) where
  toFun f := R fun h ↦ d h * f h.val
  map_add' f g := by
    rw [← map_add]
    exact congrArg R (funext fun h ↦ mul_add _ _ _)
  map_smul' c f := by
    rw [RingHom.id_apply,← map_smul]
    apply congrArg R
    funext h
    exact mul_left_comm _ _ _

def averaged (f : G → ℂ) (g : G) := R fun h ↦ f (g * h.val)

variable [FiniteDimensional ℂ V]

theorem average_regular (hs : ClassicalCover s) {f : G → ℂ}
    (hf : f ∈ CoverRing.ring s) : averaged R f ∈ CoverRing.ring s := by
  obtain ⟨p,q,hp,hq,he⟩ := split_sheets hs hf
  let U := weighted R (fun _ ↦ 1)
  let W := weighted R (fun h ↦ s.vacuum h.val)
  have hx : averaged R f = fun g ↦
      U (fun h ↦ p (g*h)) + s.vacuum g * W (fun h ↦ q (g*h)) := by
    funext g
    change R _ = R (fun h ↦ 1 * p (g*h.val)) +
      s.vacuum g • R (fun h ↦ s.vacuum h.val * q (g*h.val))
    rw [← map_smul,← map_add]
    apply congrArg R
    funext h
    rw [he,Pi.add_apply,Pi.smul_apply,one_mul,map_mul,mul_assoc,smul_eq_mul]
  rw [hx]
  exact (CoverRing.ring s).add_mem (matrix_regular (hp.translates.post U))
    ((CoverRing.ring s).mul_mem (CoverRing.coord s (.inr true)).prop
      (matrix_regular (hq.translates.post W)))

theorem regular_left [TopologicalSpace s.realCompact] (hc : CompactCoordinates s)
    (hs : ClassicalCover s) {f : G → ℂ} (hf : f ∈ CoverRing.ring s) (g : G) :
    Continuous fun k : s.realCompact ↦ f (g*k.val) := by
  obtain ⟨p,q,hp,hq,he⟩ := split_sheets hs hf
  simp_rw [he,map_mul]
  exact (on_compact hc (hp.left g)).add
    ((continuous_const.mul hc.vacuum).mul (on_compact hc (hq.left g)))

end BMSZ.Theory.LeviExtension.CompactBase
