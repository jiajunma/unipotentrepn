import CombUnipotent.Analysis.PositiveClassicalSum

/-! # Compact central extensions attached to continuous unitary multipliers -/

noncomputable section
namespace BMSZ.Analysis.Positive
open ClassicalRoots MeasureTheory

structure Multiplier (G : Type*) [Group G] [TopologicalSpace G] (T : Type)
    [CommGroup T] [TopologicalSpace T] where
  value : G → G → T
  left : ∀ g, value 1 g = 1
  right : ∀ g, value g 1 = 1
  assoc : ∀ g h k, value g h * value (g*h) k = value h k * value g (h*k)
  cont : Continuous (fun p : G × G ↦ value p.1 p.2)

namespace Multiplier
variable {G : Type*} [Group G] [TopologicalSpace G]
    {T U : Type} [CommGroup T] [TopologicalSpace T] [CommGroup U] [TopologicalSpace U]
    (c : Multiplier G T)

def prod (d : Multiplier G U) : Multiplier G (T × U) where
  value g h := (c.value g h,d.value g h)
  left g := Prod.ext (c.left g) (d.left g)
  right g := Prod.ext (c.right g) (d.right g)
  assoc g h k := Prod.ext (c.assoc g h k) (d.assoc g h k)
  cont := c.cont.prodMk d.cont

/-- The product topology and the twisted product law. -/
def Total (_ : Multiplier G T) := G × T

instance : TopologicalSpace c.Total := inferInstanceAs (TopologicalSpace (G × T))
instance [T2Space G] [T2Space T] : T2Space c.Total := inferInstanceAs (T2Space (G × T))
instance [SecondCountableTopology G] [SecondCountableTopology T] :
    SecondCountableTopology c.Total := inferInstanceAs (SecondCountableTopology (G × T))
instance : MeasurableSpace c.Total := borel _
instance : BorelSpace c.Total := ⟨rfl⟩

def base (a : c.Total) := Prod.fst (show G × T from a)
def phase (a : c.Total) := Prod.snd (show G × T from a)

theorem base_cont : Continuous c.base := continuous_fst
theorem phase_cont : Continuous c.phase := continuous_snd

instance : Group c.Total where
  one := ((1,1) : G × T)
  mul x y := ((c.base x * c.base y,c.phase x * c.phase y * c.value (c.base x) (c.base y)) : G × T)
  inv x := (((c.base x)⁻¹,(c.phase x)⁻¹ * (c.value (c.base x)⁻¹ (c.base x))⁻¹) : G × T)
  mul_assoc x y z := by
    apply Prod.ext
    · exact mul_assoc (c.base x) (c.base y) (c.base z)
    · change (c.phase x * c.phase y * c.value (c.base x) (c.base y)) * c.phase z *
        c.value (c.base x * c.base y) (c.base z) = c.phase x *
        (c.phase y * c.phase z * c.value (c.base y) (c.base z)) *
        c.value (c.base x) (c.base y * c.base z)
      rw [mul_right_comm (c.phase x * c.phase y),mul_assoc _ (c.value _ _),c.assoc]
      simp only [mul_assoc]
  one_mul x := by
    exact Prod.ext (one_mul (c.base x))
      (show 1 * c.phase x * c.value 1 (c.base x) = _ by rw [one_mul,c.left,mul_one]; rfl)
  mul_one x := by
    exact Prod.ext (mul_one (c.base x))
      (show c.phase x * 1 * c.value (c.base x) 1 = _ by rw [mul_one,c.right,mul_one]; rfl)
  inv_mul_cancel x := by
    refine Prod.ext (inv_mul_cancel (c.base x)) ?_
    change ((c.phase x)⁻¹ * (c.value (c.base x)⁻¹ (c.base x))⁻¹) * c.phase x *
      c.value (c.base x)⁻¹ (c.base x) = 1
    rw [mul_right_comm (c.phase x)⁻¹,inv_mul_cancel,one_mul,inv_mul_cancel]

theorem phase_mul (x y : c.Total) :
    c.phase (x*y) = c.phase x * c.phase y * c.value (c.base x) (c.base y) := rfl

instance [IsTopologicalGroup G] [IsTopologicalGroup T] : IsTopologicalGroup c.Total where
  continuous_mul := by
    have p := c.base_cont.comp (continuous_fst (Y := c.Total))
    have q := c.base_cont.comp (continuous_snd (X := c.Total))
    exact (p.mul q).prodMk (((c.phase_cont.comp continuous_fst).mul
      (c.phase_cont.comp continuous_snd)).mul (c.cont.comp (p.prodMk q)))
  continuous_inv := c.base_cont.inv.prodMk (c.phase_cont.inv.mul
    (c.cont.comp (c.base_cont.inv.prodMk c.base_cont)).inv)

def cover [CompactSpace T] : Cover c.Total G where
  proj := ⟨⟨c.base,rfl⟩,fun _ _ ↦ rfl⟩
  cont := c.base_cont
  onto g := ⟨((g,1) : G × T),rfl⟩
  openMap := isOpenMap_fst
  compact := by
    have he : {z : G × T | z.1 = 1} = ({1} : Set G) ×ˢ (Set.univ : Set T) := by ext; simp
    change IsCompact {z : G × T | z.1 = 1}
    rw [he]
    exact isCompact_singleton.prod isCompact_univ

end Multiplier
end BMSZ.Analysis.Positive
