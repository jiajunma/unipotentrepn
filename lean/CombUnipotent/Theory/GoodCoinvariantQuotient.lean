import CombUnipotent.Theory.GoodCoinvariantHowe
import CombUnipotent.Analysis.StarClosureAction

/-! # The actual Hausdorff quotient of the diagonal action -/

noncomputable section

namespace BMSZ.Theory.GoodCoinvariant
open Analysis (CompletedTensor pureTensor)
open UnitaryLift (ShortExact)
open scoped Classical

open Analysis.StarExact
variable {G H : Type} [Group G] [Group H] (F : Action (G × H))

def right (h : H) : F.V →L[ℂ] F.V := ⟨F.act (1,h),F.cont _⟩
def left (g : G) : F.V →L[ℂ] F.V := ⟨F.act (g,1),F.cont _⟩

theorem commute (g : G) (h : H) (v : F.V) :
    left F g (right F h v) = right F h (left F g v) := by
  change (F.act (g,1) * F.act (1,h)) v = (F.act (1,h) * F.act (g,1)) v
  simp only [← map_mul, Prod.mk_mul_mk,one_mul,mul_one]

theorem relations : Analysis.relations (right F) = F.relations := by
  unfold Analysis.relations Action.relations
  congr 2
  ext x
  exact ⟨fun ⟨h,v,e⟩ ↦ ⟨h,v,e.symm⟩, fun ⟨h,v,e⟩ ↦ ⟨h,v,e.symm⟩⟩

def quotient : Action G where
  V := Analysis.StarExact.Full (right F)
  hausdorff := full_t2 _
  act := {
    toFun := fun g ↦ (induced (right F) (left F) (commute F) g).toLinearMap
    map_one' := by
      apply LinearMap.ext
      intro x
      obtain ⟨v,rfl⟩ := (Analysis.relations (right F)).mkQ_surjective x
      change proj (right F) (F.act ((1 : G),(1 : H)) v) = proj (right F) v
      rw [show ((1 : G),(1 : H)) = 1 by rfl,map_one]
      rfl
    map_mul' := by
      intro g k
      apply LinearMap.ext
      intro x
      obtain ⟨v,rfl⟩ := (Analysis.relations (right F)).mkQ_surjective x
      change proj (right F) (F.act (g*k,1) v) = proj (right F) ((F.act (g,1)*F.act (k,1)) v)
      rw [← map_mul]
      simp only [Prod.mk_mul_mk,one_mul] }
  cont g := (induced (right F) (left F) (commute F) g).continuous

theorem canonical : F.Coinvariants (quotient F) := by
  let N := Analysis.relations (right F)
  exact ⟨N.mkQL,N.mkQ_surjective,N.isOpenMap_mkQ,
    N.ker_mkQ.trans (relations F),fun _ _ ↦ rfl⟩

end BMSZ.Theory.GoodCoinvariant
