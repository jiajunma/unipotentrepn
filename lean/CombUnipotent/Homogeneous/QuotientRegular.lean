import CombUnipotent.Homogeneous.LiftCoordinates
import CombUnipotent.Homogeneous.RegularQuotient
import CombUnipotent.Homogeneous.RestrictionAlgebra

/-! # A local regularity criterion on the quotient itself -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical

variable {K G H : Type*} [Field K] [Group G] [Group H] {U : Subgroup G}
  {B : CoordAlg K G} {C : CoordAlg K (G ⧸ U)} {D : CoordAlg K H}
  {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem lift_symbols {X Y ι : Type*} (s : Y → ι → K) (p : X → Y) :
    liftRing (symbols s) p = symbols (fun x ↦ s (p x)) := by
  refine le_antisymm ?_ (symbols_le (fun i ↦ lift_pull _ _ (symbol_mem s i)))
  rintro _ ⟨a,ha,rfl⟩
  exact restrict_regular s p ha

/-- Coordinates on the space of right cosets. Its coordinate algebra lives on
the cosets themselves. All regularity assertions can be tested on lifts. -/
abbrev QuotientCoords (U : Subgroup G) (C : CoordAlg K (G ⧸ U)) (B : CoordAlg K G) :=
  OrbitAlgebra U (liftRing C (QuotientGroup.mk : G → G ⧸ U)) B

theorem coset_regular [CharZero K] [IsAlgClosed K] (q : QuotientCoords U C B)
    (f : G ⧸ U → K) (x : G) :
    RegAt C f (x : G ⧸ U) ↔ RegAt B (fun t : G ↦ f (t : G ⧸ U)) x := by
  rw [lift_regular QuotientGroup.mk_surjective]
  exact regular_quotient q (fun g u ↦ congrArg f (QuotientGroup.mk_mul_of_mem _ u.property)) x

theorem joint_regular [CharZero K] [IsAlgClosed K] (q : QuotientCoords U C B)
    (d : GroupCoords D) (f : H × (G ⧸ U) → K) (h : H) (x : G) :
    RegAt (productRing D C) f (h,(x : G ⧸ U)) ↔
    RegAt (productRing D B) (fun t : H × G ↦ f (t.1,(t.2 : G ⧸ U))) (h,x) := by
  let π := fun t : H × G ↦ (t.1,(t.2 : G ⧸ U))
  have hs : Function.Surjective π := by
    rintro ⟨a,y⟩
    obtain ⟨z,rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨(a,z),rfl⟩
  refine (lift_regular hs f (h,x)).trans ?_
  unfold π
  rw [← product_lift]
  apply regular_parameter q d
  intro a g u
  exact congrArg (fun y ↦ f (a,y)) (QuotientGroup.mk_mul_of_mem _ u.property)

theorem coset_family [CharZero K] [IsAlgClosed K] (q : QuotientCoords U C B)
    (T : G ⧸ U → V →ₗ[K] W) (x : G) :
    RegFamily C T (x : G ⧸ U) ↔ RegFamily B (fun t : G ↦ T (t : G ⧸ U)) x :=
  forall_congr' fun v ↦ forall_congr' fun l ↦ coset_regular q (fun t ↦ l (T t v)) x

theorem joint_family [CharZero K] [IsAlgClosed K] (q : QuotientCoords U C B)
    (d : GroupCoords D) (T : H × (G ⧸ U) → V →ₗ[K] W) (h : H) (x : G) :
    RegFamily (productRing D C) T (h,(x : G ⧸ U)) ↔
    RegFamily (productRing D B) (fun t : H × G ↦ T (t.1,(t.2 : G ⧸ U))) (h,x) :=
  forall_congr' fun v ↦ forall_congr' fun l ↦ joint_regular q d (fun t ↦ l (T t v)) h x

end BMSZ.Homogeneous
