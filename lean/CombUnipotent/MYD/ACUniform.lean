import CombUnipotent.MYD.ACUniformImage

/-! # The associated cycle on the disjoint union of packets

These statements use the original cycle codomain in each type.
The ordinary packet takes its cycle from the Howe model. No injectivity
of representations or of associated cycles is assumed.
-/

namespace BMSZ.Construction
open Analysis (Kind)
open DualPart Orbit Counting

variable {xs : DualPart} {s : Kind} {U : FormIndex xs s → Type*}
  {f : ∀ z : FormIndex xs s, Labels xs s z.val → U z}

/-- The criterion on the image of the Howe construction uses no counting input. -/
theorem Howe.allAC_image_iff {A : Type} (m : Howe A) (h : OrbitInput xs (root s))
    (hr : quaternionic s = false) (incl : ∀ z, U z → A)
    (hm : ∀ z t, incl z (f z t) = m.ordinaryMap h hr z.val t) :
    Set.InjOn (fun a : Σ z, U z ↦ m.ac xs s a.1.val (incl a.1 a.2))
      (constructed f) ↔ ACGap xs (root s) := by
  let c : ∀ z, U z → CycleValue := fun z u ↦ .inl (m.ac xs s z.val (incl z u))
  have mc : ∀ z, CycleModel h z.val (f z) (c z) :=
    fun z ↦ .inl ⟨hr,A,m,incl z,hm z,rfl⟩
  simpa only [Set.InjOn,packetCycles,c,Sum.inl.injEq,CycleCriterion,hr,
    Bool.false_eq_true,false_or] using packetCycles_image_iff h mc

/-- For full packets the Howe lift data and the standard upper bound
give a necessary and sufficient row condition across ordered real forms. -/
theorem Howe.allAC_injective_iff {A : Type} (m : Howe A) [∀ z, Finite (U z)]
    (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (incl : ∀ z, U z → A) (hm : ∀ z t, incl z (f z t) = m.ordinaryMap h hr z.val t)
    (hi : ∀ z, UpperInput (U z) xs s z.val) :
    Function.Injective (fun a : Σ z, U z ↦ m.ac xs s a.1.val (incl a.1 a.2)) ↔
      ACGap xs (root s) := by
  let c : ∀ z, U z → CycleValue := fun z u ↦ .inl (m.ac xs s z.val (incl z u))
  have mc : ∀ z, CycleModel h z.val (f z) (c z) :=
    fun z ↦ .inl ⟨hr,A,m,incl z,hm z,rfl⟩
  simpa only [Function.Injective,packetCycles,c,Sum.inl.injEq,CycleCriterion,hr,
    Bool.false_eq_true,false_or] using packetCycles_injective_iff h mc hi

/-- In the two quaternionic types there is no row-gap hypothesis. -/
theorem allStarAC_injective [∀ z, Finite (U z)]
    (h : OrbitInput xs (root s)) (hq : quaternionic s)
    (c : ∀ z, U z → SYD.Cycle) (hc : ∀ z t, c z (f z t) = (starEquiv h hq z.val t).val)
    (hi : ∀ z, UpperInput (U z) xs s z.val) :
    Function.Injective (fun a : Σ z, U z ↦ c a.1 a.2) := by
  let out : ∀ z, U z → CycleValue := fun z u ↦ .inr (c z u)
  have mc : ∀ z, CycleModel h z.val (f z) (out z) :=
    fun z ↦ .inr ⟨hq,c z,hc z,rfl⟩
  simpa only [Function.Injective,packetCycles,out,Sum.inr.injEq] using
    (packetCycles_injective_iff h mc hi).mpr (.inl hq)

end BMSZ.Construction
