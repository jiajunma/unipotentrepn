import CombUnipotent.MYD.ACUniformLabels

/-! # Cycle injectivity on the image of the construction and on the whole packet

Keeping the output map in the realization data makes the distinction
between an image statement and exhaustion explicit.
-/

namespace BMSZ.Construction
open Analysis (Kind)
open DualPart Orbit Counting

variable {xs : DualPart} {s : Kind} {z : Signs} {V : Type*}

/-- The same input as Realized, retaining the associated-cycle map.
In ordinary types this is Howe's ambient cycle evaluated on the inclusion.
In quaternionic types it is the signed cycle in the second clause. -/
def CycleModel (h : OrbitInput xs (root s)) (z : Signs)
    (f : Labels xs s z → V) (ac : V → CycleValue) : Prop :=
  (∃ (hr : quaternionic s = false) (A : Type) (m : Howe A) (incl : V → A),
    (∀ t, incl (f t) = m.ordinaryMap h hr z t) ∧
    ac = fun u ↦ .inl (m.ac xs s z (incl u))) ∨
  (∃ (hq : quaternionic s) (c : V → SYD.Cycle),
    (∀ t, c (f t) = (starEquiv h hq z t).val) ∧ ac = fun u ↦ .inr (c u))

namespace CycleModel
variable {h : OrbitInput xs (root s)} {f : Labels xs s z → V} {ac : V → CycleValue}

theorem realized (m : CycleModel h z f ac) : Realized h z f := by
  rcases m with ⟨hr,A,H,i,hf,_⟩|⟨hq,c,hc,_⟩
  · exact .inl ⟨hr,A,H,i,hf⟩
  · exact .inr ⟨hq,c,hc⟩

/-- Remembering a compatible cycle map adds no hypothesis to Realized. -/
theorem exists_iff : (∃ ac, CycleModel h z f ac) ↔ Realized h z f := by
  refine ⟨fun ⟨_,m⟩ ↦ m.realized,?_⟩
  rintro (⟨hr,A,H,i,hf⟩|⟨hq,c,hc⟩)
  · exact ⟨_,.inl ⟨hr,A,H,i,hf,rfl⟩⟩
  · exact ⟨_,.inr ⟨hq,c,hc,rfl⟩⟩

theorem correct (m : CycleModel h z f ac) (t : Labels xs s z) :
    ac (f t) = labelCycle h z t := by
  rcases m with ⟨hr,A,H,i,hf,rfl⟩|⟨hq,c,hc,rfl⟩
  · simp only [hf,H.ac_eq h hr,labelCycle_ordinary h hr]
  · simp only [hc,labelCycle_star h hq]

/-- No multiplicity bound is needed on the constructed image. -/
theorem injOn_iff (m : CycleModel h z f ac) :
    Set.InjOn ac (Set.range f) ↔ Function.Injective (labelCycle h z) := by
  constructor
  · intro hi t u he
    apply m.realized.injective
    exact hi ⟨t,rfl⟩ ⟨u,rfl⟩ (by rw [m.correct,m.correct,he])
  · rintro hi _ ⟨t,rfl⟩ _ ⟨u,rfl⟩ he
    rw [m.correct,m.correct] at he
    exact congrArg f (hi he)

/-- Exhaustion is used only for the implication from labels to the full packet. -/
theorem injective_iff [Finite V] (m : CycleModel h z f ac) (hi : UpperInput V xs s z) :
    Function.Injective ac ↔ Function.Injective (labelCycle h z) := by
  rw [← m.injOn_iff,Set.range_eq_univ.mpr (thm_5_2 h hi m.realized).2,Set.injOn_univ]

end CycleModel

variable {U : FormIndex xs s → Type*}
  {f : ∀ z : FormIndex xs s, Labels xs s z.val → U z}
  {ac : ∀ z : FormIndex xs s, U z → CycleValue}

/-- The disjoint union is on the source only. The output has no signature tag. -/
def packetCycles (ac : ∀ z : FormIndex xs s, U z → CycleValue) (a : Σ z, U z) : CycleValue :=
  ac a.1 a.2

/-- The union of the constructed images inside the family of packets. -/
def constructed (f : ∀ z : FormIndex xs s, Labels xs s z.val → U z) : Set (Σ z, U z) :=
  {a | a.2 ∈ Set.range (f a.1)}

theorem packetCycles_image_iff (h : OrbitInput xs (root s))
    (hm : ∀ z, CycleModel h z.val (f z) (ac z)) :
    Set.InjOn (packetCycles ac) (constructed f) ↔ CycleCriterion xs s := by
  rw [← labelCycle_forms_iff h]
  constructor
  · intro hi z
    apply (hm z).injOn_iff.mp
    intro u hu v hv he
    have hh : (⟨z,u⟩ : Σ z, U z) = ⟨z,v⟩ := hi hu hv he
    exact sigma_mk_injective hh
  · rintro hi ⟨z,a⟩ ha ⟨w,b⟩ hb he
    change a ∈ Set.range (f z) at ha
    change b ∈ Set.range (f w) at hb
    obtain ⟨t,rfl⟩ := ha
    obtain ⟨u,rfl⟩ := hb
    change ac z (f z t) = ac w (f w u) at he
    rw [(hm z).correct,(hm w).correct] at he
    obtain rfl : z = w := Subtype.ext (labelCycle_signature h he)
    exact congrArg (fun a ↦ (⟨z,f z a⟩ : Σ z, U z)) (hi z he)

/-- Failure of the sharp condition obstructs injectivity even without
a conjectural upper bound on the size of the packet. -/
theorem criterion_of_packetCycles_injective (h : OrbitInput xs (root s))
    (hm : ∀ z, CycleModel h z.val (f z) (ac z)) (hi : Function.Injective (packetCycles ac)) :
    CycleCriterion xs s :=
  (packetCycles_image_iff h hm).mp hi.injOn

/-- On the whole disjoint union we use the connected multiplicity and,
when required, the Clifford upper bound from the exhaustion theorem. -/
theorem packetCycles_injective_iff [∀ z, Finite (U z)] (h : OrbitInput xs (root s))
    (hm : ∀ z, CycleModel h z.val (f z) (ac z))
    (hi : ∀ z, UpperInput (U z) xs s z.val) :
    Function.Injective (packetCycles ac) ↔ CycleCriterion xs s := by
  have he : constructed f = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨z,u⟩
    exact (thm_5_2 h (hi z) (hm z).realized).2 u
  rw [← packetCycles_image_iff h hm,he,Set.injOn_univ]

end BMSZ.Construction
