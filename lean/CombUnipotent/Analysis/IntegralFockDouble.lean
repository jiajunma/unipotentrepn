import CombUnipotent.Analysis.IntegralFockHalfResult

/-! # A canonical two-sheeted subgroup of the circle extension -/

noncomputable section
namespace BMSZ.Analysis.Positive.Multiplier
open ClassicalRoots

variable {G : Type*} [Group G] [TopologicalSpace G] (c : Multiplier G Circle)

/-- A choice of continuous square for the correcting scalar. -/
structure Square where
  value : G → ℂ
  one : value 1 = 1
  mul : ∀ g h, value (g*h) = value g * value h * (c.value g h : ℂ)^2
  norm : ∀ g, ‖value g‖ = 1
  cont : Continuous value

namespace Square
variable {c} (A : c.Square)

def equation : c.Total →* ℂ where
  toFun x := (c.phase x : ℂ)^2 / A.value (c.base x)
  map_one' := by change (↑(1:Circle):ℂ)^2 / A.value 1 = 1; rw [A.one,Circle.coe_one,one_pow,div_one]
  map_mul' x y := by
    rw [c.phase_mul,Circle.coe_mul,Circle.coe_mul,mul_pow,mul_pow,
      show c.base (x*y) = c.base x * c.base y from rfl,A.mul,
      mul_div_mul_right _ _ (pow_ne_zero _ (Circle.coe_ne_zero _)),div_mul_div_comm]

def double : Subgroup c.Total := A.equation.ker

theorem mem_double (x : c.Total) :
    x ∈ A.double ↔ (c.phase x : ℂ)^2 = A.value (c.base x) :=
  (div_eq_one_iff_eq (norm_ne_zero_iff.mp (by rw [A.norm]; exact one_ne_zero)))

theorem closed : IsClosed (A.double : Set c.Total) := by
  change IsClosed {x | x ∈ A.double}
  simp only [A.mem_double]
  exact isClosed_eq ((continuous_subtypeVal.comp c.phase_cont).pow 2) (A.cont.comp c.base_cont)

def proj : A.double →* G := c.cover.proj.comp A.double.subtype

def lift (g : G) (z : Circle) (hz : (z:ℂ)^2 = A.value g) : A.double :=
  ⟨((g,z) : G × Circle),(A.mem_double _).mpr hz⟩

theorem lift_base (g : G) (z : Circle) (hz : (z:ℂ)^2 = A.value g) :
    A.proj (A.lift g z hz) = g := rfl

theorem lift_phase (g : G) (z : Circle) (hz : (z:ℂ)^2 = A.value g) :
    c.phase (A.lift g z hz) = z := rfl

theorem ext {x y : A.double} (h : A.proj x = A.proj y) (e : c.phase x.val = c.phase y.val) :
    x = y := Subtype.ext (Prod.ext h e)

theorem onto : Function.Surjective A.proj := by
  intro g
  let z : Circle := ⟨A.value g,by change _ ∈ Metric.sphere (0:ℂ) 1; simpa using A.norm g⟩
  obtain ⟨t,ht⟩ := Circle.exp_surjective z
  have he : (Circle.exp (t/2) : ℂ)^2 = A.value g := by
    rw [sq,← Circle.coe_mul,← Circle.exp_add,add_halves,ht]
  exact ⟨A.lift _ _ he,rfl⟩

def deck : A.double := A.lift 1 (-1) (by simp [A.one])

theorem deck_ne : A.deck ≠ 1 := by
  intro h
  have e := congrArg (fun x : A.double ↦ (c.phase x.val : ℂ)) h
  change (↑(-1:Circle):ℂ) = ↑(1:Circle) at e
  norm_num at e

theorem ker : (A.proj.ker : Set A.double) = {1,A.deck} := by
  ext x
  change A.proj x = 1 ↔ x = 1 ∨ x = A.deck
  refine ⟨fun h ↦ ?_,?_⟩
  · have e := (A.mem_double x.val).mp x.property
    rw [show c.base x.val = 1 from h,A.one,sq] at e
    rcases mul_self_eq_one_iff.mp e with h₁|h₁
    · exact Or.inl (A.ext h (Circle.ext (h₁.trans Circle.coe_one.symm)))
    exact Or.inr (A.ext h (Circle.ext (h₁.trans (by
      change (-1:ℂ) = ↑(-1:Circle); simp))))
  rintro (rfl|rfl) <;> rfl

variable [IsTopologicalGroup G]

theorem proper : IsProperMap A.proj :=
  c.cover.proper.comp A.closed.isClosedEmbedding_subtypeVal.isProperMap

theorem openMap : IsOpenMap A.proj := by
  have hq := A.proper.isClosedMap.isQuotientMap A.proper.continuous A.onto
  intro s hs
  rw [← hq.isCoinducing.isOpen_preimage]
  apply isOpen_iff_forall_mem_open.mpr
  rintro g ⟨u,hu,he⟩
  let b := g⁻¹ * u
  have h : A.proj b = 1 := by simp [b,he]
  refine ⟨(· * b) ⁻¹' s,fun v hv ↦ ⟨v*b,hv,?_⟩,hs.preimage (continuous_id.mul continuous_const),?_⟩
  · rw [map_mul,h,mul_one]
  change g*b ∈ s
  simpa only [b,mul_inv_cancel_left] using hu

def cover : ClassicalRoots.Cover A.double G where
  proj := A.proj
  cont := A.proper.continuous
  onto := A.onto
  openMap := A.openMap
  compact := by rw [A.ker]; exact (Set.toFinite _).isCompact

end Square
end BMSZ.Analysis.Positive.Multiplier
