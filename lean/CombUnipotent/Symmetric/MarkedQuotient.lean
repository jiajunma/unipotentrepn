import CombUnipotent.Symmetric.MarkedAbstract

/-! # Descent of a cross action through a complete invariant of conjugacy -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked

variable {T : Type*} {n : ℕ} (r : T → T → Prop) (f : T → Marked n)
  (h : ∀ x y, r x y ↔ f x = f y)

def parameterSetoid : Setoid T where
  r := r
  iseqv := ⟨fun x ↦ (h x x).mpr rfl, fun {x y} e ↦ (h y x).mpr ((h x y).mp e).symm,
    fun {x y z} e d ↦ (h x z).mpr (((h x y).mp e).trans ((h y z).mp d))⟩

def classTag : Quotient (parameterSetoid r f h) → Marked n :=
  Quotient.lift f fun x y ↦ (h x y).mp

theorem classTag_mk (x : T) : classTag r f h (Quotient.mk _ x) = f x := rfl

theorem classTag_injective : Function.Injective (classTag r f h) := by
  intro x y
  induction x, y using Quotient.inductionOn₂ with
  | _ x y => exact fun e ↦ Quotient.sound ((h x y).mpr e)

def classEquiv (U : Marked n → Prop) (hu : ∀ x, (∃ t, f t = x) ↔ U x) :
    Quotient (parameterSetoid r f h) ≃ {x // U x} := by
  have mem : ∀ z, U (classTag r f h z) := by
    intro z
    induction z using Quotient.inductionOn with
    | _ t => exact (hu _).mp ⟨t, rfl⟩
  refine Equiv.ofBijective (fun z ↦ ⟨classTag r f h z, mem z⟩) ⟨?_, ?_⟩
  · exact fun _ _ e ↦ classTag_injective r f h (congrArg Subtype.val e)
  · rintro ⟨x, hx⟩
    obtain ⟨t, rfl⟩ := (hu x).mpr hx
    exact ⟨Quotient.mk _ t, rfl⟩

theorem classEquiv_val (U : Marked n → Prop) (hu : ∀ x, (∃ t, f t = x) ↔ U x)
    (z : Quotient (parameterSetoid r f h)) :
    (classEquiv r f h U hu z).val = classTag r f h z := rfl

variable (act : S n → T → T) (he : ∀ g t, f (act g t) = g • f t)

def classMove (g : S n) : Quotient (parameterSetoid r f h) → Quotient (parameterSetoid r f h) :=
  Quotient.map (act g) fun x y e ↦
    (h _ _).mpr (by rw [he, he, (h x y).mp e])

theorem classMove_tag (g : S n) (z : Quotient (parameterSetoid r f h)) :
    classTag r f h (classMove r f h act he g z) = g • classTag r f h z := by
  induction z using Quotient.inductionOn with
  | _ t => exact he g t

@[instance_reducible]
def classAction : MulAction (S n) (Quotient (parameterSetoid r f h)) where
  smul := classMove r f h act he
  one_smul z := by
    apply classTag_injective r f h
    change classTag r f h (classMove r f h act he 1 z) = _
    rw [classMove_tag, one_smul]
  mul_smul g k z := by
    apply classTag_injective r f h
    change classTag r f h (classMove r f h act he (g * k) z) =
      classTag r f h (classMove r f h act he g (classMove r f h act he k z))
    rw [classMove_tag, classMove_tag, classMove_tag, mul_smul]

theorem classStabilizer (z : Quotient (parameterSetoid r f h)) :
    let := classAction r f h act he
    MulAction.stabilizer (S n) z = (classTag r f h z).stab := by
  let := classAction r f h act he
  apply SetLike.ext
  intro g
  rw [MulAction.mem_stabilizer_iff, stab, MulAction.mem_stabilizer_iff]
  change classMove r f h act he g z = z ↔ _
  rw [← (classTag_injective r f h).eq_iff, classMove_tag]

end BMSZ.Counting.Symmetric.Marked
