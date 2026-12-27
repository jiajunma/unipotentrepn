import CombUnipotent.MYD.MarkedSpan

/-! # Augmentation and descent in Construction (9.20), (9.25) and (9.28)

An input pair of integers records twice the two coordinates of the
half-integral parameter. The new row of length one is prepended, so all
existing rows increase in length by one. The source has the dual type.
-/

namespace BMSZ.Orbit.MYD.Augment
open BMSZ.Analysis SYD _root_.ILS
variable {s : Kind} {w : ℤ × ℤ} {a : Signs}

/-- An integral pair of nonnegative multiplicities, in doubled coordinates. -/
def double (a : Signs) : ℤ × ℤ := (2 * (a.1 : ℤ),2 * (a.2 : ℤ))

/-- The multiplicities when the input is integral and nonnegative. -/
def half (w : ℤ × ℤ) : Signs := (w.1.toNat / 2,w.2.toNat / 2)

@[simp] theorem half_double (a : Signs) : half (double a) = a := by
  simp only [half,double,Prod.ext_iff]
  omega

def Legal (s : Kind) (w : ℤ × ℤ) : Prop :=
  double (half w) = w ∧ RowOK s (half w)

instance (s : Kind) (w : ℤ × ℤ) : Decidable (Legal s w) := by
  unfold Legal RowOK
  infer_instance

/-- The first condition excludes every negative or genuinely half-integral entry. -/
theorem legal_coordinates (s : Kind) (w : ℤ × ℤ) :
    Legal s w ↔ 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w.1 % 2 = 0 ∧ w.2 % 2 = 0 ∧ RowOK s (half w) := by
  have he : double (half w) = w ↔ 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w.1 % 2 = 0 ∧ w.2 % 2 = 0 := by
    simp only [double,half,Prod.ext_iff]
    omega
  simp only [Legal,he,and_assoc]

theorem legal_double (s : Kind) (a : Signs) : Legal s (double a) ↔ RowOK s a := by
  simp [Legal]

theorem legal_iff (s : Kind) (w : ℤ × ℤ) :
    Legal s w ↔ ∃ a : Signs, w = double a ∧ RowOK s a := by
  refine ⟨fun h ↦ ⟨_,h.1.symm,h.2⟩,?_⟩
  rintro ⟨a,rfl,ha⟩
  exact (legal_double _ _).mpr ha

/-- The B and D exceptions in (9.20) impose no restriction on total parity. -/
theorem legal_by_type (s : Kind) (a : Signs) :
    Legal s (double a) ↔
      match s with
      | .B | .D => True
      | .C | .M | .Dstar => a.1 = a.2
      | .Cstar => bothEven a := by
  rw [legal_double]
  cases s <;> simp [RowOK,oddFree,quaternionic]

/-- Every row function gains one specified entry at length one. -/
private def prefixRow {α : Type} (a : α) (x : ℕ → α) : ℕ → α
  | 0 => a
  | i+1 => x i

private theorem prefixRow_injective {α : Type} (a : α) :
    Function.Injective (prefixRow a) := by
  intro x y he
  funext i
  exact congrFun he (i+1)

def markedPoint (z : ℤ × ℤ) (x : MarkedPoint) : MarkedPoint :=
  ⟨prefixRow z x.val,by
    obtain ⟨_,E,rfl⟩ := x
    exact ⟨z :: E, by funext i; cases i <;> rfl⟩⟩

def signedPoint (a : Signs) (x : SYD.Point) : SYD.Point :=
  ⟨prefixRow a x.val,by
    obtain ⟨_,F,rfl⟩ := x
    exact ⟨a :: F, by funext i; cases i <;> rfl⟩⟩

theorem markedPoint_eq (z : ℤ × ℤ) (E : ILS) :
    markedPoint z E.marked = ILS.marked (z :: E) := by
  apply Subtype.ext
  funext i; cases i <;> rfl

theorem signedPoint_eq (a : Signs) (F : SYD) :
    signedPoint a (point F) = point (a :: F) := by
  apply Subtype.ext
  funext i; cases i <;> rfl

theorem markedPoint_injective (z : ℤ × ℤ) : Function.Injective (markedPoint z) :=
  fun _ _ h ↦ Subtype.ext (prefixRow_injective z (congrArg Subtype.val h))

theorem signedPoint_injective (a : Signs) : Function.Injective (signedPoint a) :=
  fun _ _ h ↦ Subtype.ext (prefixRow_injective a (congrArg Subtype.val h))

theorem linearAugment_generator (z : ℤ × ℤ) (E : ILS) :
    ACResult.linearAugment z (generator E) = generator (z :: E) := by
  rw [ACResult.linearAugment,generator,
    ACResult.linear_single (op := fun X ↦ [ILS.augment z X]) (fun _ ↦ rfl)]
  simp [ACResult.basisImage,ACResult.realize,generator,ILS.augment]

theorem linearAugment_eq (z : ℤ × ℤ) :
    ACResult.linearAugment z = Finsupp.lmapDomain ℤ ℤ (markedPoint z) := by
  apply ext_on_generators
  intro E
  rw [linearAugment_generator,generator,generator,Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single,markedPoint_eq]

/-- The ambient extension of (9.25), including the zero case. -/
noncomputable def marked (s : Kind) (w : ℤ × ℤ) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  if Legal s w then ACResult.linearAugment (intPair (half w)) else 0

/-- The ambient extension of (9.28). -/
noncomputable def signed (s : Kind) (w : ℤ × ℤ) : SYD.Cycle →ₗ[ℤ] SYD.Cycle :=
  if Legal s w then Finsupp.lmapDomain ℤ ℤ (signedPoint (half w)) else 0

theorem invalid (hn : ¬Legal s w) : marked s w = 0 ∧ signed s w = 0 := by
  simp [marked,signed,hn]

theorem marked_generator (ha : RowOK s a) (E : ILS) :
    marked s (double a) (generator E) = generator (intPair a :: E) := by
  rw [marked,ite_eq_left ((legal_double s a).mpr ha),half_double,linearAugment_generator]

theorem signed_basis (ha : RowOK s a) (F : SYD) :
    signed s (double a) (basis F) = basis (a :: F) := by
  rw [signed,ite_eq_left ((legal_double s a).mpr ha),half_double,basis,basis,
    Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,signedPoint_eq]

/-- The commutative square holds before restriction and respects all integer coefficients. -/
theorem commutes (s : Kind) (w : ℤ × ℤ) :
    forget.comp (marked s w) = (signed s w).comp forget := by
  by_cases hw : Legal s w
  · obtain ⟨a,rfl,ha⟩ := (legal_iff s w).mp hw
    apply ext_on_generators
    intro E
    rw [LinearMap.comp_apply,LinearMap.comp_apply,marked_generator ha,forget_generator,
      forget_generator,signed_basis ha,unmark_cons,abs_int]
  · rw [(invalid hw).1,(invalid hw).2,LinearMap.comp_zero,LinearMap.zero_comp]

theorem marked_span (s : Kind) (w : ℤ × ℤ) :
    (markedSpan s.dual).map (marked s w) ≤ markedSpan s := by
  apply maps_span
  intro E hE
  by_cases hw : Legal s w
  · obtain ⟨a,rfl,ha⟩ := (legal_iff s w).mp hw
    rw [marked_generator ha]
    exact generator_mem ⟨(allowed_int s a).mpr ha,hE⟩
  · rw [(invalid hw).1,LinearMap.zero_apply]
    exact Submodule.zero_mem _

theorem signed_span (s : Kind) (w : ℤ × ℤ) :
    (signedSpan s.dual).map (signed s w) ≤ signedSpan s := by
  rw [signedSpan,Submodule.map_span,Submodule.span_le]
  rintro _ ⟨_,⟨F,hF,rfl⟩,rfl⟩
  by_cases hw : Legal s w
  · obtain ⟨a,rfl,ha⟩ := (legal_iff s w).mp hw
    rw [signed_basis ha]
    exact basis_mem ⟨ha,hF⟩
  · rw [(invalid hw).2,LinearMap.zero_apply]
    exact Submodule.zero_mem _

theorem unique_on_span {f : SYD.Cycle →ₗ[ℤ] SYD.Cycle}
    (hf : ∀ E, Typed s.dual E → f (basis E.unmark) = forget (marked s w (generator E)))
    {v : SYD.Cycle} (hv : v ∈ signedSpan s.dual) : f v = signed s w v := by
  apply descended_unique _ hv
  intro E hE
  rw [hf E hE,← LinearMap.comp_apply,commutes,LinearMap.comp_apply,forget_generator]

/-- Equation (9.27) as a map between the indicated submodules. -/
noncomputable def projection (s : Kind) : markedSpan s →ₗ[ℤ] signedSpan s :=
  forget.restrict fun _ hv ↦ (forget_surjective s).le (Submodule.mem_map_of_mem hv)

theorem projection_surjective (s : Kind) : Function.Surjective (projection s) := by
  intro y
  obtain ⟨x,hx,he⟩ := (forget_surjective s).ge y.property
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

/-- Equation (9.25) on the six typed groups. -/
noncomputable def markedMap (s : Kind) (w : ℤ × ℤ) :
    markedSpan s.dual →ₗ[ℤ] markedSpan s :=
  (marked s w).restrict fun _ hv ↦ marked_span s w (Submodule.mem_map_of_mem hv)

/-- Equation (9.28) on the six typed groups. -/
noncomputable def signedMap (s : Kind) (w : ℤ × ℤ) :
    signedSpan s.dual →ₗ[ℤ] signedSpan s :=
  (signed s w).restrict fun _ hv ↦ signed_span s w (Submodule.mem_map_of_mem hv)

/-- Formula (9.20) on a generator of the stipulated source type. -/
theorem markedMap_generator (ha : RowOK s a) {E : ILS} (hE : Typed s.dual E) :
    markedMap s (double a) ⟨generator E,generator_mem hE⟩ =
      ⟨generator (intPair a :: E),generator_mem ⟨(allowed_int s a).mpr ha,hE⟩⟩ :=
  Subtype.ext (marked_generator ha E)

theorem signedMap_basis (ha : RowOK s a) {F : SYD} (hF : SYD.Typed s.dual F) :
    signedMap s (double a) ⟨basis F,basis_mem hF⟩ =
      ⟨basis (a :: F),basis_mem ⟨ha,hF⟩⟩ :=
  Subtype.ext (signed_basis ha F)

/-- Formula (9.20) determines a unique homomorphism on the typed span. -/
theorem unique_extension (ha : RowOK s a) :
    ∃! f : markedSpan s.dual →ₗ[ℤ] markedSpan s, ∀ (E : ILS) (hE : Typed s.dual E),
      f ⟨generator E,generator_mem hE⟩ =
        ⟨generator (intPair a :: E),generator_mem ⟨(allowed_int s a).mpr ha,hE⟩⟩ := by
  refine ⟨markedMap s (double a),fun _ hE ↦ markedMap_generator ha hE,?_⟩
  intro f hf
  apply LinearMap.ext
  rintro ⟨v,hv⟩
  induction hv using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨E,hE,rfl⟩ := hm
    exact (hf E hE).trans (markedMap_generator ha hE).symm
  | zero => exact (map_zero f).trans (map_zero _).symm
  | add x y hx hy ihx ihy =>
    change f (⟨x,hx⟩ + ⟨y,hy⟩) = markedMap s (double a) (⟨x,hx⟩ + ⟨y,hy⟩)
    rw [map_add,map_add,ihx,ihy]
  | smul k x hx ih =>
    change f (k • ⟨x,hx⟩) = markedMap s (double a) (k • ⟨x,hx⟩)
    rw [map_zsmul,map_zsmul,ih]

theorem typed_square (s : Kind) (w : ℤ × ℤ) :
    (projection s).comp (markedMap s w) = (signedMap s w).comp (projection s.dual) := by
  apply LinearMap.ext
  intro v
  exact Subtype.ext (LinearMap.congr_fun (commutes s w) v.val)

/-- Existence and uniqueness of the descended homomorphism, including zero augmentation. -/
theorem unique_descent (s : Kind) (w : ℤ × ℤ) :
    ∃! f : signedSpan s.dual →ₗ[ℤ] signedSpan s,
      (projection s).comp (markedMap s w) = f.comp (projection s.dual) := by
  refine ⟨signedMap s w,typed_square s w,?_⟩
  intro f hf
  apply LinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := projection_surjective s.dual v
  exact LinearMap.congr_fun (hf.symm.trans (typed_square s w)) u

theorem typed_invalid (hn : ¬Legal s w) :
    markedMap s w = 0 ∧ signedMap s w = 0 := by
  constructor
  · apply LinearMap.ext
    intro v
    apply Subtype.ext
    change marked s w v.val = 0
    rw [(invalid hn).1,LinearMap.zero_apply]
  · apply LinearMap.ext
    intro v
    apply Subtype.ext
    change signed s w v.val = 0
    rw [(invalid hn).2,LinearMap.zero_apply]

theorem marked_injective (hw : Legal s w) : Function.Injective (marked s w) := by
  rw [marked,ite_eq_left hw,linearAugment_eq]
  exact Finsupp.mapDomain_injective (markedPoint_injective _)

theorem signed_injective (hw : Legal s w) : Function.Injective (signed s w) := by
  rw [signed,ite_eq_left hw]
  exact Finsupp.mapDomain_injective (signedPoint_injective _)

theorem markedMap_injective_iff (s : Kind) (w : ℤ × ℤ) :
    Function.Injective (markedMap s w) ↔ Legal s w := by
  refine ⟨fun hi ↦ ?_,fun hw _ _ he ↦
    Subtype.ext (marked_injective hw (congrArg Subtype.val he))⟩
  by_contra hn
  let e : markedSpan s.dual := ⟨generator [],generator_mem (E := []) trivial⟩
  have he : markedMap s w e = markedMap s w 0 := by rw [(typed_invalid hn).1]; rfl
  have hz : generator [] = 0 := congrArg Subtype.val (hi he)
  simp [generator] at hz

theorem signedMap_injective_iff (s : Kind) (w : ℤ × ℤ) :
    Function.Injective (signedMap s w) ↔ Legal s w := by
  refine ⟨fun hi ↦ ?_,fun hw _ _ he ↦
    Subtype.ext (signed_injective hw (congrArg Subtype.val he))⟩
  by_contra hn
  let e : signedSpan s.dual := ⟨basis [],basis_mem (F := []) trivial⟩
  have he : signedMap s w e = signedMap s w 0 := by rw [(typed_invalid hn).2]; rfl
  have hz : basis [] = 0 := congrArg Subtype.val (hi he)
  simp [basis] at hz

end BMSZ.Orbit.MYD.Augment
