import CombUnipotent.MYD.DescentSupport
import CombUnipotent.MYD.GoodFibreLift
import CombUnipotent.MYD.ThetaCoeffCM

/-! # The strict lift at the first pair, Construction (11.24)–(11.28)

The source ranges over all signatures. The exponent depends on that
signature, which survives in the naive descent of the target. The
bijections on diagrams therefore work with either convention for M.
-/

noncomputable section
namespace BMSZ.Orbit.MYD.FirstPrimitive
open BMSZ.Analysis SYD _root_.ILS _root_.ACResult Theta
open scoped Classical

variable {γ : RootType} {xs : DualPart} {q : Signs} {v : MarkedCycle}

/-- The diagonal multiplicity (half of the doubled coordinate). -/
def n (xs : DualPart) : ℕ := (first xs - second xs) / 2

def pair (xs : DualPart) : Signs := (n xs,n xs)

def target (xs : DualPart) : Signs := eqPair (xs.sum/2)

def source (s : Kind) (xs : DualPart) : Set MarkedCycle :=
  ⋃ q, markedFibre s.dual xs.tail q

def signedSource (s : Kind) (xs : DualPart) : Set SYD.Cycle :=
  ⋃ q, Quaternionic.Fibre s.dual xs.tail q

variable (J : ℤ × ℤ → ℤ) (xs : DualPart)

/-- Apply the character after inserting the prescribed diagonal pair. -/
def push (E : ILS) : ILS := ILS.charTwistCM (intPair (pair xs) :: E) (J E.sign)

theorem push_descent (E : ILS) :
    descentSignAt (push J xs E).marked = E.sign := by
  rw [descentSignAt_marked,push,unmark_T,unmark_cons,List.tail_cons,unmark_sig]
  rfl

def pushPoint (x : MarkedPoint) : MarkedPoint :=
  (push J xs (Classical.choose x.property)).marked

theorem pushPoint_marked (E : ILS) :
    pushPoint J xs E.marked = (push J xs E).marked := by
  have hp (X : ILS) : (push J xs X.pad).marked = (push J xs X).marked := by
    rw [push,push,sign_pad]
    change (ILS.charTwistCM (ILS.pad (_ :: X)) _).marked = _
    rw [charTwistCM_pad,pad_marked]
  exact ILS.of_pad (f := fun X ↦ (push J xs X).marked) hp (Subtype.ext (Classical.choose_spec E.marked.property))

theorem pushPoint_injective : Function.Injective (pushPoint J xs) := by
  rintro ⟨_,E,rfl⟩ ⟨_,F,rfl⟩ h
  change pushPoint J xs E.marked = pushPoint J xs F.marked at h
  rw [pushPoint_marked,pushPoint_marked] at h
  have hs := congrArg descentSignAt h
  rw [push_descent,push_descent] at hs
  rw [push,push,hs,marked_T_iff,charTwistCM_involutive,mark_tail_iff] at h
  exact h.2

/-- Equation (11.24), extended to the ambient group on row functions. -/
def lift : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  Finsupp.lmapDomain ℤ ℤ (pushPoint J xs)

theorem lift_generator (E : ILS) :
    lift J xs (generator E) = generator (push J xs E) := by
  rw [lift,generator,generator,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,pushPoint_marked]

theorem lift_injective : Function.Injective (lift J xs) :=
  Finsupp.mapDomain_injective (pushPoint_injective J xs)

/-- The image of the actual support. No positivity assumption is needed. -/
theorem lift_support (v : MarkedCycle) :
    (lift J xs v).support = v.support.image (pushPoint J xs) :=
  Finsupp.mapDomain_support_of_injective (pushPoint_injective J xs) v

theorem signs (hv : v ∈ fibreSpan (ordinary γ).dual xs.tail q) :
    descentSigns (lift J xs v) = if v = 0 then ∅ else {intPair q} := by
  split
  · next he => rw [he,map_zero]; exact (descentSigns_empty _).mpr rfl
  · next hn =>
    apply descentSigns_singleton (fun h ↦ hn (lift_injective J xs (h.trans (map_zero _).symm)))
    intro y hy
    rw [lift_support] at hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨E,_,_,hq,he⟩ := fibreSpan_support hv x hx
    have h : E.marked = x := Finsupp.single_left_injective (one_ne_zero : (1 : ℤ) ≠ 0) he
    rw [← h,pushPoint_marked,push_descent,unmark_sig,hq]
    rfl

variable {xs : DualPart}

theorem pair_ok (hm : γ = .C ∨ γ = .M) (xs : DualPart) :
    RowOK (ordinary γ) (pair xs) := by rcases hm with rfl|rfl <;> rfl

theorem double_pair (hp : Partition false xs) :
    (diagonal xs,diagonal xs) = Augment.double (pair xs) := by
  have := first_pair hp.parity
  have := second_le_first hp.sorted
  simp only [diagonal,pair,n,Augment.double,Prod.mk.injEq]
  omega

theorem cm_zero (hm : γ = .C ∨ γ = .M) (hp : Partition false xs) (E : ILS) :
    cm γ (J E.sign) 0 (diagonal xs) (generator E) = lift J xs (generator E) := by
  rw [cm,split_zero,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.id_apply,
    double_pair hp,Augment.marked_generator (pair_ok hm xs),T_generator,lift_generator]
  rfl

/-- The fixed-signature summands of (11.24). -/
theorem lift_fibre (hm : γ = .C ∨ γ = .M) (hp : Partition false xs)
    (hv : v ∈ fibreSpan (ordinary γ).dual xs.tail q) :
    lift J xs v = cm γ (J (intPair q)) 0 (diagonal xs) v := by
  unfold fibreSpan at hv
  induction hv using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨E,_,_,he,rfl⟩ := he
    rw [← cm_zero J hm hp,unmark_sig,he]
    rfl
  | zero => rw [map_zero,map_zero]
  | add _ _ _ _ ha hb => rw [map_add,map_add,ha,hb]
  | smul _ _ _ ha => rw [map_zsmul,map_zsmul,ha]

theorem lift_mem (hm : γ = .C ∨ γ = .M) (hp : Partition false xs)
    (hv : v ∈ source (ordinary γ) xs) :
    lift J xs v ∈ markedFibre (ordinary γ) xs (target xs) := by
  obtain ⟨_,E,ht,hs,_,rfl⟩ := Set.mem_iUnion.mp hv
  have he : HasShape E.unmark (DualPart.addFirst 0 xs.tail) := by
    rwa [DualPart.addFirst_zero]
  have hh := cm_target hm ht hp he (J E.sign)
  rw [cm_zero J hm hp,lift_generator] at hh
  rw [lift_generator]
  exact fibreSpan_support hh _ (by simp [generator])

/-- To invert, read the exponent from the signed tail, undo the character
on the whole diagram, and remove the first row multiplicity. -/
theorem lift_preimage (hm : γ = .C ∨ γ = .M)
    (hv : v ∈ markedFibre (ordinary γ) xs (target xs)) :
    ∃ u ∈ source (ordinary γ) xs, lift J xs u = v := by
  obtain ⟨F,hf,hs,_,rfl⟩ := hv
  let j := J (descentSignAt F.marked)
  let G := F.charTwistCM j
  have hg := hf.charTwistCM (by rcases hm with rfl|rfl <;> decide) j
  have ht : MYD.Typed (ordinary γ).dual G.tail := by
    have aux {X : ILS} (hX : MYD.Typed (ordinary γ) X) :
        MYD.Typed (ordinary γ).dual X.tail := by
      cases X with
      | nil => trivial
      | cons _ _ => exact hX.2
    exact aux hg
  have hu : ILS.unmark G.tail = F.unmark.tail := by rw [unmark_tail]; unfold G; rw [unmark_T]
  have hy : HasShape (ILS.unmark G.tail) xs.tail := by
    rw [hu]
    intro i
    rw [← tail_cols,← get_tail,← get_tail xs]
    exact hs _
  obtain ⟨hw,hh⟩ := cm_target_head hm hf hs j
  have ha : hd F.unmark = pair xs := by
    simp only [Augment.double,diagonal,Prod.mk.injEq] at hw
    simp only [pair,n,Prod.ext_iff]
    omega
  rw [ha] at hh
  have he : J (ILS.sign G.tail) = j := by
    unfold j
    rw [descentSignAt_marked,unmark_sig,hu]
    rfl
  refine ⟨generator G.tail, Set.mem_iUnion.mpr ⟨_,_,ht,hy,rfl,rfl⟩,?_⟩
  rw [lift_generator,push,he,generator,generator]
  apply congrArg (fun x : MarkedPoint ↦ Finsupp.single x (1 : ℤ))
  rw [marked_T_iff,mark_tail_iff]
  exact ⟨hh.symm,rfl⟩

/-- (11.27) includes all source signatures at once. -/
theorem marked_bijOn (hm : γ = .C ∨ γ = .M) (hp : Partition false xs) :
    Set.BijOn (lift J xs) (source (ordinary γ) xs) (markedFibre (ordinary γ) xs (target xs)) :=
  ⟨fun _ ↦ lift_mem J hm hp,(lift_injective J xs).injOn,fun _ ↦ lift_preimage J hm⟩

/-- An integral isomorphism onto the target span, extended over all signatures. -/
theorem span_image (hm : γ = .C ∨ γ = .M) (hp : Partition false xs) :
    (Submodule.span ℤ (source (ordinary γ) xs)).map (lift J xs) =
      fibreSpan (ordinary γ) xs (target xs) := by
  rw [Submodule.map_span,(marked_bijOn J hm hp).image_eq]
  rfl

def signedLift (xs : DualPart) : SYD.Cycle →ₗ[ℤ] SYD.Cycle :=
  Finsupp.lmapDomain ℤ ℤ (Augment.signedPoint (pair xs))

theorem signedLift_injective (xs : DualPart) : Function.Injective (signedLift xs) :=
  Finsupp.mapDomain_injective (Augment.signedPoint_injective _)

theorem signedLift_basis (xs : DualPart) (F : SYD) :
    signedLift xs (basis F) = basis (pair xs :: F) := by
  rw [signedLift,basis,basis,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
    Augment.signedPoint_eq]

theorem forget_lift (xs : DualPart) (v : MarkedCycle) :
    forget (lift J xs v) = signedLift xs (forget v) := by
  suffices forget.comp (lift J xs) = (signedLift xs).comp forget from
    LinearMap.congr_fun this v
  apply ext_on_generators
  intro E
  rw [LinearMap.comp_apply,LinearMap.comp_apply,lift_generator,forget_generator,
    forget_generator,signedLift_basis,push,unmark_T,unmark_cons,abs_int]

/-- (11.28) is the induced map on signed basis elements. -/
theorem signed_bijOn (hm : γ = .C ∨ γ = .M) (hp : Partition false xs) :
    Set.BijOn (signedLift xs) (signedSource (ordinary γ) xs)
      (Quaternionic.Fibre (ordinary γ) xs (target xs)) := by
  refine ⟨?_,(signedLift_injective xs).injOn,?_⟩
  · intro u hu
    obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hu
    have hv : putMarks u ∈ source (ordinary γ) xs := Set.mem_iUnion.mpr ⟨q,putMarks_mem hq⟩
    have he := forget_mem (lift_mem γ.cmExponent hm hp hv)
    rwa [forget_lift,forget_putMarks] at he
  · intro u hu
    obtain ⟨v,hv,he⟩ := lift_preimage γ.cmExponent hm (putMarks_mem hu)
    obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hv
    refine ⟨forget v,Set.mem_iUnion.mpr ⟨q,forget_mem hq⟩,?_⟩
    rw [← forget_lift γ.cmExponent,he,forget_putMarks]

end BMSZ.Orbit.MYD.FirstPrimitive
