import CombUnipotent.AC.Partners

/-! # Transport of the twisted quotient between joint points

We use the same construction for the action at a fixed point and for a
change of point. On the quotient the result depends only on the target
element and the two endpoints.
-/

noncomputable section
namespace BMSZ.AC.Joint
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}

variable {i : (orbitRanks Q ys).points} {j : (orbitRanks P xs).points}
  {f f' f'' : W →ₗ[ℂ] V} {g g' : At s i} {k k' : H}
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {ρ : At s i →* Module.End ℂ X} {σ : At s i →* Module.End ℂ Y}

def Sends (s : Cover G Q) (t : Cover H P) (f f' : W →ₗ[ℂ] V) (g : G) (k : H) : Prop :=
  ∀ v, s.rep g (f v) = f' (t.rep k v)

section
omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
variable {a b : G}

theorem Sends.inverse (h : Sends s t f f' a k) : Sends s t f' f a⁻¹ k⁻¹ := by
  intro v
  rw [map_inv,map_inv]
  apply (s.rep a).symm_apply_eq.mpr
  rw [h]
  exact congrArg f' ((t.rep k).apply_symm_apply v).symm

theorem Sends.mul (h : Sends s t f' f'' a k) (h' : Sends s t f f' b k') :
    Sends s t f f'' (a*b) (k*k') := by
  intro v
  rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,h',h]

theorem Sends.diff (h : Sends s t f f' a k) (h' : Sends s t f f' b k) :
    a*b⁻¹ ∈ s.stabilizer f' := by
  have e := h.mul h'.inverse
  rw [mul_inv_cancel] at e
  intro v
  rw [e,map_one]
  rfl

theorem Sends.conj (h : Sends s t f f' a k) (hb : b ∈ s.stabilizer f) :
    a*b*a⁻¹ ∈ s.stabilizer f' := by
  have w : Sends s t f f b 1 := s.stabilizer_matches t ⟨b,hb⟩
  have v := h.mul w
  rw [mul_one] at v
  exact v.diff h

end

omit [FiniteDimensional ℂ W]

abbrev Space (ρ : At s i →* Module.End ℂ X) (f : W →ₗ[ℂ] V) :=
  X ⧸ diffs s (s.stabilizer f) ρ

abbrev quot (ρ : At s i →* Module.End ℂ X) (f : W →ₗ[ℂ] V) :=
  (diffs s (s.stabilizer f) ρ).mkQ

def scaled (t : Cover H P) (ρ : At s i →* Module.End ℂ X) (g : At s i) (k : H) :=
  (t.vacuum k * s.vacuum g.val) • ρ g

theorem scaled_mul (t : Cover H P) (ρ : At s i →* Module.End ℂ X)
    (g g' : At s i) (k k' : H) (x : X) :
    scaled t ρ g k (scaled t ρ g' k' x) = scaled t ρ (g*g') (k*k') x := by
  simp only [scaled,LinearMap.smul_apply,map_smul,smul_smul,Subgroup.coe_mul,
    map_mul,mul_apply_eq_comp]
  congr 1
  ring

theorem scaled_one (t : Cover H P) (ρ : At s i →* Module.End ℂ X) (x : X) :
    scaled t ρ 1 1 x = x := by
  rw [scaled,Subgroup.coe_one,map_one,map_one,map_one,one_mul,one_smul]
  rfl

theorem scaled_kernel (t : Cover H P) (ρ : At s i →* Module.End ℂ X)
    (hg : g.val ∈ s.stabilizer f) (x : X) :
    scaled t ρ g 1 x - x ∈ diffs s (s.stabilizer f) ρ := by
  rw [scaled,map_one,one_mul]
  exact diff _ _ _ hg _

theorem stable (ρ : At s i →* Module.End ℂ X) (h : Sends s t f f' g.val k) :
    diffs s (s.stabilizer f) ρ ≤
      (diffs s (s.stabilizer f') ρ).comap (scaled t ρ g k) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,x,rfl⟩
  apply Submodule.mem_comap.mpr
  have he : s.vacuum a.val • ρ a x = scaled t ρ a 1 x := by
    rw [scaled,map_one,one_mul,LinearMap.smul_apply]
  rw [map_sub,he,scaled_mul,mul_one]
  have v := scaled_kernel t ρ (g := g*a*g⁻¹) (f := f') (h.conj ha) (scaled t ρ g k x)
  rwa [scaled_mul,one_mul,inv_mul_cancel_right] at v

def transport (ρ : At s i →* Module.End ℂ X) (h : Sends s t f f' g.val k) :
    Space ρ f →ₗ[ℂ] Space ρ f' :=
  Submodule.mapQ _ _ (scaled t ρ g k) (stable ρ h)

theorem transport_apply (ρ : At s i →* Module.End ℂ X)
    (h : Sends s t f f' g.val k) (x : X) :
    transport ρ h (quot ρ f x) = quot ρ f' (scaled t ρ g k x) := rfl

theorem transport_mul (ρ : At s i →* Module.End ℂ X)
    (h : Sends s t f' f'' g.val k) (h' : Sends s t f f' g'.val k') (x : Space ρ f) :
    transport ρ h (transport ρ h' x) =
      transport ρ (g := g*g') (h.mul h') x := by
  obtain ⟨x,rfl⟩ := (diffs _ _ _).mkQ_surjective x
  rw [transport_apply,transport_apply,transport_apply,scaled_mul]

/-- Dependence only on endpoints and the target element. -/
theorem transport_eq (ρ : At s i →* Module.End ℂ X) (h : Sends s t f f' g.val k)
    (h' : Sends s t f f' g'.val k') (he : k = k') :
    transport ρ h = transport ρ h' := by
  subst k'
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := (diffs s (s.stabilizer f) ρ).mkQ_surjective x
  rw [transport_apply,transport_apply]
  apply (Submodule.Quotient.eq _).mpr
  have v := scaled_kernel t ρ (g := g*g'⁻¹) (f := f') (h.diff h') (scaled t ρ g' k x)
  rwa [scaled_mul,one_mul,inv_mul_cancel_right] at v

theorem transport_id (t : Cover H P) (ρ : At s i →* Module.End ℂ X)
    (h : Sends s t f f g.val k) (he : k = 1) (x : Space ρ f) : transport ρ h x = x := by
  have h₁ : Sends s t f f (1 : At s i).val 1 := matches_one s t f
  rw [transport_eq ρ h (g' := 1) h₁ he]
  obtain ⟨x,rfl⟩ := (diffs s (s.stabilizer f) ρ).mkQ_surjective x
  exact congrArg (quot ρ f) (scaled_one t ρ x)

def equivalence (ρ : At s i →* Module.End ℂ X) (h : Sends s t f f' g.val k) :
    Space ρ f ≃ₗ[ℂ] Space ρ f' where
  toLinearMap := transport ρ h
  invFun := transport ρ (g := g⁻¹) h.inverse
  left_inv x :=
    (transport_mul ρ (g := g⁻¹) h.inverse h x).trans
      (transport_id t ρ _ (inv_mul_cancel _) x)
  right_inv x :=
    (transport_mul ρ (g' := g⁻¹) h h.inverse x).trans
      (transport_id t ρ _ (mul_inv_cancel _) x)

end BMSZ.AC.Joint
