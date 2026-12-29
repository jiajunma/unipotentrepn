import CombUnipotent.AC.Transport

/-! # Target stabilizer action for an arbitrary source representation -/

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

variable (ρ) (hp : Partners s t i j f)

def chosen (k : At t j) : Module.End ℂ (Space ρ f) :=
  transport ρ (t := t) (g := (hp k).choose) (k := k.val) (hp k).choose_spec

theorem chosen_eq (u : At t j) (a : At s i) (h : Sends s t f f a.val u.val) :
    chosen ρ hp u = transport ρ (g := a) (t := t) (k := u.val) h :=
  transport_eq ρ (g := (hp u).choose) (hp u).choose_spec h rfl

def action : At t j →* Module.End ℂ (Space ρ f) where
  toFun := chosen ρ hp
  map_one' := by
    apply LinearMap.ext
    intro x
    exact transport_id t ρ (g := (hp 1).choose) (k := 1) (hp 1).choose_spec rfl x
  map_mul' a b := by
    obtain ⟨u,hu⟩ := hp a
    obtain ⟨v,hv⟩ := hp b
    rw [chosen_eq ρ hp a u hu,chosen_eq ρ hp b v hv,chosen_eq ρ hp (a*b) (u*v)
      (matches_mul hu hv)]
    have h : Sends s t f f u.val a.val := hu
    have h' : Sends s t f f v.val b.val := hv
    exact LinearMap.ext (fun x ↦ (transport_mul ρ h h' x).symm)

/-- The action formula for every lift, with both vacuum factors. -/
theorem action_apply (k : At t j) (g : At s i) (h : s.Matches t f g.val k.val) (x : X) :
    action ρ hp k (quot ρ f x) =
      (t.vacuum k.val * s.vacuum g.val) • quot ρ f (ρ g x) := by
  change chosen ρ hp k _ = _
  rw [chosen_eq ρ hp k g h]
  change quot ρ f ((t.vacuum k.val * s.vacuum g.val) • ρ g x) = _
  rw [map_smul]

theorem action_transport (hp' : Partners s t i j f') (h : Sends s t f f' g.val 1)
    (k : At t j) (x : Space ρ f) :
    equivalence ρ h (action ρ hp k x) = action ρ hp' k (equivalence ρ h x) := by
  obtain ⟨a,ha⟩ := hp k
  obtain ⟨b,hb⟩ := hp' k
  change transport ρ h (chosen ρ hp k x) = chosen ρ hp' k (transport ρ h x)
  have h₁ : Sends s t f f a.val k.val := ha
  have h₂ : Sends s t f' f' b.val k.val := hb
  rw [chosen_eq ρ hp k a h₁,chosen_eq ρ hp' k b h₂,transport_mul,transport_mul]
  exact DFunLike.congr_fun (transport_eq ρ (g := g*a) (g' := b*g) (h.mul h₁) (h₂.mul h)
    (by rw [one_mul,mul_one])) x

variable {ρ}

theorem action_map (h : X →ₗ[ℂ] Y) (he : ∀ a x, h (ρ a x) = σ a (h x))
    (m : Space ρ f →ₗ[ℂ] Space σ f) (hm : ∀ x, m (quot ρ f x) = quot σ f (h x))
    (k : At t j) (x : Space ρ f) : m (action ρ hp k x) = action σ hp k (m x) := by
  obtain ⟨x,rfl⟩ := (diffs s (s.stabilizer f) ρ).mkQ_surjective x
  obtain ⟨g,hg⟩ := hp k
  rw [action_apply ρ hp k g hg,map_smul,hm,hm,action_apply σ hp k g hg,he]

end BMSZ.AC.Joint
