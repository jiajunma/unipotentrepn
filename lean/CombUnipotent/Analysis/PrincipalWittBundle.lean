import CombUnipotent.Analysis.PrincipalWittIwasawa

/-! # Closedness of AN and assembly of the matrix chart -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Three
open Real

def extract (g : G) : RootSpace :=
  ((log (√(datum.dot (g u) (g u))), (g last).2.1),(g last).2.2.1.re * (g last).1.1.re)

theorem g_cont (v : Space) : Continuous (fun g : G ↦ g v) :=
  continuous_subtypeVal.fst.clm_apply continuous_const

theorem extract_cont : Continuous extract := by
  have he := datum.energy_cont.comp (g_cont u)
  have hp (g : G) : √(datum.dot (g u) (g u)) ≠ 0 := by
    have hu : g u ≠ 0 := fun h ↦ u_ne (datum.injective g (h.trans (datum.zero_apply g).symm))
    exact (sqrt_pos.mpr (datum.pos _ hu)).ne'
  have hc := g_cont last
  exact ((he.sqrt.log hp).prodMk hc.snd.fst).prodMk
    ((Complex.continuous_re.comp hc.snd.snd.fst).mul
      (Complex.continuous_re.comp hc.fst.fst))

theorem extract_param (p : RootSpace) : extract (param p) = p := by
  obtain ⟨⟨t,x⟩,z⟩ := p
  have hu : param ((t,x),z) u = exp t • u := by
    rw [matrix,u,first_fixed]
    simp [diagonal,first]
  have hz := congrArg Prod.snd (recover t x z)
  rw [extract,hu,datum.dot_smul,u_unit,mul_one,sqrt_sq (exp_pos _).le,log_exp,matrix]
  change ((t,(diagonal t (n x z last)).2.1),_) = _
  rw [show (diagonal t (n x z last)).2.1 = x from congrArg
    (fun y : RootSpace ↦ y.1.2) (recover t x z)]
  exact Prod.ext rfl hz

theorem closed_B : IsClosed (B : Set G) := by
  have he : (B : Set G) = {g | param (extract g) = g} := by
    ext g
    constructor
    · rintro ⟨p,rfl⟩
      exact congrArg param (extract_param p)
    · intro h
      exact ⟨extract g,h⟩
  rw [he]
  exact isClosed_eq (continuous_param.comp extract_cont) continuous_id

instance : LocallyCompactSpace B := closed_B.locallyCompactSpace

def standard : G →* (Space →ₗ[ℝ] Space) where
  toFun g := g.val.1.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

def data : Data B K where
  act := standard
  compact := compact
  faithful := by
    intro a b h
    apply Subtype.ext
    exact datum.ext fun x ↦ LinearMap.congr_fun h x
  orbit := (g_cont last).comp continuous_subtypeVal
  param p := ⟨param p,p,rfl⟩
  onto := by
    rintro ⟨g,⟨p,rfl⟩⟩
    exact ⟨p,rfl⟩
  cont := continuous_param.subtype_mk _
  matrix _ _ _ _ := rfl
  closed := closed_B
  factor := factor

abbrev radial := data.matrices.roots.radial

theorem K_preserves (k : K) (x y : Space) :
    form (data.act k x) (data.act k y) = form x y := preserves k.val _ _

theorem decomposition (g : G) :
    ∃ k l : K, g = k * data.matrices.frame.a (radial g) * l := by
  obtain ⟨r,k,l,hr,h⟩ := kak g
  have he : radial g = r := data.matrices.radial_of_kak K_preserves
    (k := k) (l := l) hr h
  exact ⟨k,l,by rw [he];exact h⟩

end BMSZ.Analysis.Principal.Model.Witt.Three
