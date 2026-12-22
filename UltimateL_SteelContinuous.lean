import UltimateL_Intro_GameClosed

/-! Continuous preimages in the topology definition of UB. Prefixes
are finite in the model. The neighborhood induction uses separation
in that model even when its natural numbers are nonstandard. -/
namespace UltimateL.Sealing.Reduction
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro UltimateL.Intro.Wadge
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w R X T f h A B : M.Domain}

set_predicate Initial / initial_m (n x y) in M :=
  ⟪∀ k ∈ n, ∀ j, rd_entry0_sat_l(k,j,x) → rd_entry0_sat_l(k,j,y)⟫

/-- Each output coordinate is decided locally by an input prefix. -/
def Map (w R h : M.Domain) : Prop :=
  Fn0_d (M := M) R R h ∧
  ∀ x, M.mem x R → ∀ y, M.mem y R → Rd_entry_d (M := M) x y h →
    ∀ i, M.mem i w → ∃ n, M.mem n w ∧
      ∀ u, M.mem u R → ∀ v, M.mem v R → Rd_entry_d (M := M) u v h →
        Initial (M := M) n x u → MatchAt (M := M) i y v

def Reduces (w R A B : M.Domain) : Prop :=
  ∃ h, Map (M := M) w R h ∧ ∀ x, M.mem x R → ∀ y, M.mem y R →
    Rd_entry_d (M := M) x y h → (M.mem x A ↔ M.mem y B)

set_predicate Neighborhood / neighborhood_m (R T f a x n) in M :=
  ⟪∃ U ∈ T, a ∈ U ∧ ∀ b ∈ U, ∀ y ∈ R, rd_entry0_sat_l(b,y,f) → Initial(n,x,y)⟫

theorem neighborhood (real : Baire_d I w R) (top : Topology (M := M) X T)
    (cont : Continuous (M := M) w R X T f)
    {a x} (ha : M.mem a X) (hx : M.mem x R) (ax : Rd_entry_d (M := M) a x f) :
    ∀ n, M.mem n w → Neighborhood (M := M) R T f a x n := by
  apply real.1.induction (Neighborhood (M := M) R T f a x)
  · obtainₛ D,hd := ⟪n ∈ w | Neighborhood(R,T,f,a,x,n)⟫
    exact ⟨D,hd⟩
  · intro e empty
    exact ⟨X,top.1.1,ha,fun _ _ _ _ _ i hi => (empty i hi).elim⟩
  · intro n hn ih m nm
    obtain ⟨U,hu,au,law⟩ := ih
    have fx := (real.2 x).mp hx
    obtain ⟨j,hj,nj⟩ := fx.2.2 n hn
    obtain ⟨V,hv,op⟩ := cont.2 n hn j hj
    obtain ⟨D,hd,inter⟩ := top.1.2.2 U hu V hv
    refine ⟨D,hd,(inter a ha).mpr ⟨au,(op a ha).mpr ⟨x,hx,ax,nj⟩⟩,?_⟩
    intro b hb y hy byf k hk l kl
    have bx := top.1.2.1 D hd b hb
    obtain ⟨bu,bv⟩ := (inter b bx).mp hb
    rcases (nm k).mp hk with lt | eq
    · exact law b bu y hy byf k lt l kl
    obtain rfl := Z.1.eq_of_same_members k n eq
    obtain ⟨z,hz,bz,kj⟩ := (op b bx).mp bv
    obtain rfl := cont.1.2.2 b bx y hy z hz byf bz
    exact fx.1.2 k j l nj kl ▸ kj

set_option maxHeartbeats 600000 in
theorem compose (real : Baire_d I w R) (top : Topology (M := M) X T)
    (cont : Continuous (M := M) w R X T f) (map : Map (M := M) w R h) :
    ∃ g, Continuous (M := M) w R X T g ∧
      ∀ a x y, Rd_entry_d (M := M) a x f → Rd_entry_d (M := M) a y g →
        Rd_entry_d (M := M) x y h := by
  have ff := fn0_function_l (ZF.modelsKP Z) cont.1
  have fh := fn0_function_l (ZF.modelsKP Z) map.1
  obtainₛ g,fg,law := ⟪a ∈ X ↦ y ∈ R | y ∈ R ∧ ∃ x ∈ R,
    rd_entry0_sat_l(a,x,f) ∧ rd_entry0_sat_l(x,y,h)⟫ using I
  case total =>
    intro a ha
    obtain ⟨x,hx,ax⟩ := ff.2.2 a ha
    obtain ⟨y,hy,xy⟩ := fh.2.2 x hx
    exact ⟨y,hy,x,hx,ax,xy⟩
  case unique =>
    rintro a _ y z ⟨_,x,_,ax,xy⟩ ⟨_,u,_,au,uz⟩
    obtain rfl := ff.1.2 a x u ax au
    exact fh.1.2 x y z xy uz
  have read a x y (ax : Rd_entry_d (M := M) a x f) (ay : Rd_entry_d (M := M) a y g) :
      Rd_entry_d (M := M) x y h := by
    obtain ⟨_,_,u,_,au,uy⟩ := (law a y).mp ay
    exact ff.1.2 a u x au ax ▸ uy
  refine ⟨g,⟨fn0_of_function_l _ fg,?_⟩,read⟩
  intro i hi j hj
  obtainₛ S,hs := ⟪U ∈ T | ∀ b ∈ U, ∃ v ∈ R,
    rd_entry0_sat_l(b,v,g) ∧ rd_entry0_sat_l(i,j,v)⟫
  obtain ⟨V,hv,op⟩ := top.2 S (fun U hu => ((hs U).mp hu).1)
  refine ⟨V,hv,fun a ha => (op a ha).trans ?_⟩
  constructor
  · rintro ⟨U,hu,au⟩
    exact ((hs U).mp hu).2 a au
  · rintro ⟨y,hy,ay,ij⟩
    obtain ⟨x,hx,ax⟩ := ff.2.2 a ha
    obtain ⟨n,hn,decide⟩ := map.2 x hx y hy (read a x y ax ay) i hi
    obtain ⟨U,hu,au,near⟩ := neighborhood Z real top cont ha hx ax n hn
    refine ⟨U,(hs U).mpr ⟨hu,?_⟩,au⟩
    intro b hb
    have bx := top.1.2.1 U hu b hb
    obtain ⟨u,hu',bu⟩ := ff.2.2 b bx
    obtain ⟨v,hv',bv⟩ := fg.2.2 b bx
    exact ⟨v,hv',bv,decide u hu' v hv' (read b u v bu bv) (near b hb u hu' bu) j ij⟩

theorem ub_preimage (real : Baire_d I w R) (ub : UniversalBaire (M := M) w R B)
    (red : Reduces (M := M) w R A B) : UniversalBaire (M := M) w R A := by
  obtain ⟨h,map,eq⟩ := red
  intro X T f top cont
  obtain ⟨g,cg,read⟩ := compose Z real top cont map
  obtain ⟨F,dense,U,hu,law⟩ := ub X T g top cg
  refine ⟨F,dense,U,hu,fun a ha res => (law a ha res).trans ?_⟩
  constructor
  · rintro ⟨y,hy,ay,yb⟩
    obtain ⟨x,hx,ax⟩ := cont.1.2.1 a ha
    exact ⟨x,hx,ax,(eq x hx y hy (read a x y ax ay)).mpr yb⟩
  · rintro ⟨x,hx,ax,xa⟩
    obtain ⟨y,hy,ay⟩ := cg.1.2.1 a ha
    exact ⟨y,hy,ay,(eq x hx y hy (read a x y ax ay)).mp xa⟩

#print axioms ub_preimage
end UltimateL.Sealing.Reduction
