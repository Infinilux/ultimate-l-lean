import UltimateL_SteelApprox

/-! Comparison of adjacent levels by ordinal-valued functions.
A single support X may contain all finite levels as disjoint subsets.
A projection can be extended arbitrarily away from its active level. -/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality
universe u v
variable {M : Structure.{u}} {D : Structure.{v}}

set_predicate Lower / lower_m (p f h x) in M :=
  ⟪∃ y u v, rd_entry0_sat_l(x,y,p) ∧ rd_entry0_sat_l(y,u,f) ∧
    rd_entry0_sat_l(x,v,h) ∧ v ∈ u⟫

set_predicate Drops / drops_m (ν p f h) in M :=
  ⟪∃ A ∈ ν, ∀ x ∈ A, Lower(p,f,h,x)⟫

set_predicate Agree / agree_m (ν f h) in M :=
  ⟪∃ A ∈ ν, ∀ x ∈ A, ∃ y, rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(x,y,h)⟫

def Projects (ν ρ p : M.Domain) : Prop :=
  ∀ B, M.mem B ν → ∃ L, M.mem L ρ ∧ ∀ x, M.mem x L →
    ∃ y, M.mem y B ∧ Rd_entry_d (M := M) x y p

theorem unique_edge {X Y F x y z : M.Domain} (f : Fn0_d (M := M) X Y F)
    (xy : Rd_entry_d (M := M) x y F) (xz : Rd_entry_d (M := M) x z F) : y = z :=
  f.2.2 _ (f.bound_l xy).1 _ (f.bound_l xy).2 _ (f.bound_l xz).2 xy xz

theorem replace_drop {ν ρ p X Y f h b c : M.Domain}
    (ultra : FilterZF.Maximal_d (ℳ := M) X ρ)
    (proj : Projects (M := M) ν ρ p) (fp : Fn0_d (M := M) X X p)
    (ff : Fn0_d (M := M) X Y f) (fh : Fn0_d (M := M) X Y h)
    (ab : Agree (M := M) ν f b) (ac : Agree (M := M) ρ h c)
    (drop : Drops (M := M) ρ p f h) : Drops (M := M) ρ p b c := by
  obtain ⟨A,ha,onA⟩ := ab
  obtain ⟨B,hb,onB⟩ := ac
  obtain ⟨C,hc,onC⟩ := drop
  obtain ⟨L,hl,onL⟩ := proj A ha
  obtain ⟨R,hr,rl,rb⟩ := ultra.1.2.2.2 L B hl hb
  obtain ⟨T,ht,tr,tc⟩ := ultra.1.2.2.2 R C hr hc
  refine ⟨T,ht,fun x hx => ?_⟩
  obtain ⟨y,u,v,xy,yu,xv,vu⟩ := onC x (tc x hx)
  obtain ⟨z,hz,xz⟩ := onL x (rl x (tr x hx))
  obtain ⟨r,yr,br⟩ := onA y (unique_edge fp xz xy ▸ hz)
  obtain ⟨s,xs,cs⟩ := onB x (rb x (tr x hx))
  exact ⟨y,u,v,xy,unique_edge ff yr yu ▸ br,unique_edge fh xs xv ▸ cs,vu⟩

theorem agree_old (e : FullMap M D) {ν f : D.Domain} {X Y h A : M.Domain}
    (fn : Fn0_d (M := M) X Y h) (ax : M.MemberSubset A X) (large : D.mem (e.map A) ν)
    (match' : ∀ x, M.mem x A → ∀ y, Rd_entry_d (M := M) x y h →
      Rd_entry_d (M := D) (e.map x) (e.map y) f) : Agree (M := D) ν f (e.map h) := by
  refine ⟨_,large,fun t ht => ?_⟩
  obtain ⟨x,hx,rfl⟩ := (e.full _ _).mp ht
  obtain ⟨y,_,xy⟩ := fn.2.1 x (ax x hx)
  exact ⟨_,match' x hx y xy,mapped_edge e xy⟩

theorem read_edge (e : FullMap M D) {X Y F x : M.Domain} {v : D.Domain}
    (f : Fn0_d (M := M) X Y F) (edge : Rd_entry_d (M := D) (e.map x) v (e.map F)) :
    ∃ y, Rd_entry_d (M := M) x y F ∧ e.map y = v := by
  obtain ⟨p,k,hp⟩ := edge
  obtain ⟨z,hz,rfl⟩ := (e.full _ _).mp hp
  obtain ⟨u,_,y,_,pair⟩ := f.1 z hz
  obtain ⟨eq,ey⟩ := kpair_injective_l D (image_kpair_l (N := D) e.map e.full pair) k
  have a := e.inj eq
  subst u
  exact ⟨y,⟨z,pair,hz⟩,ey⟩

variable (Z : M.Models ZF)
include Z in
theorem trace_drop (e : FullMap M D) {ρ : D.Domain} {X Y μ p f h : M.Domain}
    (tr : OldTrace e X μ ρ) (ultra : FilterZF.Maximal_d (ℳ := D) (e.map X) ρ)
    (fp : Fn0_d (M := M) X X p) (ff : Fn0_d (M := M) X Y f) (fh : Fn0_d (M := M) X Y h)
    (drop : Drops (M := D) ρ (e.map p) (e.map f) (e.map h)) :
    Drops (M := M) μ p f h := by
  obtain ⟨A,ha,read⟩ := drop
  obtainₛ B,hb := ⟪x ∈ X | Lower(p,f,h,x)⟫
  have bx : M.MemberSubset B X := fun x hx => ((hb x).mp hx).1
  refine ⟨B,(tr B).mpr ⟨bx,ultra.1.2.2.1 A _ ha ?_ (mapped_sub e bx)⟩,
    fun x hx => ((hb x).mp hx).2⟩
  intro t ht
  obtain ⟨x,hx,rfl⟩ := (e.full X _).mp (ultra.1.1 A ha t ht)
  obtain ⟨y,u,v,xy,yu,xv,vu⟩ := read _ ht
  obtain ⟨b,xb,rfl⟩ := read_edge e fp xy
  obtain ⟨r,br,rfl⟩ := read_edge e ff yu
  obtain ⟨s,xs,rfl⟩ := read_edge e fh xv
  exact e.mem.mpr ((hb x).mpr ⟨hx,b,r,s,xb,br,xs,e.mem.mp vu⟩)

variable (Z' : D.Models ZF) (j : M.Domain → D.Domain) (el : Elementary j)
include Z Z' el

theorem lift_drop {μ p f h : M.Domain} (d : Drops (M := M) μ p f h) :
    Drops (M := D) (j μ) (j p) (j f) (j h) := by
  let r : Env M 4 := ⟨fun i => [μ,p,f,h].get i,fun _ => μ⟩
  exact (drops_sat_l Z'.1 (image_env_l j r) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
    ((el _ (drops_m_freeClosed _ _ _ _ rfl rfl rfl rfl) r).mp
      ((drops_sat_l Z.1 r (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr d))

theorem lift_fn {X Y f : M.Domain} (h : Fn0_d (M := M) X Y f) :
    Fn0_d (M := D) (j X) (j Y) (j f) := by
  let r : Env M 3 := ⟨fun i => [X,Y,f].get i,fun _ => X⟩
  exact (fn0_sat_l Z'.1 (image_env_l j r) (.bound 0) (.bound 1) (.bound 2)).mp
    ((el _ (fn0_m_freeClosed _ _ _ rfl rfl rfl) r).mp
      ((fn0_sat_l Z.1 r (.bound 0) (.bound 1) (.bound 2)).mpr h))

theorem lift_edge {x y f : M.Domain} (h : Rd_entry_d (M := M) x y f) :
    Rd_entry_d (M := D) (j x) (j y) (j f) := by
  let r : Env M 3 := ⟨fun i => [x,y,f].get i,fun _ => x⟩
  exact (rd_entry0_sat_l Z'.1 (image_env_l j r) (.bound 0) (.bound 1) (.bound 2)).mp
    ((el _ (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl) r).mp
      ((rd_entry0_sat_l Z.1 r (.bound 0) (.bound 1) (.bound 2)).mpr h))

end UltimateL.Sealing.Measure
