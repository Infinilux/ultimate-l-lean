import UltimateL_WoodinGHReadyRealTable
import UltimateL_WoodinGHSelectedLimit
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Intro.Wadge
variable {w R A B S β T F P U C D c d x y : M.Domain}
variable {b : UltimateL.Intro.Wadge.Basis M} (basis : b.Valid Z R)

/- The graph test for a real-coded continuous self-map is bounded:
only reals, finite sequences and the coding basis are quantified over.
A closed graph alone would not imply continuity on Baire space. -/

set_predicate GhReadyMap / ghReadyMap_m (w R F U V E d c) in M :=
  ⟪(∀ x ∈ R, ∃ y ∈ R, Decodes(w,F,U,V,E,d,c,x,y,y)) ∧
    (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, Decodes(w,F,U,V,E,d,c,x,y,y) →
      Decodes(w,F,U,V,E,d,c,x,z,z) → y ⊆ z) ∧
    (∀ x ∈ R, ∀ y ∈ R, Decodes(w,F,U,V,E,d,c,x,y,y) → ∀ s ∈ F, s ⊆ y →
      ∃ t ∈ F, t ⊆ x ∧ ∀ u ∈ R, ∀ v ∈ R, Decodes(w,F,U,V,E,d,c,u,v,v) → t ⊆ u → s ⊆ v)⟫

theorem ghReadyMap_delta {n} (w R F U V E d c : Term n) :
    (ghReadyMap_m w R F U V E d c).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (decodes_delta ..))) <|
    .conj (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (decodes_delta ..) (.imp (decodes_delta ..) (.atom ..)))))) <|
    .forallMem _ <| .forallMem _ <| .imp (decodes_delta ..) <| .forallMem _ <| .imp (.atom ..) <|
      .existsMem _ <| .conj (.atom ..) <| .forallMem _ <| .forallMem _ <|
      .imp (decodes_delta ..) <| .imp (.atom ..) (.atom ..)

def GhGoodMapCode (b : UltimateL.Intro.Wadge.Basis M) (R c : M.Domain) :=
  GhReadyMap (M:=M) b.w R b.T b.U b.V b.E b.d c

include Z in
set_option maxHeartbeats 1800000 in
theorem gh_good_map_graph (good : GhGoodMapCode b R c) :
    ∃ h, Cont_d J b.T R h ∧ ∀ x, M.mem x R → ∀ y, M.mem y R →
      (Read b c x y y ↔ Rd_entry_d x y h) := by
  let w := b.w
  let F := b.T
  let U := b.U
  let V := b.V
  let E := b.E
  let d := b.d
  obtainₛ h,fn,law := ⟪x ∈ R ↦ y ∈ R | y ∈ R ∧ Decodes(w,F,U,V,E,d,c,x,y,y)⟫ using J
  case total => exact good.1
  case unique =>
    intro x xr y z r s
    exact Z.1.eq_of_same_members y z (fun i =>
      ⟨good.2.1 x xr y r.1 z s.1 r.2 s.2 i,good.2.1 x xr z s.1 y r.1 s.2 r.2 i⟩)
  have test x (xr : M.mem x R) y (yr : M.mem y R) : Read b c x y y ↔ Rd_entry_d x y h :=
    ⟨fun rd => (law _ _).mpr ⟨xr,yr,rd⟩,fun xy => ((law _ _).mp xy).2.2⟩
  refine ⟨h,⟨fn,?_⟩,test⟩
  intro x y s xy sf sy
  obtain ⟨xr,yr,rd⟩ := (law _ _).mp xy
  obtain ⟨t,tf,tx,h⟩ := good.2.2 x xr y yr rd s sf sy
  refine ⟨t,tf,tx,?_⟩
  intro u v uv
  obtain ⟨ur,vr,rd'⟩ := (law _ _).mp uv
  exact h u ur v vr rd'

include basis in
set_option maxHeartbeats 1800000 in
theorem gh_good_map_code {h : M.Domain} (cont : Cont_d J b.T R h) :
    ∃ c, M.mem c R ∧ GhGoodMapCode b R c ∧ ∀ x, M.mem x R → ∀ y, M.mem y R →
      (Read b c x y y ↔ Rd_entry_d x y h) := by
  obtain ⟨c,cr,read⟩ := continuous_baire_graph_real_code Z basis cont
  have law x xr y yr := read x xr y yr y yr
  refine ⟨c,cr,⟨?_,?_,?_⟩,law⟩
  · intro x xr
    obtain ⟨y,yr,xy⟩ := cont.1.2.2 x xr
    exact ⟨y,yr,(law x xr y yr).mpr xy⟩
  · intro x xr y yr z zr ry rz
    obtain rfl := cont.1.1.2 x y z ((law x xr y yr).mp ry) ((law x xr z zr).mp rz)
    exact fun _ p => p
  · intro x xr y yr rd s sf sy
    obtain ⟨t,tf,tx,m⟩ := cont.2 x y s ((law x xr y yr).mp rd) sf sy
    exact ⟨t,tf,tx,fun u ur v vr r => m u v ((law u ur v vr).mp r)⟩

#print axioms gh_good_map_graph
#print axioms gh_good_map_code

end UltimateL.Intro.RankMarker
