import UltimateL_WoodinIssue30Paired
/-!
# Issue 30: a ground graph continues to lift the finite plates

The forced path and the chart witness need not lie in the ground.
Every node, natural length and component of a ground finite plate
does lie there, by fullness alone.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


variable {N : Structure.{0}} (ZN : N.Models ZF) (k : FullMap M N)

set_option maxHeartbeats 900000 in
theorem issue30_lift_image {w S T J Y : M.Domain} (lift : Issue30LetterLift Z w S T J Y) :
    Issue30LetterLift ZN (k.map w) (k.map S) (k.map T) (k.map J) (k.map Y) := by
  have back := @image_entry_pull_l M N (ZF.modelsKP Z) ZN.1 k.map k.inj k.full
  have push := image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  refine ⟨⟨issue30_relation_image Z ZN k lift.fn.1,?_⟩,?_⟩
  · intro a b c ab ac
    obtain ⟨i,j,ij,rfl,rfl⟩ := back ab
    obtain ⟨i',l,il,eq,rfl⟩ := back ac
    obtain rfl := k.inj eq
    exact congrArg k.map (lift.fn.2 _ _ _ ij il)
  · intro t ts n nw x r A R F pack width
    obtain ⟨u,us,rfl⟩ := (k.full _ _).mp ts
    obtain ⟨m,mw,rfl⟩ := (k.full _ _).mp nw
    obtain ⟨x',r',A',R',F',old,rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_pull Z ZN k pack
    obtain ⟨s,b,st,pb,move⟩ := lift.node u us m mw x' r' A' R' F' old
      (issue30_width_pull Z ZN k width)
    refine ⟨k.map s,k.map b,k.mem.mpr st,issue30_pack_image k pb,?_⟩
    intro i α ia
    obtain ⟨j,a,ja,rfl,rfl⟩ := back ia
    obtain ⟨l,ly,al,jl⟩ := move _ _ ja
    exact ⟨k.map l,k.mem.mpr ly,(push _ _ _).mp al,(push _ _ _).mp jl⟩

#print axioms issue30_lift_image
end UltimateL.Intro.WeakCollapse
