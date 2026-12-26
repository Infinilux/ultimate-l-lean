import UltimateL_WoodinGHInfinitaryRelabel
import UltimateL_RelativeTrace
import YesMetaZFC.Model.Forcing.Ground.CheckPool

/-! Uniform compression of the retained Boolean graph in the internal
model of ZF. All closures and well-foundedness arguments are internal. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)
local_alias "J" => kp_pair_l (ZF.modelsKP W)

set_predicate GhBooleanRowHit / ghBooleanRowHit_m (X H L B q x i) in M using Z.1, I :=
  ⟪∃ V, bsem_sat_l(X,H,L,B,x,V) ∧ ∃ u ∈ V, rd_entry0_sat_l(i,u,q)⟫

set_predicate GhBooleanRowFirst / ghBooleanRowFirst_m (X H L B q x i) in M using Z, Z.1, I :=
  ⟪GhBooleanRowHit(X,H,L,B,q,x,i) ∧ ∀ j ∈ i, ¬ GhBooleanRowHit(X,H,L,B,q,x,j)⟫

theorem gh_infinitary_row_hit {X H L B q x i u V δ ν : M.Domain}
    (wf : Wf_rel_d X H) (fq : M.IsSetFunctionFromTo I q δ ν) (iu : Rd_entry_d i u q)
    (ev : Bsem_d I X H L B x V) :
    GhBooleanRowHit Z X H L B q x i ↔ M.mem u V := by
  refine ⟨?_,fun uv => ⟨V,ev,u,uv,iu⟩⟩
  rintro ⟨Y,ey,t,ty,it⟩
  obtain ⟨_,_,un⟩ := bsem_exists_unique_l I Z wf L B x
  obtain rfl := (un V ev).trans (un Y ey).symm
  exact fq.1.2 i t u it iu ▸ ty

include Z W in
theorem gh_infinitary_reflect {ν S X H L B : N.Domain}
    (g : GhSmallDiagram (M:=M) (e.map ν) (e.map S) (e.map X) (e.map H) (e.map L) (e.map B)) :
    GhSmallDiagram (M:=N) ν S X H L B := by
  have sub := @image_subset_iff_l N M e.map e.inj e.full
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  refine ⟨(sub ..).mp g.nodes,?_,(sub ..).mp g.neg,?_,?_⟩
  · intro t th
    obtain ⟨v,vx,u,ux,p⟩ := g.edges _ (e.mem.mpr th)
    obtain ⟨a,b,pr,rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full p
    exact ⟨a,e.mem.mp vx,b,e.mem.mp ux,pr⟩
  · intro t tb
    obtain ⟨v,vx,u,us,p⟩ := g.labels _ (e.mem.mpr tb)
    obtain ⟨a,b,pr,rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full p
    exact ⟨a,e.mem.mp vx,b,e.mem.mp us,pr⟩
  · rintro Y yx ⟨u,uy⟩
    obtain ⟨v,vy,min⟩ := g.wf _ ((sub ..).mpr yx) ⟨_,e.mem.mpr uy⟩
    obtain ⟨a,ay,rfl⟩ := (e.full Y v).mp vy
    exact ⟨a,ay,fun b by' ba => min _ (e.mem.mpr by') ((entry b a H).mp ba)⟩

/-- Every internal truth assignment is sent to the actual ambient
truth assignment. The two powersets of the vertex space need not agree. -/
theorem gh_infinitary_eval_up {X H L B x V : N.Domain}
    (ev : Bsem_d J X H L B x V) :
    Bsem_d I (e.map X) (e.map H) (e.map L) (e.map B) (e.map x) (e.map V) := by
  obtain ⟨A,U,la,lu,vs,step⟩ := ev
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have pull := @image_entry_pull_l N M (ZF.modelsKP W) Z.1 e.map e.inj e.full
  refine ⟨e.map A,e.map U,?_,?_,(image_subset_iff_l e.map e.inj e.full).mpr vs,?_⟩
  · intro t
    constructor
    · intro ta
      obtain ⟨a,aa,rfl⟩ := (e.full A t).mp ta
      obtain ⟨ax,s,as',sx⟩ := (la a).mp aa
      exact ⟨e.mem.mpr ax,_,(entry a s B).mp as',(image_subset_iff_l e.map e.inj e.full).mpr sx⟩
    · rintro ⟨tx,s,ts,sx⟩
      obtain ⟨a,b,ab,rfl,rfl⟩ := pull ts
      exact e.mem.mpr ((la a).mpr ⟨e.mem.mp tx,b,ab,(image_subset_iff_l e.map e.inj e.full).mp sx⟩)
  · intro t
    constructor
    · intro tu
      obtain ⟨a,au,rfl⟩ := (e.full U t).mp tu
      obtain ⟨ax,nl,nb⟩ := (lu a).mp au
      refine ⟨e.mem.mpr ax,fun al => nl (e.mem.mp al),?_⟩
      rintro ⟨s,as'⟩
      obtain ⟨b,c,bc,eq,_⟩ := pull as'
      exact nb ⟨c,e.inj eq ▸ bc⟩
    · rintro ⟨tx,nl,nb⟩
      obtain ⟨a,ax,rfl⟩ := (e.full X t).mp tx
      exact e.mem.mpr ((lu a).mpr ⟨ax,fun al => nl (e.mem.mpr al),fun ⟨s,as'⟩ =>
        nb ⟨_,(entry a s B).mp as'⟩⟩)
  · intro t tx
    obtain ⟨a,ax,rfl⟩ := (e.full X t).mp tx
    refine e.mem.trans ((step a ax).trans (or_congr e.mem.symm (or_congr
      (and_congr e.mem.symm ?_) (and_congr e.mem.symm ?_))))
    · constructor
      · intro no u ux ua uv
        obtain ⟨b,bx,rfl⟩ := (e.full X u).mp ux
        exact no b bx ((entry b a H).mpr ua) (e.mem.mp uv)
      · exact fun no b bx ba bv => no _ (e.mem.mpr bx) ((entry b a H).mp ba) (e.mem.mpr bv)
    · constructor
      · rintro ⟨b,bx,ba,bv⟩
        exact ⟨_,e.mem.mpr bx,(entry b a H).mp ba,e.mem.mpr bv⟩
      · rintro ⟨u,ux,ua,uv⟩
        obtain ⟨b,bx,rfl⟩ := (e.full X u).mp ux
        exact ⟨b,bx,(entry b a H).mpr ua,e.mem.mp uv⟩

theorem gh_infinitary_hit_iff {X H L B q : N.Domain} (wf : Wf_rel_d X H)
    (wf' : Wf_rel_d (e.map X) (e.map H)) (x i : N.Domain) :
    GhBooleanRowHit W X H L B q x i ↔
      GhBooleanRowHit Z (e.map X) (e.map H) (e.map L) (e.map B) (e.map q) (e.map x) (e.map i) := by
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  constructor
  · rintro ⟨V,ev,u,uv,iu⟩
    exact ⟨_,gh_infinitary_eval_up Z W e ev,_,e.mem.mpr uv,(entry i u q).mp iu⟩
  · rintro ⟨Y,ey,v,vy,iv⟩
    obtain ⟨V,ev,_⟩ := bsem_exists_unique_l J W wf L B x
    obtain ⟨_,_,un⟩ := bsem_exists_unique_l I Z wf' (e.map L) (e.map B) (e.map x)
    obtain rfl := (un Y ey).trans (un _ (gh_infinitary_eval_up Z W e ev)).symm
    obtain ⟨u,uv,rfl⟩ := (e.full V v).mp vy
    exact ⟨V,ev,u,uv,(entry i u q).mpr iv⟩

#print axioms gh_infinitary_reflect
#print axioms gh_infinitary_eval_up
#print axioms gh_infinitary_hit_iff
end UltimateL.Intro.RankMarker
