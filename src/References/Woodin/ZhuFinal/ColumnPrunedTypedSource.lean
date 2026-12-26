import ColumnPrunedHODSource
import UBBooleanOrdinalSource

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000

theorem pruned_normalize_sem {U G C L G' C' L' x V:M.Domain}
    (edges:∀b a,M.mem b U→M.mem a U→(Rd_entry_d b a G↔Rd_entry_d b a G'))
    (neg:∀a,M.mem a U→(M.mem a C↔M.mem a C'))
    (labs:∀a t,M.mem a U→(Rd_entry_d a t L↔Rd_entry_d a t L')):
    Bsem_d J U G C L x V↔Bsem_d J U G' C' L' x V:=by
  have lit a (au:M.mem a U):Blit_d J L x a↔Blit_d J L' x a:=by
    exact exists_congr fun t=>and_congr (labs a t au) Iff.rfl
  have uni a (au:M.mem a U):Buni_d J C L a↔Buni_d J C' L' a:=by
    exact and_congr (not_congr (neg a au)) (not_congr (exists_congr fun t=>labs a t au))
  have child a (au:M.mem a U):
      (∃ b,M.mem b U∧Rd_entry_d b a G∧M.mem b V)↔
      ∃ b,M.mem b U∧Rd_entry_d b a G'∧M.mem b V:=by
    exact exists_congr fun b=>and_congr_right fun bu=>and_congr (edges b a bu au) Iff.rfl
  have nochild a (au:M.mem a U):
      (∀b,M.mem b U→Rd_entry_d b a G→¬M.mem b V)↔
      ∀b,M.mem b U→Rd_entry_d b a G'→¬M.mem b V:=by
    exact forall_congr' fun b=>imp_congr_right fun bu=>imp_congr (edges b a bu au) Iff.rfl
  constructor
  · rintro ⟨P,Q,pr,qr,vs,step⟩
    refine ⟨P,Q,fun a=>(pr a).trans (and_congr_right fun au=>lit a au),
      fun a=>(qr a).trans (and_congr_right fun au=>uni a au),vs,?_⟩
    intro a au
    refine (step a au).trans ?_
    simp only [Br_step_d]
    exact or_congr Iff.rfl (or_congr (and_congr (neg a au) (nochild a au)) (and_congr Iff.rfl (child a au)))
  · rintro ⟨P,Q,pr,qr,vs,step⟩
    refine ⟨P,Q,fun a=>(pr a).trans (and_congr_right fun au=>(lit a au).symm),
      fun a=>(qr a).trans (and_congr_right fun au=>(uni a au).symm),vs,?_⟩
    intro a au
    refine (step a au).trans ?_
    simp only [Br_step_d]
    exact or_congr Iff.rfl (or_congr (and_congr (neg a au).symm (nochild a au).symm)
      (and_congr Iff.rfl (child a au).symm))

/-- Normalize the actual pruned diagram into strictly typed relations
without altering any real's truth at any node. -/
theorem pruned_typed_source {w R κ U E C L Q:M.Domain}
    (_hw:M.IsOmega w) (oκ:M.IsOrdinal κ) (uκ:M.MemberSubset U κ)
    (wf:Wf_rel_d U E) (words:Fseq_space_d J w w Q)
    (labs:∀p t,Rd_entry_d p t L→M.mem t Q):
    ∃G C' L', Wf_rel_d U G∧M.MemberSubset C' U∧PairTyped (M:=M) κ G∧
      LabelTyped (M:=M) w κ L'∧
      (∀b a,Rd_entry_d b a G↔M.mem a U∧∃x,M.mem x R∧GhFirstBooleanChild Z U E C L a b x)∧
      (∀x,M.mem x R→∀V,Bsem_d J U E C L x V↔Bsem_d J U G C' L' x V):=by
  obtain ⟨G0,gwell,gr,transfer,_⟩:=gh_infinitary_boolean_prune Z oκ uκ wf (R:=R) (N:=C) (F:=L)
  obtainₛ X,xp:=⟪U × U⟫ using J
  obtainₛ G,gcut:=⟪p∈X | ∃b∈U,∃a∈U,kpair0_sat_l(p,b,a)∧rd_entry0_sat_l(b,a,G0)⟫
  have gread b a:Rd_entry_d b a G↔Rd_entry_d b a G0:=by
    constructor
    · rintro ⟨p,ba,pg⟩
      obtain ⟨_,b',_,a',_,ba',h⟩:=(gcut p).mp pg
      obtain ⟨rfl,rfl⟩:=kpair_injective_l M ba ba'
      exact h
    · intro ba
      obtain ⟨au,_,_,first⟩:=(gr b a).mp ba
      have bu:=first.1
      obtain ⟨p,bp⟩:=J.total b a
      exact ⟨p,bp,(gcut p).mpr ⟨(xp p).mpr ⟨b,bu,a,au,bp⟩,b,bu,a,au,bp,ba⟩⟩
  obtainₛ C',cs:=⟪p∈U | p∈C⟫
  obtainₛ Y,yp:=⟪U × Q⟫ using J
  obtainₛ L',ls:=⟪p∈Y | ∃u∈U,∃t∈Q,kpair0_sat_l(p,u,t)∧rd_entry0_sat_l(u,t,L)⟫
  have lread u t (uu:M.mem u U):Rd_entry_d u t L↔Rd_entry_d u t L':=by
    constructor
    · intro ut
      obtain ⟨p,pair⟩:=J.total u t
      have tq:=labs u t ut
      exact ⟨p,pair,(ls p).mpr ⟨(yp p).mpr ⟨u,uu,t,tq,pair⟩,u,uu,t,tq,pair,ut⟩⟩
    · rintro ⟨p,ut,pl⟩
      obtain ⟨_,u',_,t',_,ut',h⟩:=(ls p).mp pl
      obtain ⟨rfl,rfl⟩:=kpair_injective_l M ut ut'
      exact h
  refine ⟨G,C',L',?_,fun _ p=>((cs _).mp p).1,?_,?_,
    fun b a=>(gread b a).trans (gr b a),?_⟩
  · intro S su ne
    obtain ⟨a,as',min⟩:=gwell S su ne
    exact ⟨a,as',fun b bs ba=>min b bs ((gread b a).mp ba)⟩
  · intro p pg
    obtain ⟨_,b,bu,a,au,ba,_⟩:=(gcut p).mp pg
    exact ⟨b,uκ b bu,a,uκ a au,ba⟩
  · intro p pl
    obtain ⟨_,u,uu,t,tq,ut,_⟩:=(ls p).mp pl
    obtain ⟨n,nw,tf⟩:=(words t).mp tq
    exact ⟨u,uκ u uu,t,ut,n,nw,fn0_of_function_l K tf⟩
  · intro x xr V
    exact (transfer x xr V).trans (pruned_normalize_sem Z (fun b a _ _=>(gread b a).symm)
      (fun a au=>((cs a).trans (and_iff_right au)).symm) lread)

#print axioms pruned_typed_source
end UltimateL.RouteCol
