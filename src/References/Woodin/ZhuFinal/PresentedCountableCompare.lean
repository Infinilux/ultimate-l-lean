import PresentedCountableValue
import UltimateL_WoodinGHPointDigits
import UltimateL_WoodinGHAnchorPresentation
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2400000

theorem counted_pc_digit {w R θ z i:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (th:Theta J R θ)
    (zw:M.mem z w) {u:M.Domain→M.Domain} (name:GhRealName (M:=M) w u):
    GhPointclass Z w R θ (fun x=>Rd_entry_d z i (u x)) := by
  apply gh_pc_subst Z real ad dc th name (h:=fun x=>Rd_entry_d z i x)
  obtainₛ A,get:=⟪x∈R | rd_entry0_sat_l(z,i,x)⟫
  apply gh_pc_closed Z real ad dc th (gh_pc_unconditional_top Z real ad dc th) (A:=A)
  · intro x xf
    exact (get x).trans (and_iff_right ((real.2 x).mpr (fn0_function_l K xf)))
  intro x xf lim
  obtain ⟨n,nw,h⟩:=gh_named_digit Z real (gh_real_id Z real) xf zw
  obtain ⟨v,vf,near,m⟩:=lim n nw
  exact (h v vf near i).mpr m

set_predicate SameIndexComparison / sameIndexComparison_m (w z S N i t) in M using Z, Z.1, J :=
  ⟪∃ p q u v x y a b,GhSplit(w,t,p,q)∧GhSplit(w,p,u,x)∧GhSplit(w,q,v,y)∧
    rd_entry0_sat_l(z,i,u)∧rd_entry0_sat_l(z,i,v)∧
    IndexedNormValue(S,N,i,x,a)∧IndexedNormValue(S,N,i,y,b)∧a∈b⟫

theorem same_index_read {w R θ κ S N z i η F Y:M.Domain}
    (real:Baire_d J w R) (sf:M.IsSetFunctionFromTo J S w κ)
    (ns:CountableNorms Z w R θ S N) (row:IndexedNormRow Z w R θ S N i η F Y)
    {l r:M.Domain→M.Domain} (co:GhCoordinates (M:=M) w l r)
    (spl:∀ t,Fn0_d w w t→GhSplit Z w t (l t) (r t)) :
    ∀ t,Fn0_d w w t→(SameIndexComparison Z w z S N i t↔
      Rd_entry_d z i (l (l t))∧Rd_entry_d z i (l (r t))∧GhRankLt (M:=M) η F (r (l t)) (r (r t))) := by
  intro t tf
  have pF:=co.1.2.2 t tf
  have qF:=co.2.1.2.2 t tf
  have vr (x a:M.Domain):IndexedNormValue (M:=M) S N i x a↔Rd_entry_d x a F:=indexed_value_read Z sf ns row
  constructor
  · rintro ⟨p,q,u,v,x,y,a,b,hs,hp,hq,zi,zj,xa,yb,ab⟩
    obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 (spl t tf) hs
    obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 (spl _ pF) hp
    obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 (spl _ qF) hq
    have va:=(vr _ _).mp xa
    have vb:=(vr _ _).mp yb
    exact ⟨zi,zj,a,row.fn.output_mem_of_pairMember va,va,b,row.fn.output_mem_of_pairMember vb,vb,ab⟩
  · rintro ⟨zi,zj,a,_,xa,b,_,yb,ab⟩
    exact ⟨l t,r t,l (l t),l (r t),r (l t),r (r t),a,b,spl t tf,spl _ pF,spl _ qF,
      zi,zj,(vr _ _).mpr xa,(vr _ _).mpr yb,ab⟩

theorem same_index_pc {w R θ κ S N z i:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (th:Theta J R θ)
    (sf:M.IsSetFunctionFromTo J S w κ)
    (ns:CountableNorms Z w R θ S N) (zw:M.mem z w) (iw:M.mem i w)
    {l r:M.Domain→M.Domain} (co:GhCoordinates (M:=M) w l r)
    (spl:∀ t,Fn0_d w w t→GhSplit Z w t (l t) (r t)) :
    GhPointclass Z w R θ (SameIndexComparison Z w z S N i) := by
  obtain ⟨η,F,Y,row⟩:=indexed_norm_row Z sf ns iw
  have rr {x} (xf:Fn0_d w w x):M.mem x R:=(real.2 x).mpr (fn0_function_l K xf)
  have cmp : GhBinaryTest Z w R θ (GhRankLt (M:=M) η F) := by
    apply gh_pc_binary Z real ad dc th co
    exact ⟨Y,row.pres,fun t tf=>row.test t (rr tf) (l t) (rr (co.1.2.2 t tf))
      (r t) (rr (co.2.1.2.2 t tf)) (spl t tf)⟩
  have tagp:=counted_pc_digit Z real ad dc th (i:=i) zw (gh_real_comp Z real co.1 co.1)
  have tagq:=counted_pc_digit Z real ad dc th (i:=i) zw (gh_real_comp Z real co.1 co.2.1)
  have body:=cmp (gh_real_comp Z real co.2.1 co.1) (gh_real_comp Z real co.2.1 co.2.1)
  exact gh_pc_congr Z (gh_pc_and Z real ad dc th tagp (gh_pc_and Z real ad dc th tagq body))
    (fun t tf=>(same_index_read Z real sf ns row co spl t tf).symm)

theorem same_index_union {w R θ κ S N z:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (th:Theta J R θ)
    (sf:M.IsSetFunctionFromTo J S w κ)
    (ns:CountableNorms Z w R θ S N) (zw:M.mem z w)
    {l r:M.Domain→M.Domain} (co:GhCoordinates (M:=M) w l r)
    (spl:∀ t,Fn0_d w w t→GhSplit Z w t (l t) (r t)) :
    GhPointclass Z w R θ (fun t=>∃ i,M.mem i w∧SameIndexComparison Z w z S N i t) := by
  obtainₛ P,un:=⟪w ∪ R⟫
  obtainₛ W,_rel,wr:=⟪i, t ∈ P | i∈w∧t∈R∧SameIndexComparison(w,z,S,N,i,t)⟫ using J
  have pc:=gh_pc_union Z real (gh_countable_union Z real ad dc th) (W:=W) (by
    intro i iw
    apply gh_pc_congr Z (same_index_pc Z real ad dc th sf ns zw iw co spl)
    intro t tf
    have tr:=(real.2 t).mpr (fn0_function_l K tf)
    exact ⟨fun h=>(wr i t).mpr ⟨(un i).mpr (.inl iw),(un t).mpr (.inr tr),iw,tr,h⟩,
      fun h=>((wr i t).mp h).2.2.2.2⟩)
  apply gh_pc_congr Z pc
  intro t tf
  have tr:=(real.2 t).mpr (fn0_function_l K tf)
  exact ⟨fun ⟨i,iw,it⟩=>⟨i,iw,((wr i t).mp it).2.2.2.2⟩,fun ⟨i,iw,h⟩=>
    ⟨i,iw,(wr i t).mpr ⟨(un i).mpr (.inl iw),(un t).mpr (.inr tr),iw,tr,h⟩⟩⟩

#print axioms same_index_read
#print axioms same_index_pc
#print axioms same_index_union
end UltimateL.RouteUniform
