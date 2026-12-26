import ColumnZhuGoodOrderPartial
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive Pmax
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
set_option maxHeartbeats 3000000

/-- If a strict predecessor rank genuinely exists, all its lower rank
values are actual ordinals. Any other collapse on a larger compatible
initial segment has the same row at each of those predecessors. No
global well-foundedness of the larger order is used. -/
theorem vp_good_rank_agree_on_lower
    {C L P D F G a:M.Domain}
    (oa:M.IsOrdinal a)
    (f:M.IsWellOrderCollapseFunction I F L C P)
    (g:M.IsWellOrderCollapseFunction I G L C D)
    (ran:M.IsRangeOf I a F)
    (pd:M.MemberSubset P D):
    ∀x u v,M.PairMember I x u F→M.PairMember I x v G→u=v:=by
  obtainₛ B,br:=⟪u ∈ a | ∃ x v,rd_entry0_sat_l(x,u,F)∧rd_entry0_sat_l(x,v,G)∧¬u=v⟫
  intro x u v xu xv
  apply Classical.byContradiction
  intro ne
  have ub : M.mem u B := (br u).mpr ⟨(ran u).mpr ⟨x,xu⟩,x,v,xu,xv,ne⟩
  obtain ⟨b,bb,min⟩:=oa.wellOrder.least B (fun b bb=>((br b).mp bb).1) ⟨u,ub⟩
  obtain ⟨_,y,c,yb,yc,bc⟩:=(br b).mp bb
  have yp: M.mem y P:=(f.2.1 y).mpr ⟨b,yb⟩
  have yd:=pd y yp
  apply bc
  apply Z.1.eq_of_same_members
  intro m
  constructor
  · intro mb
    obtain ⟨t,tp,ty,tm⟩:=(f.2.2.2 y yp b yb m).mp mb
    obtain ⟨n,tn⟩:=(g.2.1 t).mp (pd t tp)
    have mn:m=n:=by
      apply Classical.byContradiction
      intro bad
      have mB: M.mem m B:=(br m).mpr ⟨(ran m).mpr ⟨t,tm⟩,t,n,tm,tn,bad⟩
      rcases min m mB with eq|bm
      · exact KP.mem_irrefl_d K m ((Z.1.eq_of_same_members _ _ eq) ▸ mb)
      · exact KP.mem_irrefl_d K m ((oa.mem ((ran m).mpr ⟨t,tm⟩)).transitive b bm m mb)
    exact (g.2.2.2 y yd c yc m).mpr ⟨t,pd t tp,ty,mn.symm ▸ tn⟩
  · intro mc
    obtain ⟨t,td,ty,tm⟩:=(g.2.2.2 y yd c yc m).mp mc
    have tp:=f.2.2.1.2 y yp t (g.2.2.1.1 t td) ty
    obtain ⟨n,tn⟩:=(f.2.1 t).mp tp
    have nb: M.mem n b:=(f.2.2.2 y yp b yb n).mpr ⟨t,tp,ty,tn⟩
    have nm:n=m:=by
      apply Classical.byContradiction
      intro bad
      have nB: M.mem n B:=(br n).mpr ⟨(ran n).mpr ⟨t,tn⟩,t,m,tn,tm,bad⟩
      rcases min n nB with eq|bn
      · exact KP.mem_irrefl_d K n ((Z.1.eq_of_same_members _ _ eq) ▸ nb)
      · exact KP.mem_irrefl_d K n ((oa.mem ((ran n).mpr ⟨t,tn⟩)).transitive b bn n nb)
    exact nm ▸ nb

/-- Uniqueness of the real at a literal ordinal index, in a merely
linear (possibly ill-founded above that index) order. -/
theorem vp_good_true_index_unique
    {C L r s a:M.Domain}
    (oa:M.IsOrdinal a)
    (lin:M.IsSetCodedLinearOrder I L C)
    (hr:M.mem r C)(hs:M.mem s C)
    (vr:M.IsWellOrderCollapseValue I L C r a)
    (vs:M.IsWellOrderCollapseValue I L C s a):r=s:=by
  have no {x y:M.Domain} (hx:M.mem x C) (hy:M.mem y C)
      (v₁:M.IsWellOrderCollapseValue I L C x a)
      (v₂:M.IsWellOrderCollapseValue I L C y a)
      (xy:M.PairMember I x y L):False:=by
    obtain ⟨P,F,pr,f,fr⟩:=v₁
    obtain ⟨D,G,dr,g,gr⟩:=v₂
    have pd:M.MemberSubset P D:=fun t ht=>by
      obtain ⟨tc,tx⟩:=(pr t).mp ht
      exact (dr t).mpr ⟨tc,lin.2.1.2 t tc x hx y hy tx xy⟩
    have xd:M.mem x D:=(dr x).mpr ⟨hx,xy⟩
    obtain ⟨b,xb⟩:=(g.2.1 x).mp xd
    have ba:M.mem b a:=(gr b).mpr ⟨x,xb⟩
    suffices b=a from KP.mem_irrefl_d K a (this ▸ ba)
    apply Z.1.eq_of_same_members
    intro m
    constructor
    · intro mb
      obtain ⟨t,td,tx,tm⟩:=(g.2.2.2 x xd b xb m).mp mb
      have tp:M.mem t P:=(pr t).mpr ⟨g.2.2.1.1 t td,tx⟩
      obtain ⟨n,tn⟩:=(f.2.1 t).mp tp
      have nm:=vp_good_rank_agree_on_lower Z oa f g fr pd t n m tn tm
      exact nm ▸ (fr n).mpr ⟨t,tn⟩
    · intro ma
      obtain ⟨t,tm⟩:=(fr m).mp ma
      have tp: M.mem t P:=(f.2.1 t).mpr ⟨m,tm⟩
      obtain ⟨n,tn⟩:=(g.2.1 t).mp (pd t tp)
      have mn:=vp_good_rank_agree_on_lower Z oa f g fr pd t m n tm tn
      exact (g.2.2.2 x xd b xb m).mpr ⟨t,pd t tp,((pr t).mp tp).2,mn.symm ▸ tn⟩
  rcases lin.2.2 r hr s hs with eq|rs|sr
  · exact Z.1.eq_of_same_members _ _ eq
  · exact (no hr hs vr vs rs).elim
  · exact (no hs hr vs vr sr).elim

#print axioms vp_good_rank_agree_on_lower
#print axioms vp_good_true_index_unique
end UltimateL.RouteCol
