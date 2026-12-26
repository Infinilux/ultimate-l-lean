import ColumnDirectConstantRead
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2600000

/-- For every member of a literal countable transitive old anchor,
constant section collapse is exactly itself. The proof uses actual
CC on all candidate predecessors, not host-wellfounded induction. -/
theorem vp_direct_hc_constant_fixed {w D F V C U X Q h B T:M.Domain}
    (hw:M.IsOmega w) (ultra:Maximal_d (ℳ:=M) D U) (cc:FilterZF.Cc_d w D U)
    (ff:M.IsSetFunctionFromTo J F D C) (secs:RelSectionSet D F V X)
    (read:VpDirectRead U X Q h B)
    (tt:M.TransitiveSet T) (tc:M.CardinalLessOrEqual J T w)
    (cover:∀d Y,Rd_entry_d d Y F→M.MemberSubset Y V)
    (old:∀d Y,Rd_entry_d d Y F→M.MemberSubset T Y):
    ∀s f b,M.mem s T→FactorConst D s f→VpDirectValue Q h f b→b=s := by
  have sub p (pu:M.mem p U):M.MemberSubset p D:=ultra.1.1 p pu
  have constants s (st:M.mem s T):∃g c,FactorConst D s g∧VpDirectValue Q h g c:=by
    obtain ⟨d,dd⟩:=ultra.2.1 D ultra.1.2.1
    obtain ⟨Y,_,dy⟩:=ff.2.2 d dd
    have sv:=cover d Y dy s (old d Y dy s st)
    obtain ⟨g,gx,gc⟩:=vp_direct_constant_section Z sv secs (fun d Y dy=>old d Y dy s st)
    obtain ⟨c,_,cv⟩:=read.total g gx
    exact ⟨g,c,gc,cv⟩
  obtainₛ Bad,br:=⟪s∈T | ∃f∈X,∃b∈B,FactorConst(D,s,f)∧VpDirectValue(Q,h,f,b)∧b≠s⟫ using J
  intro s f b st cf bv
  apply Classical.byContradiction
  intro ne
  have bad:M.mem s Bad:=(br s).mpr ⟨st,f,(read.bounds f b bv).1,b,(read.bounds f b bv).2,cf,bv,ne⟩
  obtain ⟨u,ub,min⟩:=KP.mem_minimal_exists_d K ⟨s,bad⟩
  obtain ⟨ut,g,gx,c,cb,gc,cv,cne⟩:=(br u).mp ub
  have fixed z (zu:M.mem z u) f' b' (c':FactorConst D z f') (v':VpDirectValue Q h f' b'):b'=z:=by
    apply Classical.byContradiction
    intro nz
    exact min z ((br z).mpr ⟨tt u ut z zu,f',(read.bounds f' b' v').1,b',
      (read.bounds f' b' v').2,c',v',nz⟩) zu
  apply cne
  apply Z.1.eq_of_same_members
  intro z
  constructor
  · intro zc
    have zb:=read.trans c cb z zc
    obtain ⟨f',f'x,v'⟩:=read.onto z zb
    obtain ⟨A,au,rr⟩:=(vp_direct_member_const Z read v' cv gc sub).mp zc
    have ffn:=fn0_function_l K ((secs f').mp f'x).1
    have range d t (da:M.mem d A) (dt:Rd_entry_d d t f'):M.mem t T:=by
      obtain ⟨t',dt',tu⟩:=rr d da
      exact tt u ut t ((ffn.1.2 d t' t dt' dt) ▸ tu)
    obtain ⟨t,Y,tT,yU,ry⟩:=vp_cc_counted_constant Z hw ultra cc ffn tc au range
    obtain ⟨C,cU,cy,ca⟩:=ultra.1.2.2.2 Y A yU au
    obtain ⟨d,dc⟩:=ultra.2.1 C cU
    obtain ⟨t',dt',tu⟩:=rr d (ca d dc)
    have tu':M.mem t u:=(ffn.1.2 d t' t dt' (ry d (cy d dc))) ▸ tu
    obtain ⟨f'',b'',cf',bv'⟩:=constants t tT
    have eq: z=b'':=(vp_direct_equal_const Z read v' bv' cf' sub).mpr ⟨Y,yU,ry⟩
    exact ((eq.trans (fixed t tu' f'' b'' cf' bv')).symm) ▸ tu'
  · intro zu
    obtain ⟨f',b',cf',bv'⟩:=constants z (tt u ut z zu)
    have eq:=fixed z zu f' b' cf' bv'
    exact eq ▸ (vp_direct_member_const Z read bv' cv gc sub).mpr
      ⟨D,ultra.1.2.1,fun d dd=>⟨z,(factor_const_read Z cf' d z).mpr ⟨dd,rfl⟩,zu⟩⟩

#print axioms vp_direct_hc_constant_fixed
end UltimateL.RouteCol

