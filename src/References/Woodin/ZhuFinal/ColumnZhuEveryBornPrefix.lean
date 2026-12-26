import ColumnZhuCheckedBornTailSign
import ColumnZhuRpNonzero
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure
variable {M Y:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6500000

/-- Actual receipt of a nonempty bounded native birth prefix, its
literal last Woodin, exact generic and query real.  The upper map
commutes with every ground value. -/
structure ZhuBornPrefixReceipt (w lam η P R:M.Domain) (G:M.Domain→Prop)
    (u:FullMap M Y)(y:Y.Domain) where
  n:M.Domain
  i:M.Domain
  κ:M.Domain
  C:M.Domain
  S:M.Domain
  b:M.Domain
  nw:M.mem n w
  iw:M.mem i w
  succ:M.SuccessorOf n i
  last:Rd_entry_d i κ η
  κl:M.mem κ lam
  card:M.IsUncountableCardinal I w κ
  bound:∀j δ,M.mem j n→Rd_entry_d j δ η→M.MemberSubset δ κ
  stage:Fp_stage_d Z w η n C S b
  g:Generic_d M C S C (fun p=>M.mem p C∧G p)
  j:FullMap M (extension_l M Z C S C (fun p=>M.mem p C∧G p))
  ground:∀a,Gval_d M C S C (fun p=>M.mem p C∧G p) a (j.map a)
  e:FullMap (extension_l M Z C S C (fun p=>M.mem p C∧G p)) Y
  comm:∀a,e.map (j.map a)=u.map a
  x:(extension_l M Z C S C (fun p=>M.mem p C∧G p)).Domain
  xr:Fn0_d (j.map w) (j.map w) x
  xy:e.map x=y

/-- EVERY actual symmetric real has an actual nonempty bounded birth
prefix in the very same native product generic. This includes
ground reals via the genuine zero-prefix padding theorem. -/
theorem zhu_every_Rstar_born_prefix
    {w lam η U P R r:M.Domain}
    (hw:M.IsOmega w)(heights:M.IsSetFunctionFromTo I η w U)
    (inc:∀i j κ δ,M.mem i j→Rd_entry_d i κ η→Rd_entry_d j δ η→M.mem κ δ)
    (below:∀i δ,Rd_entry_d i δ η→M.mem δ lam)
    (wood:∀i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (prod:Fp_product_d Z w η P R)(rp:Rp_name_d Z w η P r)
    {G:M.Domain→Prop}(gen:Generic_d M P R P G)
    (t:FullMap (extension_l M Z P R P G) Y)(onto:Function.Surjective t.map)
    (u:FullMap M Y)
    (comm:∀a v,Gval_d M P R P G a v→t.map v=u.map a)
    {R0:(extension_l M Z P R P G).Domain}{Rstar y:Y.Domain}
    (rv:Qval_d M P R P G r R0)(same:t.map R0=Rstar)
    (yr:Y.mem y Rstar):
    Nonempty (ZhuBornPrefixReceipt CM w lam η P R G u y):=by
  obtain ⟨x,xy⟩:=onto y
  have xr0:(extension_l M Z P R P G).mem x R0:=t.mem.mp (xy.symm ▸ same.symm ▸ yr)
  obtain ⟨R1,r1,rpRead⟩:=rp.value_l Z hw heights prod gen
  have eq:R1=R0:=qval_unique_l r1 rv
  subst R1
  have xv:Rp_value_d Z w η P R G x:=(rpRead x).mp xr0
  obtain ⟨o,empty,ow⟩:=hw.1.1
  obtain ⟨one,succ,onew⟩:=hw.1.2 o ow
  obtain ⟨n,C,S,b,nw,ne,stage,j0,j0g,τ,v,vv,xv,vr⟩:=
    (zhu_Rp_nonzero_iff Z hw empty onew succ heights prod gen).mp xv
  have nonempty:∃i,M.mem i n:=Classical.byContradiction fun h=>ne
    (Z.1.eq_of_same_members n o (fun z=>⟨fun h0=>(h ⟨z,h0⟩).elim,fun h0=>(empty _ h0).elim⟩))
  obtain ⟨i,iw,ni⟩:=hw.exists_predecessor_of_mem_of_nonempty Z nw nonempty
  obtain ⟨κ,_,last⟩:=heights.2.2 i iw
  have κl:=below i κ last
  have wd:=wood i κ last
  obtain ⟨ω0,V0,hw0,ww,reg,_,_,_⟩:=wd
  have card:M.IsUncountableCardinal I w κ:=⟨reg.isCardinal,hw0.eq_l Z.1 hw ▸ ww⟩
  have bound j δ (jn:M.mem j n) (jd:Rd_entry_d j δ η):M.MemberSubset δ κ:=by
    rcases (ni j).mp jn with h|h
    · exact reg.isCardinal.1.transitive.memberSubset (inc j i δ κ h jd last)
    · have eq:j=i:=Z.1.eq_of_same_members j i h
      subst j
      have eq':δ=κ:=heights.1.2 i δ κ jd last
      exact eq' ▸ fun _ h=>h
  obtain ⟨g,e0,ei,ef,values,gvalues⟩:=stage.stage.extension_l Z prod hw nw heights gen
  let Q:=extension_l M Z C S C (fun p=>M.mem p C∧G p)
  let O:=stage.stage.order_l Z
  obtain ⟨c,cg⟩:=g.inhabited
  obtain ⟨k,kc,kf,ki⟩:=check_map_l O Z g cg
  let j:FullMap M Q:=⟨k,ki,kf⟩
  have ground a:Gval_d M C S C (fun p=>M.mem p C∧G p) a (j.map a):=
    (gval_check_map_l O Z g cg k kc a (k a)).mpr rfl
  have jeq:j0=j.map:=funext fun a=>(j0g a).unique_l O Z g (ground a)
  let e:FullMap Q Y:=(⟨e0,ei,ef⟩:FullMap Q (extension_l M Z P R P G)).composed t
  have ec a:e.map (j.map a)=u.map a:=comm a _ (gvalues a _ (ground a))
  have sameX:e.map v=y:= (congrArg t.map (qval_unique_l (values v τ vv) xv)).trans xy
  exact ⟨{n:=n,i:=i,κ:=κ,C:=C,S:=S,b:=b,nw:=nw,iw:=iw,succ:=ni,last:=last,κl:=κl,card:=card,bound:=bound,stage:=stage,g:=g,j:=j,ground:=ground,e:=e,comm:=ec,x:=v,xr:=jeq ▸ vr,xy:=sameX}⟩

#print axioms zhu_every_Rstar_born_prefix
end UltimateL.RouteCol
