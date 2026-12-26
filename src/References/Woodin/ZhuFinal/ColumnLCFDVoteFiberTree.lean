import ColumnLCFDVoteRankedFIP
import ColumnFixedShoTreeDown
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF LargeCardinal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {N L:Structure.{0}} (V:N.Models ZFC) (C:L.Models ZFC)
local_alias "ZN" => ZFC.models_zf_l V
local_alias "ZL" => ZFC.models_zf_l C
local_alias "KN" => ZF.modelsKP ZN
local_alias "KL" => ZF.modelsKP ZL
local_alias "IN" => kp_pair_l KN
local_alias "IL" => kp_pair_l KL
set_option maxHeartbeats 6000000
theorem prefix_unique {n κ f b b':L.Domain}
    (ff:L.IsSetFunction IL f) (bf:Fn0_d n κ b) (bf':Fn0_d n κ b')
    (bs:L.MemberSubset b f) (bs':L.MemberSubset b' f):b=b':=by
  apply bf.ext_l ZL.1 bf'
  intro i hi
  obtain ⟨α,_,ia⟩:=bf.2.1 i hi
  obtain ⟨β,_,ib⟩:=bf'.2.1 i hi
  obtain ⟨r,rp,rb⟩:=ia
  obtain ⟨s,sp,sb⟩:=ib
  obtain rfl:=ff.2 i α β ⟨r,rp,bs r rb⟩ ⟨s,sp,bs' s sb⟩
  exact ⟨α,⟨r,rp,rb⟩,⟨s,sp,sb⟩⟩
/-- Actual old tree of all finite sequences whose every prefix
belongs to its designated level. This is not the union of
individually compatible levels. -/
theorem vote_fiber_tree {w κ S H:N.Domain}
    (_hw:N.IsOmega w) (_space:Fseq_space_d IN w κ S):
    ∃T,Tree_d S T∧∀t,N.mem t T↔N.mem t S∧
      ∀n,N.mem n w→∀b,N.mem b S→Fn0_d n κ b→N.MemberSubset b t→
        ∃A,Rd_entry_d n A H∧N.mem b A:=by
  obtainₛ T,tr:=⟪t∈S | ∀n∈w,∀b∈S,Fn0_d(n,κ,b)→b⊆t→∃A,rd_entry0_sat_l(n,A,H)∧b∈A⟫
  exact ⟨T,⟨fun t tt=>((tr t).mp tt).1,fun t tt s ss sub=>(tr s).mpr ⟨ss,fun n nw b bs bf bt=>((tr t).mp tt).2 n nw b bs bf (fun r rb=>sub r (bt r rb))⟩⟩,tr⟩
include C in
theorem vote_fiber_branch_down (e:FullMap N L) {w κ S H:N.Domain}
    (hw:N.IsOmega w) (dc:Dc_d IN w) (space:Fseq_space_d IN w κ S)
    (hf:Ef_levels_d w κ H)
    {f:L.Domain} (fiber:Ef_fiber_d (e.map w) (e.map κ) (e.map H) f):
    ∃g,Ef_fiber_d w κ H g:=by
  obtain ⟨T,tree,tr⟩:=vote_fiber_tree V (H:=H) hw space
  have hw':L.IsOmega (e.map w):=image_omega_kp_l e.map e.inj e.full ZN KL hw
  have space':Fseq_space_d IL (e.map w) (e.map κ) (e.map S):=image_fseq_l ZN ZL e.map e.inj e.full hw hw' space
  have imagefn {n b:N.Domain}:(Fn0_d n κ b↔Fn0_d (e.map n) (e.map κ) (e.map b)):=by
    constructor
    · intro h
      exact fn0_of_function_l KL (image_function_l (hEN:=ZL.1) (hPN:=KP.exists_pair KL) e.map e.inj e.full (fn0_function_l KN h))
    · intro h
      exact fn0_of_function_l KN (function_down ZL ZN e (fn0_function_l KL h))
  have ent n A:=image_entry_iff_l e.map e.inj e.full (KP.exists_pair KN) ZL.1 n A H
  obtain ⟨P,HP⟩:=hf.1
  have Hrel: N.IsSetRelation IN H:=(fn0_function_l KN HP).1.1
  have ff:=fn0_function_l KL fiber.1
  have br:Branch_d (e.map S) (e.map T) f:=by
    intro t ts tf
    obtain ⟨t0,tS,rfl⟩:=(e.full S t).mp ts
    apply e.mem.mpr ((tr t0).mpr ⟨tS,?_⟩)
    intro n nw b bs bf sub
    obtain ⟨A,b',na,b'A,b'f,b's⟩:=fiber.2 (e.map n) (e.mem.mpr nw)
    have bff:(L.MemberSubset (e.map b) f):=fun x xb=>tf x ((image_subset_iff_l e.map e.inj e.full).mpr sub x xb)
    have eq:=prefix_unique C ff.1 (imagefn.mp bf) b'f bff b's
    obtain ⟨n0,A0,_,ne,rfl⟩:=(image_entries_l e.map e.full Hrel (e.map n) A).mp na
    obtain rfl:=e.inj ne
    exact ⟨A0,(ent n0 A0).mpr na,e.mem.mp (eq.symm ▸ b'A)⟩
  obtain ⟨g,gf,gb⟩:=fixed_tree_branch_down ZN ZL e hw dc space tree ff br
  refine ⟨g,fn0_of_function_l KN gf,?_⟩
  intro n nw
  obtain ⟨b,rest⟩:=ZF.exists_restriction ZN IN g n
  have sub:N.MemberSubset n w:=(hw.isOrdinal KN).transitive.memberSubset nw
  have bf:Fn0_d n κ b:=fn0_of_function_l KN (rest.isSetFunctionFromTo gf sub)
  have bs:N.mem b S:=(space b).mpr ⟨n,nw,fn0_function_l KN bf⟩
  have bg:N.MemberSubset b g:=by
    intro u ub
    obtain ⟨i,α,up⟩:=rest.1 u ub
    obtain ⟨r,rp,rg⟩:=((rest.2 i α).mp ⟨u,up,ub⟩).2
    exact kpair_unique_l N ZN.1 rp up ▸ rg
  have bt:=gb b bs bg
  obtain ⟨A,na,bA⟩:=((tr b).mp bt).2 n nw b bs bf (fun _ h=>h)
  exact ⟨A,b,na,bA,bf,bg⟩
#print axioms vote_fiber_branch_down
end UltimateL.RouteCol.LCFD


