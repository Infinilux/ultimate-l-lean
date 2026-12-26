import ColumnLCFDSourceFiniteTuple
import ColumnLCFDCoordAnchor
import ColumnLCFDSourceGXIntersection
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF LargeCardinal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 12000000
section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)
variable (E:LocalStrongSourceExt Z q p S w d T0 lcfd_extender_tests)

/-- Common anchor for *all* coordinates of any actual finite support,
    including the internally empty support. This uses one native
    countable family, so no external finite bound on n is assumed. -/
theorem principal_anchor_common {R x p':M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d) (good2:Good 2 S w d T0 p)
    (so':Ob_d p' S) (do'':Ob_d p' d) (old:Ob_d p' p)
    (good1:Good 1 S w d T0 p') (space:Fseq_space_d I w w T0)
    {c n a f F Test:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c E.base.θ) (kc:(hb_model_l Z q).mem E.base.T.κ c)
    (nw:(hb_model_l Z q).mem n E.base.v) (na:Fn0_d n E.base.T.κ a)
    (fr:(hb_model_l Z q).mem f E.base.B) (rank:LCTupleRank C E.base.D c f F)
    (asub:(hb_model_l Z q).MemberSubset a F) (fo:Ob_d p' f.val) (ao:Ob_d p' a.val)
    (large:StrongStageLarge Z E.base c Test):
    ∃j,(hb_model_l Z q).mem j E.base.T.len∧(hb_model_l Z q).mem j Test∧
      ∃s:StampedStage C E.base.T.Q E.base.θ E.base.B E.base.T.P E.base.T.F E.base.T.H E.base.T.len E.base.T.κ j,
      ∃F',LCTupleRank C E.base.D s.c f F'∧(hb_model_l Z q).MemberSubset a F':=by
  have hZF:(hb_model_l Z q).Models ZF:=W
  have hKP:=ZF.modelsKP hZF
  have hZFC:(hb_model_l Z q).Models ZFC:=C
  obtain ⟨P,pow⟩:=ZF.exists_powerSet W E.base.T.len
  obtainₛ (point) A,af,ar:=⟪i∈n ↦ B∈P | LCCoordAnchor(E.base.D,E.base.T.H,E.base.T.len,f,a,i,B)⟫ using I0
  case value =>
    intro i in'
    obtain ⟨B,br⟩:=coord_anchor_exists C E.base.D E.base.T.H E.base.T.len f a i
    exact ⟨B,(pow B).mpr (fun j jb=>((br j).mp jb).1),br,fun B' br'=>W.1.eq_of_same_members _ _ fun j=>(br j).trans (br' j).symm⟩
  have allB i B (in':(hb_model_l Z q).mem i n) (ib:Rd_entry_d i B A):StrongStageLarge Z E.base c B:=by
    obtain ⟨α,ak,ia⟩:=na.2.1 i in'
    have ac:=(E.base.hart.1.mem ct).transitive E.base.T.κ kc α ak
    obtain ⟨fc,Sel,pC,fcr,sc,sf,scalar,pc,gc⟩:=strong_source_good_rank Z E.base real ord xr deg pair so do'
      (ob_parameter_l Z p) ct ac 1 good2
    have io:=((E.base.real.1.isOrdinal hKP).mem nw).mem in'
    obtain ⟨B',br',bo⟩:=coord_anchor_od Z E real ord xr deg pair so' do'' old io fo ao
    have br:=((ar i B).mp ib).2
    obtain rfl:=W.1.eq_of_same_members B B' fun j=>(br j).trans (br' j).symm
    obtain ⟨V,pay,det⟩:=strong_source_det Z E.base real ord xr deg pair so' do'' old good1 space ct bo
    exact coord_anchor_large Z E ct nw na ia asub fr rank fcr scalar br' pay det
  obtain ⟨B0,bl,br⟩:=strong_tuple_compare_large Z E ct fr fr rank rank
  obtain ⟨m,B,mw,bf,end'⟩:=ZF.fseq_end_exists_l I0 W E.base.real.1 nw af ((pow B0).mpr bl.1)
  obtain ⟨Y,yr,sub⟩:=full_tuple_exists C E.base.real.1 mw (fn0_of_function_l hKP bf) ((pow Test).mpr large.1)
  have read i B' (iy:Rd_entry_d i B' Y):StrongStageLarge Z E.base c B':=by
    rcases ((yr.2 i B').mp iy).2 with ⟨_,ib⟩|⟨_,eq⟩
    · rcases (Fseq_end_d.entries_l I0 W.1 end' af.2.1 i B').mp ib with ia|⟨rfl,rfl⟩
      · exact allB i B' (af.input_mem_of_pairMember ia) ia
      · exact bl
    · exact (W.1.eq_of_same_members _ _ eq).symm ▸ large
  obtain ⟨j,jj,all⟩:=source_gx_counted_intersection Z E.base ct yr.1.1
    (fun i iw=>by obtain ⟨v,vc,iv⟩:=yr.1.2.2 i iw;exact ⟨v,iv⟩)
    (fun i B iw ib=>read i B ib)
  have carry {A B i v:(hb_model_l Z q).Domain} (sub:(hb_model_l Z q).MemberSubset A B) (iv:Rd_entry_d i v A):Rd_entry_d i v B:=by
    obtain ⟨t,tp,tA⟩:=iv;exact ⟨t,tp,sub t tA⟩
  have nB:Rd_entry_d n B0 B:=(Fseq_end_d.entries_l I0 W.1 end' af.2.1 ..).mpr (.inr ⟨rfl,rfl⟩)
  have jB:=all n B0 nw (carry sub nB)
  have jTest:=all m Test mw ((yr.2 m Test).mpr ⟨mw,.inr ⟨fun h=>KP.mem_irrefl_d hKP m h,fun _=>Iff.rfl⟩⟩)
  obtain ⟨s⟩:=E.base.T.stage j jj
  obtain ⟨F',G',rank',grank',cmp⟩:=br j jB s
  refine ⟨j,jj,jTest,s,F',rank',?_⟩
  intro t ta
  obtain ⟨i,in',α,ak,ti⟩:=na.1 t ta
  obtain ⟨B',bp,ib⟩:=af.2.2 i in'
  have iw:=(E.base.real.1.isOrdinal hKP).transitive n nw i in'
  have jB':=(all i B' iw (carry sub (carry (Fseq_end_d.subset_l I0 end') ib)))
  obtain ⟨F'',α',rF,ia',iF''⟩:=(coord_anchor_read C E.base.T jj s ((ar i B').mp ib).2).mp jB'
  obtain rfl:=strong_tuple_unique Z E rank' rF
  obtain rfl:=na.2.2 i in' α ak α' (na.bound_l ia').2 ⟨t,ti,ta⟩ ia'
  obtain ⟨u,up,uf⟩:=iF''
  exact (kpair_unique_l L W.1 up ti) ▸ uf
end
#print axioms principal_anchor_common
end UltimateL.RouteCol.LCFD
