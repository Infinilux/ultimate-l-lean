import ColumnZhuFlatPayoff
import ColumnZhuOrderedPairRows
import ColumnPrunedActualAntichain
import ColumnZhuLargestSuslin
import UltimateL_WoodinGHMartinTwoSuslin
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax FilterZF
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteOrdGame
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 6000000

/-- The strict comparator of the actual disjoint family has a positive
tree by the common ordinal audit game. A dual tree would present the
entire ordinal cutoff, including the nonzero default-zero totalization. -/
theorem vp_antichain_complete_flat {w R θ A₀ T₀ δ o FS P:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (th:Theta J R θ)
    (sub0:M.MemberSubset A₀ R) (seed:Seed (M:=M) A₀ R T₀) (all:∀x,La_d T₀ x)
    (dθ:M.mem δ θ) (card:M.IsLimitCardinal J δ) (wd:M.mem w δ)
    (empty:∀x,¬M.mem x o) (det:∀γ,M.mem γ θ→OrdinalPullbackDetAt Z w γ R)
    (no:¬GhPresentedNorm Z w R θ δ)
    (nonmax:∀η Q,M.mem η δ→M.MemberSubset Q η→∃P,(∀a,M.mem a P→M.IsOrdinal a)∧
      ∀x,M.mem x R→¬RelativeIncl (M:=M) R P Q x)
    (φ:Formula 1 2) (cl:φ.FreeClosed) (family:LowDisjointCodeFamily Z φ R δ FS P):
    ∃ Y α FB PB FA PA S,M.mem α θ∧M.MemberSubset Y R∧GhOrdinaryProjection Z w α Y∧M.IsSetFunctionFromTo J FA δ PA∧
      (∀i B,Rd_entry_d i B FA→M.MemberSubset B R∧(∃x,M.mem x B))∧
      (∀x i j,VpPartitionAt FA x i→VpPartitionAt FA x j→i=j)∧
      (∀t x y,M.mem t R→M.mem x R→M.mem y R→GhSplit Z w t x y→(M.mem t Y↔VpPartitionLt FA x y))∧
      M.IsSetFunctionFromTo J FB δ PB∧
      (∀i B,Rd_entry_d i B FB→GhTwoSuslin Z w R B)∧
      (∀t,M.mem t Y↔∃i B,Rd_entry_d i B FB∧M.mem t B)∧¬GhTwoSuslin Z w R Y∧
      M.MemberSubset S δ∧∀t,M.mem t R→
        (M.mem t Y↔Formula.satisfies (⟨fun j=>[S,t].get j,fun _=>S⟩:Env M 2)
          (vpPay_m (zhuFlatPay_m (vpPairPay_m φ φ)))):=by
  obtain ⟨FA,PA,af,ar⟩:=low_payoff_family Z (R:=R) family.fn φ cl
  have part x i j (xi:VpPartitionAt FA x i) (xj:VpPartitionAt FA x j):i=j:=by
    obtain ⟨A,ia,xa⟩:=xi
    obtain ⟨B,jb,xb⟩:=xj
    obtain ⟨S,_,is⟩:=family.fn.2.2 i (af.input_mem_of_pairMember ia)
    obtain ⟨T,_,jt⟩:=family.fn.2.2 j (af.input_mem_of_pairMember jb)
    obtain ⟨xr,xs⟩:=(ar i S A is ia x).mp xa
    exact family.disjoint i j S T x is jt xr xs ((ar j T B jt jb x).mp xb).2
  have non i (id:M.mem i δ):∃x,M.mem x R∧VpPartitionAt FA x i:=by
    obtain ⟨S,_,is⟩:=family.fn.2.2 i id
    obtain ⟨A,_,ia⟩:=af.2.2 i id
    obtain ⟨x,xr,xs⟩:=family.nonempty i S is
    exact ⟨x,xr,A,ia,(ar i S A is ia x).mpr ⟨xr,xs⟩⟩
  obtain ⟨L,H,lf,hf,rows,onto⟩:=vp_ordered_pair_rows Z real.1 card.1 wd family.fn
  have smallL k S (ks:Rd_entry_d k S L):∃a,M.mem a δ∧M.MemberSubset S a:=by
    obtain ⟨T,_,kt⟩:=hf.2.2 k (lf.input_mem_of_pairMember ks)
    obtain ⟨i,j,_,_,_,is,_⟩:=rows k S T ks kt
    exact family.small i S is
  have smallH k T (kt:Rd_entry_d k T H):∃a,M.mem a δ∧M.MemberSubset T a:=by
    obtain ⟨S,_,ks⟩:=lf.2.2 k (hf.input_mem_of_pairMember kt)
    obtain ⟨i,j,_,_,_,_,jt⟩:=rows k S T ks kt
    exact family.small j T jt
  obtain ⟨G,PG,gf,small,pack⟩:=vp_pair_packet_family Z real.1 card wd lf hf smallL smallH
  obtain ⟨FB,PB,bf,br⟩:=low_payoff_family Z (R:=R) gf (vpPairPay_m φ φ) (vpPairPay_closed φ φ cl cl)
  have sub k B (kb:Rd_entry_d k B FB):M.MemberSubset B R:=by
    obtain ⟨C,_,kc⟩:=gf.2.2 k (bf.input_mem_of_pairMember kb)
    exact fun t tb=>((br k C B kc kb t).mp tb).1
  obtainₛ Y,yr:=⟪t∈R |∃k B,rd_entry0_sat_l(k,B,FB)∧t∈B⟫ using J
  have union t:M.mem t Y↔∃ k B,Rd_entry_d k B FB∧M.mem t B:=
    (yr t).trans ⟨And.right,fun h=>by
      obtain ⟨k,B,kb,tb⟩:=h
      exact ⟨sub k B kb t tb,k,B,kb,tb⟩⟩
  have source k (kd:M.mem k δ):∃ C B P',Rd_entry_d k C G∧Rd_entry_d k B FB∧
      (∀a,M.mem a C→M.IsOrdinal a)∧(∀a,M.mem a P'→M.IsOrdinal a)∧
      (¬∃c,M.mem c R∧∀x,M.mem x R→RelLe (M:=M) o c x→RelativeIncl (M:=M) R P' C x)∧
      M.MemberSubset B R∧(∃t,M.mem t B)∧
      ∃ψ:Formula 1 2,ψ.FreeClosed∧∀t,M.mem t R→
        (M.mem t B↔Formula.satisfies (⟨fun i=>[C,t].get i,fun _=>C⟩:Env M 2) (vpPay_m ψ)):=by
    obtain ⟨C,_,kc⟩:=gf.2.2 k kd
    obtain ⟨B,_,kb⟩:=bf.2.2 k kd
    obtain ⟨ν,νd,cν⟩:=small k C kc
    obtain ⟨P',po,px⟩:=nonmax ν C νd cν
    obtain ⟨S,_,ks⟩:=lf.2.2 k kd
    obtain ⟨T,_,kt⟩:=hf.2.2 k kd
    obtain ⟨i,j,_,_,_,is,jt⟩:=rows k S T ks kt
    obtain ⟨x,xr,xs⟩:=family.nonempty i S is
    obtain ⟨y,yr,yt⟩:=family.nonempty j T jt
    obtain ⟨t,tr,sp⟩:=gh_split_pair Z real xr yr
    have tp:Formula.satisfies (⟨fun i=>[C,t].get i,fun _=>C⟩:Env M 2) (vpPay_m (vpPairPay_m φ φ)):=
      (vp_pair_payoff_exact Z real tr sp (pack k S T C ks kt kc) φ φ cl cl).mpr ⟨xs,yt⟩
    refine ⟨C,B,P',kc,kb,fun a aC=>(card.1.1.mem νd).mem (cν a aC),po,?_,sub k B kb,
      ⟨t,(br k C B kc kb t).mpr ⟨tr,tp⟩⟩,vpPairPay_m φ φ,vpPairPay_closed φ φ cl cl,?_⟩
    · rintro ⟨c,cr,h⟩
      exact px c cr (h c cr (rel_le_refl Z o c))
    · intro u ur
      exact (br k C B kc kb u).trans ⟨And.right,fun p=>⟨ur,p⟩⟩
  obtain ⟨α,aθ,proj⟩:=vp_nonmaximal_code_union_projection Z real ad dc th sub0 seed all dθ empty det gf bf source union
  have subFA i B (ib:Rd_entry_d i B FA):M.MemberSubset B R∧(∃x,M.mem x B):=by
    obtain ⟨S,_,is⟩:=family.fn.2.2 i (af.input_mem_of_pairMember ib)
    obtain ⟨x,xr,xs⟩:=family.nonempty i S is
    exact ⟨fun y yb=>((ar i S B is ib y).mp yb).1,⟨x,(ar i S B is ib x).mpr ⟨xr,xs⟩⟩⟩
  have twoFB:∀i B,Rd_entry_d i B FB→GhTwoSuslin Z w R B:=by
    intro i B ib
    obtain ⟨C,A,P',ic,ia,so,po,no,sub,_,ψ,closed,pay⟩:=source i (bf.input_mem_of_pairMember ib)
    obtain rfl:=bf.1.2 _ _ _ ia ib
    exact UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.vp_nonmaximal_code_scs Z real ad dc th det empty so po no sub ψ closed pay
  have readB t x y (tr:M.mem t R) (xr:M.mem x R) (yr':M.mem y R) (sp:GhSplit Z w t x y):
      M.mem t Y↔VpPartitionLt FA x y:=by
    constructor
    · intro ty
      obtain ⟨k,B,kb,tb⟩:=(union t).mp ty
      have kd:=bf.input_mem_of_pairMember kb
      obtain ⟨C,_,kc⟩:=gf.2.2 k kd
      obtain ⟨S,_,ks⟩:=lf.2.2 k kd
      obtain ⟨T,_,kt⟩:=hf.2.2 k kd
      obtain ⟨i,j,id,jd,ij,is,jt⟩:=rows k S T ks kt
      obtain ⟨A,_,ia⟩:=af.2.2 i id
      obtain ⟨D,_,jb⟩:=af.2.2 j jd
      obtain ⟨xs,yt⟩:=(vp_pair_payoff_exact Z real tr sp (pack k S T C ks kt kc) φ φ cl cl).mp ((br k C B kc kb t).mp tb).2
      exact ⟨i,j,⟨A,ia,(ar i S A is ia x).mpr ⟨xr,xs⟩⟩,⟨D,jb,(ar j T D jt jb y).mpr ⟨yr',yt⟩⟩,ij⟩
    · rintro ⟨i,j,⟨A,ia,xa⟩,⟨B,jb,yb⟩,ij⟩
      have id:=af.input_mem_of_pairMember ia
      have jd:=af.input_mem_of_pairMember jb
      obtain ⟨S,_,is⟩:=family.fn.2.2 i id
      obtain ⟨T,_,jt⟩:=family.fn.2.2 j jd
      obtain ⟨k,kd,ks,kt⟩:=onto i j S T id jd ij is jt
      obtain ⟨C,_,kc⟩:=gf.2.2 k kd
      obtain ⟨D,_,kb⟩:=bf.2.2 k kd
      have tp:Formula.satisfies (⟨fun i=>[C,t].get i,fun _=>C⟩:Env M 2) (vpPay_m (vpPairPay_m φ φ)):=
        (vp_pair_payoff_exact Z real tr sp (pack k S T C ks kt kc) φ φ cl cl).mpr
          ⟨((ar i S A is ia x).mp xa).2,((ar j T B jt jb y).mp yb).2⟩
      exact (union t).mpr ⟨k,D,kb,(br k C D kc kb t).mpr ⟨tr,tp⟩⟩
  obtain ⟨z,ze,zw⟩:=real.1.1.1
  have oz:o=z:=Z.1.eq_of_same_members _ _ fun x=>⟨fun xo=>(empty x xo).elim,fun xz=>(ze x xz).elim⟩
  have od:M.mem o δ:=oz.symm ▸ card.1.1.transitive w wd z zw
  have succ i (id:M.mem i δ):∃j,M.mem j δ∧M.mem i j:=by
    obtain ⟨j,jd,_,ij⟩:=card.2 i id
    exact ⟨j,jd,ij⟩
  have inf:M.IsInfiniteCardinal J w δ:=⟨card.1,ZF.exists_inclusionInjection Z J (card.1.1.transitive.memberSubset wd)⟩
  obtain ⟨S,U,sd,_,flat,readFlat⟩:=zhu_flat_family Z real.1 inf (card.1.1.transitive.memberSubset wd) gf
    (fun i C ic=>by
      obtain ⟨ν,νd,cν⟩:=small i C ic
      exact fun a ac=>card.1.1.transitive ν νd a (cν a ac))
  have readS t (tr:M.mem t R):M.mem t Y↔Formula.satisfies
      (⟨fun j=>[S,t].get j,fun _=>S⟩:Env M 2) (vpPay_m (zhuFlatPay_m (vpPairPay_m φ φ))) :=by
    refine (union t).trans (Iff.trans ?_ (zhu_flat_payoff_exact Z card.1.1 flat readFlat (vpPairPay_m φ φ) (vpPairPay_closed φ φ cl cl)).symm)
    constructor
    · rintro ⟨i,B,ib,tb⟩
      obtain ⟨C,_,ic⟩:=gf.2.2 i (bf.input_mem_of_pairMember ib)
      exact ⟨i,C,ic,((br i C B ic ib t).mp tb).2⟩
    · rintro ⟨i,C,ic,hit⟩
      obtain ⟨B,_,ib⟩:=bf.2.2 i (gf.input_mem_of_pairMember ic)
      exact ⟨i,B,ib,(br i C B ic ib t).mpr ⟨tr,hit⟩⟩
  refine ⟨Y,α,FB,PB,FA,PA,S,aθ,fun t ty=>((yr t).mp ty).1,proj,af,subFA,part,readB,bf,twoFB,union,?_,sd,readS⟩
  intro two
  exact no (vp_partition_comparator_norm Z real ad dc th af card.1.1 od empty succ part non readB
    (gh_martin_two_suslin Z real ad dc th two).1)

#print axioms vp_antichain_complete_flat
end UltimateL.RouteCol
