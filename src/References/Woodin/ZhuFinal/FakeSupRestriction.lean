import FakeSupUniversalLimit
import UBScaleNormValue
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.UBScaleSource
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 7000000

/-- One genuine restriction function: a tail is plugged after a fixed
finite prefix, its child vector is read, and that vector's finite lex
prefix receives its actual ordinal collapse rank. -/
set_predicate RestrictedValue / restrictedValue_m (w R Y n y G x H t k) in M using Z,Z.1,J :=
  ⟪∃ r∈R,∃ v∈Y,∃ q,GhPlug(w,n,y,t,r) ∧ ChildNorm(G,x,r,v) ∧
    Formula.satisfies_isRestriction_iff(q,v,n) ∧ rd_entry0_sat_l(q,k,H)⟫

set_predicate RestrictedFunction / restrictedFunction_m (w R Y n y G x H f) in M using Z,Z.1,J :=
  ⟪∀ t∈R,∀ k,rd_entry0_sat_l(t,k,f) ↔ RestrictedValue(w,R,Y,n,y,G,x,H,t,k)⟫

theorem child_norm_exists_unique {X R P Y G x r : M.Domain}
    (prod:M.IsCartesianProduct J P X R) (gf:M.IsSetFunctionFromTo J G P Y)
    (xX:M.mem x X) (rR:M.mem r R) :
    ∃ v,M.mem v Y ∧ ChildNorm G x r v ∧ ∀ v',ChildNorm G x r v'→v'=v := by
  obtain ⟨p,pair⟩ := J.total x r
  obtain ⟨v,vY,pv⟩ := gf.2.2 p ((prod p).mpr ⟨x,xX,r,rR,pair⟩)
  refine ⟨v,vY,⟨p,pair,pv⟩,?_⟩
  rintro u ⟨p',pair',pu⟩
  exact gf.1.2 p u v ((kpair_unique_l M Z.1 pair' pair) ▸ pu) pv

theorem lex_frame_fn {n Λ T K' H η : M.Domain}
    (frame : PrefixRankFrame Z n Λ T K' H) (ran : M.IsRangeOf J η H) :
    M.IsSetFunctionFromTo J H T η ∧ M.IsOrdinal η := by
  have c := frame.2.2.2
  have typ : M.IsWellOrderType J K' T η := ⟨H,c,ran⟩
  refine ⟨⟨c.1,c.2.1,?_⟩,typ.isOrdinal Z J frame.2.2.1⟩
  intro q qT
  obtain ⟨a,qa⟩ := (c.2.1 q).mp qT
  exact ⟨a,(ran a).mpr ⟨q,qa⟩,qa⟩

/-- The native finite-prefix restriction has a canonical total graph
and is uniquely specified by the literal child norm table. -/
theorem restricted_function_exists
    {w R Λ X Y P G n y x T K' H η : M.Domain}
    (real:Baire_d J w R) (nw:M.mem n w) (yr:M.mem y R) (xX:M.mem x X)
    (prod:M.IsCartesianProduct J P X R) (gf:M.IsSetFunctionFromTo J G P Y)
    (words:∀ v,M.mem v Y→Fn0_d w Λ v)
    (frame:PrefixRankFrame Z n Λ T K' H) (ran:M.IsRangeOf J η H) :
    ∃ f,M.IsSetFunctionFromTo J f R η ∧ RestrictedFunction Z w R Y n y G x H f := by
  have hfn := (lex_frame_fn Z frame ran).1
  have exists_val t (tr:M.mem t R) : ∃ a,M.mem a η∧RestrictedValue Z w R Y n y G x H t a := by
    obtain ⟨r,rr,plug⟩ := plug_exists Z real nw yr tr
    obtain ⟨v,vY,child,uniq⟩ := child_norm_exists_unique Z prod gf xX rr
    obtain ⟨q,qf,res,_⟩ := ds_prefix_l J Z real.1 (fn0_function_l K (words v vY)) nw
    have qT := (frame.1 q).mpr qf
    obtain ⟨a,aη,qa⟩ := hfn.2.2 q qT
    exact ⟨a,aη,r,rr,v,vY,q,plug,child,res,qa⟩
  have unique t (tr:M.mem t R) a b (av:RestrictedValue Z w R Y n y G x H t a)
      (bv:RestrictedValue Z w R Y n y G x H t b) : a=b := by
    obtain ⟨r,rr,v,vY,q,p,cv,qr,qa⟩ := av
    obtain ⟨r',r'R,v',v'Y,q',p',cv',qr',q'b⟩ := bv
    obtain rfl := plug_unique Z real nw yr tr rr r'R p p'
    obtain ⟨u,uY,_,uniq⟩ := child_norm_exists_unique Z prod gf xX rr
    obtain rfl : v'=v := (uniq v' cv').trans (uniq v cv).symm
    obtain rfl := qr.eq Z.1 qr'
    exact hfn.1.2 q a b qa q'b
  obtainₛ (point) f,ff,read := ⟪t∈R ↦ a∈η | RestrictedValue(w,R,Y,n,y,G,x,H,t,a)⟫ using J
  case bound =>
    rintro t a tr ⟨r,rr,v,vY,q,p,cv,qr,qa⟩
    exact hfn.output_mem_of_pairMember qa
  exact ⟨f,ff,fun t tr a=>(read t a).trans (and_iff_right tr)⟩

theorem restricted_transport_from_le
    {w R Λ X Y P G n y x x' T K' H η f f' : M.Domain}
    (real:Baire_d J w R) (nw:M.mem n w) (yr:M.mem y R)
    (xX:M.mem x X) (x'X:M.mem x' X) (prod:M.IsCartesianProduct J P X R)
    (gf:M.IsSetFunctionFromTo J G P Y) (_words:∀ v,M.mem v Y→Fn0_d w Λ v)
    (frame:PrefixRankFrame Z n Λ T K' H)
    (ff : M.IsSetFunctionFromTo J f R η) (ff' : M.IsSetFunctionFromTo J f' R η)
    (fr:RestrictedFunction Z w R Y n y G x H f)
    (fr':RestrictedFunction Z w R Y n y G x' H f')
    (le:FakeSupLe Z w R η f' f) :
    ∃ h,RestrictedTransport Z w R Y Λ y G n x x' h := by
  obtain ⟨h,nd,law⟩ := le
  refine ⟨h,nd,fun t tr u ur tu r rr s sr pr ps v vY v' v'Y cv' cv=>?_⟩
  obtain ⟨a,aη,ta⟩ := ff'.2.2 t tr
  obtain ⟨b,bη,ub⟩ := ff.2.2 u ur
  obtain ⟨r',r'R,w',w'Y,q',pr',cw',res',q'a⟩ := (fr' t tr a).mp ta
  obtain ⟨s',s'R,w₀,w₀Y,q,ps',cw₀,res,qb⟩ := (fr u ur b).mp ub
  obtain rfl := plug_unique Z real nw yr tr rr r'R pr pr'
  obtain rfl := plug_unique Z real nw yr ur sr s'R ps ps'
  obtain ⟨c,cY,_,unique⟩ := child_norm_exists_unique Z prod gf x'X rr
  obtain rfl : w'=v' := (unique w' cw').trans (unique v' cv').symm
  obtain ⟨d,dY,_,unique'⟩ := child_norm_exists_unique Z prod gf xX sr
  obtain rfl : w₀=v := (unique' w₀ cw₀).trans (unique' v cv).symm
  have lex : LexPrefixLE n Λ q' q := (prefix_rank_read Z frame q'a qb).mpr
    ((law t tr u ur a aη b bη tu ta ub).imp_left (Z.1.eq_of_same_members a b))
  exact lex_prefix_le_transfer (real.1.members_areOrdinals K n nw)
    (fun i ii k kΛ ik=>(res'.2 i k).mpr ⟨ii,ik⟩)
    (fun i ii k kΛ ik=>((res'.2 i k).mp ik).2)
    (fun i ii k kΛ ik=>((res.2 i k).mp ik).2) lex

/-- A literal rank function on the input parameter set at a given
prefix/norm length. Equal ranks produce the required nonexpansive
comparison map, not an abstract rank inequality alone. -/
theorem restricted_rank_exists
    {w R Λ X Y P G n y : M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w)
    (nw:M.mem n w) (yr:M.mem y R) (oΛ:M.IsOrdinal Λ)
    (prod:M.IsCartesianProduct J P X R) (gf:M.IsSetFunctionFromTo J G P Y)
    (words:∀ v,M.mem v Y→Fn0_d w Λ v) :
    ∃ δ K',M.IsOrdinal δ ∧ M.IsSetFunctionFromTo J K' X δ ∧
      ∀ x x' a,Rd_entry_d x a K'→Rd_entry_d x' a K'→
        ∃ h,RestrictedTransport Z w R Y Λ y G n x x' h := by
  obtain ⟨T,L,H,frame⟩ := prefix_frame_exists Z real.1 nw oΛ
  obtain ⟨η,ran⟩ := ZF.exists_range_of_setFunction Z J frame.2.2.2.1 frame.2.2.2.2.1
  have oη := (lex_frame_fn Z frame ran).2
  obtain ⟨B,bs⟩ := ZF.exists_functionSpace Z J R η
  obtainₛ C,cr := ⟪f∈B | ∃ x∈X,RestrictedFunction(w,R,Y,n,y,G,x,H,f)⟫ using J
  obtainₛ (point) E,ef,er := ⟪x∈X ↦ f∈C | f∈C ∧ RestrictedFunction(w,R,Y,n,y,G,x,H,f)⟫ using J
  case total =>
    intro x xX
    obtain ⟨f,ff,fr⟩ := restricted_function_exists Z real nw yr xX prod gf words frame ran
    have fC := (cr f).mpr ⟨(bs f).mpr ff,x,xX,fr⟩
    exact ⟨f,fC,fr⟩
  case unique =>
    rintro x _ f f' ⟨fC,fr⟩ ⟨f'C,fr'⟩
    have ff := (bs f).mp ((cr f).mp fC).1
    have ff' := (bs f').mp ((cr f').mp f'C).1
    apply ff.1.1.eq_of_pairMember_iff Z.1 ff'.1.1
    intro t k
    exact ⟨fun tk=>(fr' t (ff.input_mem_of_pairMember tk) k).mpr ((fr t (ff.input_mem_of_pairMember tk) k).mp tk),
      fun tk=>(fr t (ff'.input_mem_of_pairMember tk) k).mpr ((fr' t (ff'.input_mem_of_pairMember tk) k).mp tk)⟩
  obtain ⟨δ,k,oδ,kf,ko,rank⟩ := fake_sup_rank Z real ad dc oη (fun f fc=>(bs f).mp ((cr f).mp fc).1)
  obtain ⟨J',jf,jr⟩ := ZF.exists_compositionFunction Z J ef kf
  refine ⟨δ,J',oδ,jf,fun x x' a xa x'a=>?_⟩
  obtain ⟨xX,f,xf,fa⟩ := (jr x a).mp xa
  obtain ⟨x'X,f',x'f',f'a⟩ := (jr x' a).mp x'a
  obtain ⟨_,fC,fr⟩ := (er x f).mp xf
  obtain ⟨_,f'C,fr'⟩ := (er x' f').mp x'f'
  have ff := (bs f).mp ((cr f).mp fC).1
  have ff' := (bs f').mp ((cr f').mp f'C).1
  have le : FakeSupLe Z w R η f' f := by
    rcases fake_sup_total Z real ad oη ff' ff with yes|rev
    · exact yes
    · apply Classical.byContradiction
      intro no
      exact KP.mem_irrefl_d K a ((rank f f' a a fa f'a).mp ⟨rev,no⟩)
  exact restricted_transport_from_le Z real nw yr xX x'X prod gf words frame ff ff' fr fr' le

#print axioms restricted_function_exists
#print axioms restricted_rank_exists
end UltimateL.RouteUniform
