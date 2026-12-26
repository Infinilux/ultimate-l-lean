import PresentedInitialOrderSyntax
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1800000

/-- Every actual injection of an ordinal into η induces a coded
wellorder and literal collapse rank. -/
theorem rank_wellorder {B E a F:M.Domain} (r:OrderRank Z B E a F)
    (rel:M.IsSetRelation J E) : M.IsSetCodedWellOrder J E B := by
  have fn:=r.bij.1.1
  have lin:M.IsSetCodedLinearOrder J E B := by
    refine ⟨rel,⟨?_,?_⟩,?_⟩
    · intro x xb xx
      obtain ⟨i,_,xi⟩:=fn.2.2 x xb
      exact KP.mem_irrefl_d K i ((r.read x x i i xi xi).mp xx)
    · intro x xb y yb z zb xy yz
      obtain ⟨i,ia,xi⟩:=fn.2.2 x xb
      obtain ⟨j,ja,yj⟩:=fn.2.2 y yb
      obtain ⟨k,ka,zk⟩:=fn.2.2 z zb
      exact (r.read x z i k xi zk).mpr ((r.ordinal.mem ka).transitive j ((r.read y z j k yj zk).mp yz)
        i ((r.read x y i j xi yj).mp xy))
    · intro x xb y yb
      obtain ⟨i,ia,xi⟩:=fn.2.2 x xb
      obtain ⟨j,ja,yj⟩:=fn.2.2 y yb
      rcases KP.ordinal_trichotomy_l K (r.ordinal.mem ia) (r.ordinal.mem ja) with eq|lt|gt
      · exact .inl ((r.bij.1.2 x y i xi (eq.symm ▸ yj)) ▸ fun _=>Iff.rfl)
      · exact .inr (.inl ((r.read x y i j xi yj).mpr lt))
      · exact .inr (.inr ((r.read y x j i yj xi).mpr gt))
  refine ⟨lin,?_⟩
  intro A sub ne
  obtainₛ V,vr:=⟪i∈a | ∃x∈A,rd_entry0_sat_l(x,i,F)⟫ using J
  obtain ⟨x,xa⟩:=ne
  obtain ⟨i,ia,xi⟩:=fn.2.2 x (sub x xa)
  obtain ⟨j,jv,min⟩:=KP.mem_minimal_exists_d K
    ⟨i,(vr i).mpr ⟨ia,x,xa,xi⟩⟩
  obtain ⟨ja,y,ya,yj⟩:=(vr j).mp jv
  refine ⟨y,ya,fun z za=>?_⟩
  obtain ⟨k,ka,zk⟩:=fn.2.2 z (sub z za)
  rcases KP.ordinal_trichotomy_l K (r.ordinal.mem ja) (r.ordinal.mem ka) with eq|lt|gt
  · exact .inl ((r.bij.1.2 y z j yj (eq.symm ▸ zk)) ▸ fun _=>Iff.rfl)
  · exact .inr ((r.read y z j k yj zk).mpr lt)
  · exact (min k ((vr k).mpr ⟨ka,z,za,zk⟩) gt).elim

/-- An arbitrary ordinal below the Hartogs number of η is represented
by actual relation codes in the full η-square powerset. -/
theorem ordinal_wellcode_exists {η P X h a:M.Domain}
    (prod:M.IsCartesianProduct J P η η) (pow:M.IsPowerSetOf X P)
    (hart:M.IsHartogsNumber J h η) (ah:M.mem a h) :
    ∃ D E B F,M.mem D X∧M.mem E X∧DiagField η D B∧
      WellCodeRaw η X D E∧OrderRank Z B E a F := by
  have oa:=hart.1.mem ah
  obtain ⟨j,inj⟩:=(hart.2 a oa).mp ah
  obtainₛ B,br:=⟪x∈η | ∃i,rd_entry0_sat_l(i,x,j)⟫ using J
  have bs:M.MemberSubset B η:=fun x xb=>((br x).mp xb).1
  obtainₛ (point) F,ff,read:=⟪x∈B ↦ i∈a | rd_entry0_sat_l(i,x,j)⟫ using J
  case unique => exact fun x _ i k ix kx=>inj.2 i k x ix kx
  case bound => exact fun x i _ ix=>inj.1.input_mem_of_pairMember ix
  have fi:M.IsSetInjectionFromTo J F B a:=⟨ff,fun x y i xi yi=>
    inj.1.1.2 i x y ((read x i).mp xi).2 ((read y i).mp yi).2⟩
  have onto:M.IsSetSurjectiveOnto J F B a:=fun i ia=>by
    obtain ⟨x,xh,ix⟩:=inj.1.2.2 i ia
    have xb:=(br x).mpr ⟨xh,i,ix⟩
    exact ⟨x,xb,(read x i).mpr ⟨xb,ix⟩⟩
  obtainₛ D,dr,dl:=⟪x,y∈η | x∈B∧x=y⟫ using J
  obtainₛ E,er,el:=⟪x,y∈B | ∃i j,rd_entry0_sat_l(x,i,F)∧rd_entry0_sat_l(y,j,F)∧i∈j⟫ using J
  have dx:M.mem D X:=(pow D).mpr (fun p pd=>by
    obtain ⟨x,y,xy⟩:=dr.1 p pd
    obtain ⟨xh,yh,_,_⟩:=(dl x y).mp ⟨p,xy,pd⟩
    exact (prod p).mpr ⟨x,xh,y,yh,xy⟩)
  have ex:M.mem E X:=(pow E).mpr (fun p pe=>by
    obtain ⟨x,y,xy⟩:=er.1 p pe
    obtain ⟨xb,yb,_⟩:=(el x y).mp ⟨p,xy,pe⟩
    exact (prod p).mpr ⟨x,bs x xb,y,bs y yb,xy⟩)
  have field:DiagField η D B:=fun x=>⟨fun xb=>⟨bs x xb,(dl x x).mpr ⟨bs x xb,bs x xb,xb,rfl⟩⟩,
    fun ⟨_,xx⟩=>((dl x x).mp xx).2.2.1⟩
  have rank:OrderRank Z B E a F := by
    refine ⟨oa,⟨fi,onto⟩,?_⟩
    intro x y i j xi yj
    constructor
    · intro xy
      obtain ⟨_,_,k,l,xk,yl,kl⟩:=(el x y).mp xy
      exact (ff.1.2 x k i xk xi) ▸ (ff.1.2 y l j yl yj) ▸ kl
    · exact fun ij=>(el x y).mpr ⟨ff.input_mem_of_pairMember xi,ff.input_mem_of_pairMember yj,i,j,xi,yj,ij⟩
  exact ⟨D,E,B,F,dx,ex,field,(wellCode_exact Z prod pow ex field).mpr
    ⟨rank_wellorder Z rank er.1,fun x y xy=>⟨((el x y).mp xy).1,((el x y).mp xy).2.1⟩⟩,rank⟩

#print axioms ordinal_wellcode_exists
end UltimateL.RouteUniform
