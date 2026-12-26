import PresentedWellRankMap
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1600000

set_predicate InitialOrderMap / initialOrderMap_m (B E C G t H) in M :=
  ⟪t∈C∧
    (∀ x y,rd_entry0_sat_l(x,y,H)→x∈B∧y∈C∧rd_entry0_sat_l(y,t,G))∧
    (∀ x∈B,∃ y,rd_entry0_sat_l(x,y,H))∧
    (∀ x y z,rd_entry0_sat_l(x,y,H)∧rd_entry0_sat_l(x,z,H)→
      Formula.satisfies_extensionalEq_iff_eq(y,z))∧
    (∀ x y z,rd_entry0_sat_l(x,z,H)∧rd_entry0_sat_l(y,z,H)→
      Formula.satisfies_extensionalEq_iff_eq(x,y))∧
    (∀ y∈C,rd_entry0_sat_l(y,t,G)→∃ x,rd_entry0_sat_l(x,y,H))∧
    ∀ x y u v,rd_entry0_sat_l(x,u,H)∧rd_entry0_sat_l(y,v,H)→
      (rd_entry0_sat_l(x,y,E)↔rd_entry0_sat_l(u,v,G))⟫

theorem rank_initial_map {B E a F C G b Kmap:M.Domain}
    (r:OrderRank Z B E a F) (s:OrderRank Z C G b Kmap) :
    M.mem a b↔∃ t H,M.IsSetRelation J H∧InitialOrderMap B E C G t H := by
  have ff:=r.bij.1.1
  have gf:=s.bij.1.1
  constructor
  · intro ab
    obtain ⟨t,tc,ta⟩:=s.bij.2 a ab
    obtainₛ U,un:=⟪B ∪ C⟫
    obtainₛ H,hr,read₀:=⟪x,y∈U | x∈B∧y∈C∧∃i,rd_entry0_sat_l(x,i,F)∧rd_entry0_sat_l(y,i,Kmap)⟫ using J
    have read x y:Rd_entry_d x y H↔M.mem x B∧M.mem y C∧∃i,Rd_entry_d x i F∧Rd_entry_d y i Kmap :=
      (read₀ x y).trans ⟨fun p=>p.2.2,fun p=>⟨(un x).mpr (.inl p.1),(un y).mpr (.inr p.2.1),p⟩⟩
    refine ⟨t,H,hr.1,tc,?_,?_,?_,?_,?_,?_⟩
    · intro x y xy
      obtain ⟨xb,yc,i,xi,yi⟩:=(read x y).mp xy
      exact ⟨xb,yc,(s.read y t i a yi ta).mpr (ff.output_mem_of_pairMember xi)⟩
    · intro x xb
      obtain ⟨i,ia,xi⟩:=ff.2.2 x xb
      obtain ⟨y,yc,yi⟩:=s.bij.2 i (s.ordinal.transitive a ab i ia)
      exact ⟨y,(read x y).mpr ⟨xb,yc,i,xi,yi⟩⟩
    · rintro x y z ⟨xy,xz⟩
      obtain ⟨_,_,i,xi,yi⟩:=(read x y).mp xy
      obtain ⟨_,_,j,xj,zj⟩:=(read x z).mp xz
      exact s.bij.1.2 y z i yi ((ff.1.2 x j i xj xi) ▸ zj)
    · rintro x y z ⟨xz,yz⟩
      obtain ⟨_,_,i,xi,zi⟩:=(read x z).mp xz
      obtain ⟨_,_,j,yj,zj⟩:=(read y z).mp yz
      exact r.bij.1.2 x y i xi ((gf.1.2 z j i zj zi) ▸ yj)
    · intro y yc yt
      obtain ⟨i,_,yi⟩:=gf.2.2 y yc
      obtain ⟨x,xb,xi⟩:=r.bij.2 i ((s.read y t i a yi ta).mp yt)
      exact ⟨x,(read x y).mpr ⟨xb,yc,i,xi,yi⟩⟩
    · rintro x y u v ⟨xu,yv⟩
      obtain ⟨_,_,i,xi,ui⟩:=(read x u).mp xu
      obtain ⟨_,_,j,yj,vj⟩:=(read y v).mp yv
      exact (r.read x y i j xi yj).trans (s.read u v i j ui vj).symm
  · rintro ⟨t,H,rel,tc,bound,total,uni,inj,onto,order⟩
    obtain ⟨c,cb,tc'⟩:=gf.2.2 t tc
    obtainₛ BC,br:=⟪y∈C | rd_entry0_sat_l(y,t,G)⟫ using J
    have hf:M.IsSetFunctionFromTo J H B BC := by
      refine ⟨⟨rel,fun x y z xy xz=>uni x y z ⟨xy,xz⟩⟩,?_,?_⟩
      · intro x
        exact ⟨total x,fun ⟨y,xy⟩=>(bound x y xy).1⟩
      · intro x xb
        obtain ⟨y,xy⟩:=total x xb
        exact ⟨y,(br y).mpr (bound x y xy).2,xy⟩
    have hOnto:M.IsSetSurjectiveOnto J H B BC := by
      intro y ybc
      obtain ⟨x,xy⟩:=onto y ((br y).mp ybc).1 ((br y).mp ybc).2
      exact ⟨x,hf.input_mem_of_pairMember xy,xy⟩
    obtainₛ (point) G',g'f,read:=⟪x∈B ↦ i∈c | ∃ y,rd_entry0_sat_l(x,y,H)∧rd_entry0_sat_l(y,i,Kmap)⟫ using J
    case value =>
      intro x xb
      obtain ⟨y,ybc,xy⟩:=hf.2.2 x xb
      obtain ⟨i,_,yi⟩:=gf.2.2 y ((br y).mp ybc).1
      have ic:=(s.read y t i c yi tc').mp ((br y).mp ybc).2
      exact ⟨i,ic,⟨y,xy,yi⟩,fun j ⟨z,xz,zj⟩=>gf.1.2 y i j yi ((hf.1.2 x z y xz xy) ▸ zj)⟩
    have g'inj x y i (xi:Rd_entry_d x i G') (yi:Rd_entry_d y i G'):x=y := by
      obtain ⟨_,u,xu,ui⟩:=(read x i).mp xi
      obtain ⟨_,v,yv,vi⟩:=(read y i).mp yi
      exact inj x y u ⟨xu,(s.bij.1.2 u v i ui vi).symm ▸ yv⟩
    have g'onto:M.IsSetSurjectiveOnto J G' B c := by
      intro i ic
      obtain ⟨y,yC,yi⟩:=s.bij.2 i (s.ordinal.transitive c cb i ic)
      have ybc:=(br y).mpr ⟨yC,(s.read y t i c yi tc').mpr ic⟩
      obtain ⟨x,xb,xy⟩:=hOnto y ybc
      exact ⟨x,xb,(read x i).mpr ⟨xb,y,xy,yi⟩⟩
    have new:OrderRank Z B E c G' := by
      refine ⟨s.ordinal.mem cb,⟨⟨g'f,g'inj⟩,g'onto⟩,?_⟩
      intro x y i j xi yj
      obtain ⟨_,u,xu,ui⟩:=(read x i).mp xi
      obtain ⟨_,v,yv,vj⟩:=(read y j).mp yj
      exact (order x y u v ⟨xu,yv⟩).trans (s.read u v i j ui vj)
    exact (order_rank_unique Z r new).symm ▸ cb

#print axioms rank_initial_map
end UltimateL.RouteUniform
