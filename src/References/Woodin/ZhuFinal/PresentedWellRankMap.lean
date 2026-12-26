import PresentedWellOrderValid
import YesMetaZFC.SetTheory.Card.Aleph.Hartogs
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1600000

structure OrderRank (B E a F:M.Domain):Prop where
  ordinal:M.IsOrdinal a
  bij:M.IsSetBijectionFromTo J F B a
  read:∀ x y i j,Rd_entry_d x i F→Rd_entry_d y j F→(Rd_entry_d x y E↔M.mem i j)

theorem collapse_order_rank {B E a:M.Domain} (well:M.IsSetCodedWellOrder J E B)
    (otp:M.IsWellOrderType J E B a):
    ∃ F,OrderRank Z B E a F := by
  obtain ⟨F,coll,range⟩:=otp
  have ord:= (show M.IsWellOrderType J E B a from ⟨F,coll,range⟩).isOrdinal Z J well
  have ff:M.IsSetFunctionFromTo J F B a:=⟨coll.1,coll.2.1,fun x xb=>by
    obtain ⟨i,xi⟩:=(coll.2.1 x).mp xb
    exact ⟨i,(range i).mpr ⟨x,xi⟩,xi⟩⟩
  have inj x y i (xi:Rd_entry_d x i F) (yi:Rd_entry_d y i F):x=y := by
    rcases well.linear.2.2 x (ff.input_mem_of_pairMember xi) y (ff.input_mem_of_pairMember yi) with eq|xy|yx
    · exact Z.1.eq_of_same_members _ _ eq
    · exact (KP.mem_irrefl_d K i ((coll.2.2.2 y (ff.input_mem_of_pairMember yi) i yi i).mpr
      ⟨x,ff.input_mem_of_pairMember xi,xy,xi⟩)).elim
    · exact (KP.mem_irrefl_d K i ((coll.2.2.2 x (ff.input_mem_of_pairMember xi) i xi i).mpr
      ⟨y,ff.input_mem_of_pairMember yi,yx,yi⟩)).elim
  have onto:M.IsSetSurjectiveOnto J F B a:=fun i ia=>by
    obtain ⟨x,xi⟩:=(range i).mp ia
    exact ⟨x,ff.input_mem_of_pairMember xi,xi⟩
  refine ⟨F,ord,⟨⟨ff,inj⟩,onto⟩,?_⟩
  intro x y i j xi yj
  exact ⟨fun xy=>(coll.2.2.2 y (ff.input_mem_of_pairMember yj) j yj i).mpr
    ⟨x,ff.input_mem_of_pairMember xi,xy,xi⟩,fun ij=>by
      obtain ⟨z,zb,zy,zi⟩:=(coll.2.2.2 y (ff.input_mem_of_pairMember yj) j yj i).mp ij
      exact inj z x i zi xi ▸ zy⟩

/-- Compare rank maps by literal equality of all corresponding values.
This uniqueness uses internal Foundation on the first bad ordinal. -/
theorem order_rank_unique {B E a F b G:M.Domain}
    (r:OrderRank Z B E a F) (s:OrderRank Z B E b G) :
    a=b := by
  have ff:=r.bij.1.1
  have gf:=s.bij.1.1
  obtainₛ Bad,br:=⟪i∈a | ∃ x∈B,∃ j,rd_entry0_sat_l(x,i,F)∧rd_entry0_sat_l(x,j,G)∧¬i=j⟫ using J
  have same x i j (xi:Rd_entry_d x i F) (xj:Rd_entry_d x j G):i=j := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨u,ub,min⟩:=KP.mem_minimal_exists_d K
      ⟨i,(br i).mpr ⟨ff.output_mem_of_pairMember xi,x,ff.input_mem_of_pairMember xi,j,xi,xj,ne⟩⟩
    obtain ⟨ua,y,yb,v,yu,yv,neq⟩:=(br u).mp ub
    apply neq
    apply Z.1.eq_of_same_members u v
    intro t
    constructor
    · intro tu
      obtain ⟨z,zb,zt⟩:=r.bij.2 t (r.ordinal.transitive u ua t tu)
      obtain ⟨k,kb,zk⟩:=gf.2.2 z zb
      have eq:t=k := Classical.byContradiction fun e=>min t
        ((br t).mpr ⟨ff.output_mem_of_pairMember zt,z,zb,k,zt,zk,e⟩) tu
      have zy:=(r.read z y t u zt yu).mpr tu
      exact eq.symm ▸ (s.read z y k v zk yv).mp zy
    · intro tv
      obtain ⟨z,zb,zt⟩:=s.bij.2 t (s.ordinal.transitive v (gf.output_mem_of_pairMember yv) t tv)
      obtain ⟨k,ka,zk⟩:=ff.2.2 z zb
      have zy:=(s.read z y t v zt yv).mpr tv
      have ku:=(r.read z y k u zk yu).mp zy
      have eq:k=t:=Classical.byContradiction fun e=>min k ((br k).mpr ⟨ka,z,zb,t,zk,zt,e⟩) ku
      exact eq ▸ ku
  exact Z.1.eq_of_same_members a b fun i=>⟨fun ia=>by
    obtain ⟨x,xb,xi⟩:=r.bij.2 i ia
    obtain ⟨j,jb,xj⟩:=gf.2.2 x xb
    exact (same x i j xi xj).symm ▸ jb,fun ib=>by
    obtain ⟨x,xb,xi⟩:=s.bij.2 i ib
    obtain ⟨j,ja,xj⟩:=ff.2.2 x xb
    exact (same x j i xj xi) ▸ ja⟩

#print axioms collapse_order_rank
#print axioms order_rank_unique
end UltimateL.RouteUniform
