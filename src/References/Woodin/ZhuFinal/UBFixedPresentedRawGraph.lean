import UBFixedPresentedNatDeck
import ColumnHCDecodeUnique
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1600000

/-- A true raw rooted HC name supplies a second actual graph on
η, with exactly its original numerical diagonal and edge bits.
Both graph relations belong to the full actual relation powerset;
there is no approximate model or arbitrary relabeling. -/
theorem vp_presented_raw_graph {w R z f g η P X p x:M.Domain}
    (real:Baire_d I w R) (idx:Kc_index_d I w f g) (pr:M.mem p R)
    (sub:M.MemberSubset w η) (prod:M.IsCartesianProduct I P η η) (pow:M.IsPowerSetOf X P)
    (nm:Kh_name_d w z f g p x) :
    ∃D E B C F,M.mem D X∧M.mem E X∧Wc_iso_d B E C F∧Rd_entry_d z x F∧M.MemberSubset B w∧
      (∀i j,Rd_entry_d i j D↔i=j∧M.mem i w∧Kc_bit_d f g p i i)∧
      (∀i j,Rd_entry_d i j E↔M.mem i w∧M.mem j w∧Kc_edge_d f g p i j)∧
      (∀i,M.mem i B↔M.mem i η∧Rd_entry_d i i D)∧
      ∀i j,Rd_entry_d i j E↔M.mem i B∧M.mem j B∧Rd_entry_d i j E := by
  obtain ⟨B,C,F,cert⟩:=nm
  obtain ⟨B',E,er,bs,read⟩:=kc_relation_decode_l Z real.1 idx (fn0_of_function_l K ((real.2 p).mp pr))
  have eq:B'=B:=Z.1.eq_of_same_members _ _ (fun i=>⟨fun ib=>(cert.2.1 i (bs i ib)).mpr ((read.carrier i).mp ib),
    fun ib=>(read.carrier i).mpr ((cert.2.1 i (cert.1 i ib)).mp ib)⟩)
  subst B'
  have iso:Wc_iso_d B E C F:=⟨cert.2.2.2.1,cert.fn_l,cert.2.2.2.2.2.1,cert.2.2.2.2.2.2.1,
    fun i _ j _ a _ b _ ia jb=>(read.edges i j).trans (cert.edge_l ia jb)⟩
  obtainₛ D,rel,dr:=⟪i,j∈η | i∈B∧i=j⟫ using I
  have dx:M.mem D X:=(pow D).mpr (fun t td=>by
    obtain ⟨i,j,ij⟩:=rel.1 t td
    obtain ⟨iη,jη,_⟩:=(dr i j).mp ⟨t,ij,td⟩
    exact (prod t).mpr ⟨i,iη,j,jη,ij⟩)
  have ex:M.mem E X:=(pow E).mpr (fun t te=>by
    obtain ⟨i,j,ij⟩:=er.1 t te
    obtain ⟨ib,jb⟩:=er.2 i j ⟨t,ij,te⟩
    exact (prod t).mpr ⟨i,sub i (bs i ib),j,sub j (bs j jb),ij⟩)
  have dRead i j:Rd_entry_d i j D↔i=j∧M.mem i w∧Kc_bit_d f g p i i:=by
    constructor
    · intro ij
      obtain ⟨_,_,ib,eq⟩:=(dr i j).mp ij
      exact ⟨eq,bs i ib,(read.carrier i).mp ib⟩
    · rintro ⟨rfl,iw,bit⟩
      exact (dr i i).mpr ⟨sub i iw,sub i iw,(read.carrier i).mpr bit,rfl⟩
  have eRead i j:Rd_entry_d i j E↔M.mem i w∧M.mem j w∧Kc_edge_d f g p i j:=by
    constructor
    · intro h
      have ⟨ib,jb⟩:=er.2 i j h
      exact ⟨bs i ib,bs j jb,(read.edges i j).mp h⟩
    · rintro ⟨_,_,h⟩
      exact (read.edges i j).mpr h
  refine ⟨D,E,B,C,F,dx,ex,iso,cert.root_l,bs,dRead,eRead,?_,?_⟩
  · intro i
    exact ⟨fun ib=>⟨sub i (bs i ib),(dr i i).mpr ⟨sub i (bs i ib),sub i (bs i ib),ib,rfl⟩⟩,
      fun ⟨_,h⟩=>((dr i i).mp h).2.2.1⟩
  · intro i j
    exact ⟨fun h=>⟨(er.2 i j h).1,(er.2 i j h).2,h⟩,fun h=>h.2.2⟩

#print axioms vp_presented_raw_graph
end UltimateL.RouteCol
