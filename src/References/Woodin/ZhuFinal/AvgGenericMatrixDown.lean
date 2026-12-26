import AvgGenericPrefixMatrix

namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteOrdGame UltimateL.Sealing.Measure
variable {M E:Structure.{0}} (Z:M.Models ZF)(ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "I" => kp_pair_l KE
set_option maxHeartbeats 3000000

/-- No-new-reals entails that EVERY actual omega-indexed real array
    has one old real code and its entire literal old row table. This
    requires no wellordering or representative selection for the rows. -/
theorem avg_matrix_down (e:FullMap M E) {w R:M.Domain}{B:E.Domain}
    (real:Baire_d J w R)(real':Baire_d I (e.map w) (e.map R))
    (bf:E.IsSetFunctionFromTo I B (e.map w) (e.map R)):
    ∃A,M.IsSetFunctionFromTo J A w R∧
      (∀i x,Rd_entry_d i x A→Rd_entry_d (e.map i) (e.map x) B)∧
      (∀n a,Rd_entry_d n a B→∃i x,Rd_entry_d i x A∧e.map i=n∧e.map x=a):=by
  obtain ⟨f,g,idx⟩:=kc_index_exists_l Z real.1
  have ix:=Kc_index_d.image_l Z ZE e.map e.inj e.full real.1 idx
  obtain ⟨c,cr,rows⟩:=gh_encode_packed_chart ZE real' ix bf
  obtain ⟨c₀,cR,ce⟩:=(e.full R c).mp cr
  obtain ⟨A,af,read⟩:=gh_decode_packed_chart Z real idx (fn0_of_function_l K ((real.2 c₀).mp cR))
  have up i x (ix:Rd_entry_d i x A):Rd_entry_d (e.map i) (e.map x) B:=by
    obtain ⟨iw,row⟩:=(read i x).mp ix
    let ρ:Env M 6:=⟨fun j=>[w,f,g,c₀,i,x].get j,fun _=>w⟩
    have lift:= (ghPackedRow_sat_l ZE.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2)
       (.bound 3) (.bound 4) (.bound 5)).mp
       ((delta0_image_l e.map e.inj e.full (ghPackedRow_delta ..) ρ).mp
         ((ghPackedRow_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mpr row))
    change GhPackedRow (e.map w) (e.map f) (e.map g) (e.map c₀) (e.map i) (e.map x) at lift
    rw [ce] at lift
    exact (rows (e.map i) (e.map x)).mpr ⟨e.mem.mpr iw,lift⟩
  refine ⟨A,af,up,?_⟩
  intro n a na
  obtain ⟨i,iw,rfl⟩:=(e.full w n).mp (bf.input_mem_of_pairMember na)
  obtain ⟨x,xr,ix⟩:=af.2.2 i iw
  exact ⟨i,x,ix,rfl,bf.1.2 _ _ _ (up i x ix) na⟩

/-- The literal old real-array values are all in the relative degree
    of one old real (not a chosen representative of an index family). -/
theorem avg_matrix_degree_bound (e:FullMap M E) {w R S:M.Domain}{B:E.Domain}
    (real:Baire_d J w R)(real':Baire_d I (e.map w) (e.map R))
    (bf:E.IsSetFunctionFromTo I B (e.map w) (e.map R)):
    ∃c,M.mem c R∧∀n a,Rd_entry_d n a B→∃x,M.mem x R∧e.map x=a∧RelLe S x c:=by
  obtain ⟨A,af,_,down⟩:=avg_matrix_down Z ZE e real real' bf
  obtain ⟨c,cr,rel⟩:=relative_pack_sequence Z (S:=S) real (fn0_of_function_l K af)
  refine ⟨c,cr,?_⟩
  intro n a na
  obtain ⟨i,x,ix,ie,xe⟩:=down n a na
  exact ⟨x,af.output_mem_of_pairMember ix,xe,rel i x ix⟩

#print axioms avg_matrix_down
#print axioms avg_matrix_degree_bound
end UltimateL.RouteCol.AvgTree
