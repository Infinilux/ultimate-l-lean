import ColumnZhuGlobalRankForward
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)(j:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 5000000

include Z ZE in
/-- The source ordinal need only become actually countable in the
evaluated ambient. No countable enumeration in the lower hull is used. -/
theorem zhu_counted_rank_bound {w a:M.Domain}
    (hw:E.IsOmega (j.map w))(oa:M.IsOrdinal a)
    (small:E.CardinalLessOrEqual JE (j.map a) (j.map w)):
    ∃ β γ H,M.IsOrdinal β∧M.mem a β∧M.MemberSubset a β∧E.IsOrdinal γ∧
      E.mem (j.map β) γ∧E.IsSetFunctionFromTo JE H (j.map w) γ∧
      E.IsSetSurjectiveOnto JE H (j.map w) γ:=by
  obtain ⟨β,ob,sβ⟩:=KP.ordinal_successor_l K oa
  have sE:=image_successor_l (hEN:=ZE.1) j.map j.inj j.full Z.1 sβ
  have obE: E.IsOrdinal (j.map β):=(KP.kp_ord_image_l K KE j.map j.inj j.full).mp ob
  obtain ⟨γ,oγ,sγ⟩:=KP.ordinal_successor_l KE obE
  have smallβ:=ZF.countable_insert_l JE ZE hw small (fun x=>(sE x).trans
    (or_congr Iff.rfl ⟨fun hx=>ZE.1.eq_of_same_members _ _ hx,fun h=>h▸fun _=>Iff.rfl⟩))
  have smallγ:=ZF.countable_insert_l JE ZE hw smallβ (fun x=>(sγ x).trans
    (or_congr Iff.rfl ⟨fun hx=>ZE.1.eq_of_same_members _ _ hx,fun h=>h▸fun _=>Iff.rfl⟩))
  obtain ⟨f,fi⟩:=smallγ
  let W:=j.map w
  let b:=j.map β
  have bb:E.mem b γ:=sγ.predecessor_mem
  obtainₛ (point) H,hf,hr:=⟪n∈W ↦ x∈γ |
    rd_entry0_sat_l(x,n,f)∨(x=b∧¬∃v∈γ,rd_entry0_sat_l(v,n,f))⟫ using JE
  case value =>
    intro n nw
    by_cases h:∃x,E.mem x γ∧Rd_entry_d x n f
    · obtain ⟨x,xγ,xn⟩:=h
      refine ⟨x,xγ,.inl xn,?_⟩
      rintro y (yn|⟨_,no⟩)
      · exact fi.2 x y n xn yn
      · exact (no ⟨x,xγ,xn⟩).elim
    · refine ⟨b,bb,.inr ⟨rfl,h⟩,?_⟩
      rintro y (yn|⟨eq,_⟩)
      · exact (h ⟨y,(fi.1.2.1 y).mpr ⟨n,yn⟩,yn⟩).elim
      · exact eq.symm
  refine ⟨β,γ,H,ob,sβ.predecessor_mem,fun x hx=>(sβ x).mpr (.inl hx),oγ,sγ.predecessor_mem,hf,?_⟩
  intro x xγ
  obtain ⟨n,nw,xn⟩:=fi.1.2.2 x xγ
  exact ⟨n,nw,(hr n x).mpr ⟨nw,.inl xn⟩⟩

#print axioms zhu_counted_rank_bound
end UltimateL.RouteCol
