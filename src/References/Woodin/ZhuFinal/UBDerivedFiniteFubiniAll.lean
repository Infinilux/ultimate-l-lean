import UBDerivedFiniteFubiniTable
import UBDerivedFiniteFubiniStep
import YesMetaZFC.SetTheory.Pmax.Prep.MABookkeeping
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax Prep
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K
set_option maxHeartbeats 3000000

set_predicate VpIterGood / vp_iter_good_m (w F P V) in M using Z.1 :=
  ⟪∀ t∈F,∃ W,IsFilter_d(F,W) ∧ FilterZF.Proper_d(W) ∧ FilterZF.Cc_d(w,F,W) ∧
    (∀ A∈P,∀ C,(∀ x,x∈C↔x∈F∧x∉A)→(A∈W∨C∈W))∧
    ∀ A,A∈W↔rd_entry0_sat_l(t,A,V)⟫

include Z in
theorem vp_iter_good_iff {w F P V:M.Domain}(pow:M.IsPowerSetOf P F):
    VpIterGood (M:=M) w F P V↔∀ t,M.mem t F→∃ W,Maximal_d (ℳ:=M) F W∧FilterZF.Cc_d w F W∧
      ∀ A,M.mem A W↔Rd_entry_d t A V := by
  constructor
  · intro good t tf
    obtain ⟨W,fil,prop,cc,dec,wr⟩:=good t tf
    exact ⟨W,maximal_of_decides_d K fil prop (fun A C aF c=>dec A ((pow A).mpr aF) C c),cc,wr⟩
  · intro good t tf
    obtain ⟨W,ult,cc,wr⟩:=good t tf
    exact ⟨W,ult.1,ult.2.1,cc,fun A ap C c=>maximal_decides_d K pow ult ((pow A).mp ap) c,wr⟩

include Z in
theorem vp_iter_principal {w F P V t:M.Domain}(pow:M.IsPowerSetOf P F)(tf:M.mem t F)
    (read:∀ A,Rd_entry_d t A V↔M.mem A P∧M.mem t A):
    ∃ W,Maximal_d (ℳ:=M) F W∧FilterZF.Cc_d w F W∧∀ A,M.mem A W↔Rd_entry_d t A V:=by
  obtainₛ W,wr:=⟪A∈P | t∈A⟫
  have fil:IsFilter_d (ℳ:=M) F W:=by
    refine ⟨fun A aw=>(pow A).mp ((wr A).mp aw).1,
      (wr F).mpr ⟨(pow F).mpr (fun _ h=>h),tf⟩,
      fun A C aw ac cF=>(wr C).mpr ⟨(pow C).mpr cF,ac t ((wr A).mp aw).2⟩,?_⟩
    intro A C aw cw
    obtainₛ B,br:=⟪x∈A | x∈C⟫
    exact ⟨B,(wr B).mpr ⟨(pow B).mpr (fun x xb=> (pow A).mp ((wr A).mp aw).1 x ((br x).mp xb).1),
      (br t).mpr ⟨((wr A).mp aw).2,((wr C).mp cw).2⟩⟩,
      fun x xb=>((br x).mp xb).1,fun x xb=>((br x).mp xb).2⟩
  refine ⟨W,maximal_of_decides_d K fil (fun A aw=>⟨t,((wr A).mp aw).2⟩) ?_,?_,fun A=>(wr A).trans (read A).symm⟩
  · intro A C aF c
    by_cases ta:M.mem t A
    · exact .inl ((wr A).mpr ⟨(pow A).mpr aF,ta⟩)
    · exact .inr ((wr C).mpr ⟨(pow C).mpr (fun x xc=>((c x).mp xc).1),(c t).mpr ⟨tf,ta⟩⟩)
  · intro f ff
    have fn:=fn0_function_l K ff
    exact ⟨t,tf,fun n A nw na=>((wr A).mp (fn.output_mem_of_pairMember na)).2⟩

include Z in
theorem vp_finite_iter_all {w F P X U E G D:M.Domain}(hw:M.IsOmega w)
    (pow:M.IsPowerSetOf P F)(gf:M.IsSetFunctionFromTo J G w D)
    (law:∀ n V,Rd_entry_d n V G→VpIterTable (M:=M) F P X U E G n V)
    (ult:Maximal_d (ℳ:=M) X U)(cc:FilterZF.Cc_d w X U)
    (next:∀ t q,M.mem t F→M.mem q X→∃ s,ChoiceNext E t q s)
    (typed:∀ t q s,ChoiceNext E t q s→M.mem s F)
    (unique:∀ t q s v,ChoiceNext E t q s→ChoiceNext E t q v→s=v):
    ∀ n V,Rd_entry_d n V G→VpIterGood (M:=M) w F P V := by
  obtainₛ B,br:=⟪n∈w | ∃ V,rd_entry0_sat_l(n,V,G)∧¬VpIterGood(w,F,P,V)⟫
  have empty:∀ n,¬M.mem n B:=by
    intro n nb
    obtain ⟨n,nb,min⟩:=KP.mem_minimal_exists_d K ⟨n,nb⟩
    obtain ⟨nw,V,nv,ng⟩:=(br n).mp nb
    apply ng
    apply (vp_iter_good_iff Z pow).mpr
    intro t tf
    have read:=vp_iter_table_read Z (law n V nv)
    rcases omega_cases_l K hw nw with zero|⟨m,mw,succ⟩
    · apply vp_iter_principal Z pow tf
      intro A
      refine (read t A).trans ⟨?_,fun h=>⟨tf,h.1,.inl ⟨zero,h.2⟩⟩⟩
      rintro ⟨_,ap,h⟩
      rcases h with h|⟨m,W,mn,mw,_⟩
      · exact ⟨ap,h.2⟩
      · exact (zero m ((mn m).mpr (.inr (fun _=>Iff.rfl)))).elim
    · obtain ⟨H,hD,mh⟩:=gf.2.2 m mw
      have good:VpIterGood (M:=M) w F P H:=Classical.byContradiction fun bad=>min m ((br m).mpr ⟨mw,H,mh,bad⟩) succ.predecessor_mem
      obtain ⟨W,max,cc',wr⟩:=vp_iter_fubini_step Z pow ult cc (fun q qx=>next t q tf qx) (typed t) (unique t)
        ((vp_iter_good_iff Z pow).mp good)
      refine ⟨W,max,cc',fun A=>(wr A).trans ?_⟩
      refine ⟨?_,?_⟩
      · rintro ⟨aF,large⟩
        exact (read t A).mpr ⟨tf,(pow A).mpr aF,.inr ⟨m,H,succ,mh,large⟩⟩
      · intro ta
        obtain ⟨_,ap,old⟩:=(read t A).mp ta
        refine ⟨(pow A).mp ap,?_⟩
        rcases old with ⟨zero,_⟩|⟨m',V',succ',mV,large⟩
        · exact (zero m succ.predecessor_mem).elim
        · obtain rfl:=Prep.successor_predecessor_unique_l (hE:=Z.1) ((hw.isOrdinal K).mem nw) succ' succ
          obtain rfl:=gf.1.2 _ _ _ mV mh
          exact large
  intro n V nv
  exact Classical.byContradiction fun bad=>empty n ((br n).mpr ⟨gf.input_mem_of_pairMember nv,V,nv,bad⟩)

#print axioms vp_iter_good_iff
#print axioms vp_iter_principal
#print axioms vp_finite_iter_all
end UltimateL.HODSeat.RelativeDegree.Vopenka
