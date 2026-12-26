import UBDerivedCountedTraceCondition
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
set_option maxHeartbeats 3000000

include Z in
theorem vp_trace_pure_agreement {w F X U P L b τ p t C d A:M.Domain}
    (count:∃d:Nat→M.Domain,Function.Surjective d)
    (hw:M.IsOmega w)(space:Fseq_space_d I w X F)(ult:Maximal_d (ℳ:=M) X U)
    (O:Cond_order_d M P L P)(bp:M.mem b P)(top:∀q,M.mem q P→Rd_entry_d q b L)(nt:Name_d M P τ)
    (pc:∀p,M.mem p P↔MathiasCondition Z w F X U p)
    (order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧MathiasOrder p q)
    (pair:KPair_d M p t C)(ct:MathiasTree Z w F X U t C)
    (valid:∀H,(hg:Generic_d M P L P H)→H p→∀k:FullMap M (extension_l M Z P L P H),
        (∀c,Gval_d M P L P H c (k.map c))→∀B',Qval_d M P L P H τ B'→
        ∀x,M.mem x d→((extension_l M Z P L P H).mem (k.map x) B'↔M.mem x A)):
    ∀s,M.mem s C→M.MemberSubset t s→∀x,M.mem x d→(VpPureSign Z w F X U P L b τ s x↔M.mem x A):=by
  intro s sc ts x xd
  obtain ⟨D,dt,sub⟩:=mathias_reroot Z hw space ct ts sc
  obtain ⟨a,ck,_,_⟩:=zf_check_l M Z bp x
  obtain ⟨V,q,vt,vD,qp,pos,neg⟩:=vp_pure_sign_decides Z hw space ult O dt pc order bp nt ck
  have qq:=(pc q).mpr ⟨s,V,qp,vt⟩
  have pp:=(pc p).mpr ⟨t,C,pair,ct⟩
  have qp':=(order q p).mpr ⟨qq,pp,s,V,t,C,qp,pair,ts,fun r rv=>sub r (vD r rv)⟩
  obtain ⟨d,onto⟩:=count
  obtain ⟨G,gen,qg⟩:=internal_generic_l O d onto qq (fun eq=>KP.mem_irrefl_d K P (eq ▸ qq))
  have pg:=gen.upward q p qg pp qp'
  have bg:=gen.upward q b qg bp (top q qq)
  obtain ⟨em,cm,full,inj⟩:=check_map_l O Z gen bg
  let e:FullMap M (extension_l M Z P L P G):=⟨em,inj,full⟩
  have ground a:Gval_d M P L P G a (e.map a):=(gval_check_map_l O Z gen bg em cm a (em a)).mpr rfl
  obtain ⟨B,bv⟩:=name_value_l (R:=L) (z:=P) (U:=G) nt
  have table:=valid G gen pg e ground B bv x xd
  refine ⟨fun h=>table.mp (vp_checked_mem_truth Z O gen bg qg e ground ck bv (pos h)),?_⟩
  intro xa
  apply Classical.byContradiction
  intro no
  exact vp_checked_negmem_truth Z O gen bg qg e ground ck bv (neg no) (table.mpr xa)

#print axioms vp_trace_pure_agreement
end UltimateL.HODSeat.RelativeDegree.Vopenka
