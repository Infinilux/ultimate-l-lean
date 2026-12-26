import UBDerivedBornNativeTailFactor
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M X:Structure.{0}} (CM:M.Models ZFC)(ZX:X.Models ZF)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
local_alias "K"=>ZF.modelsKP Z
set_option maxHeartbeats 10000000
include CM ZX in
/-- Fully actual born tail factor for any native prefix receipt of the
chosen common product, in the same literal original standard collapse.
The only tail restriction is that its genuine Woodin rows lie above
the birth cardinal. -/
theorem zhu_born_tail_factor_from_comparison
    {w lam η U P R T U0 Q S B LB Kstd Pstd Lstd L1 F1 F2 F3 F0 η' U' P' L':M.Domain}
    {F:X.Domain}(j:FullMap M X)
    (hw:M.IsOmega w)(inf:M.IsInfiniteCardinal I w lam)
    (high:Levy Z w lam Kstd Pstd Lstd)
    (hg:Generic_d M Pstd Lstd Pstd (fun p=>X.mem (j.map p) F))
    (u:FullMap M (extension_l M Z Pstd Lstd Pstd (fun p=>X.mem (j.map p) F)))
    (ug:∀a,Gval_d M Pstd Lstd Pstd (fun p=>X.mem (j.map p) F) a (u.map a))
    (r:FullMap (extension_l M Z Pstd Lstd Pstd (fun p=>X.mem (j.map p) F)) X)
    (rg:∀a y,Gval_d M Pstd Lstd Pstd (fun p=>X.mem (j.map p) F) a y→r.map y=j.map a)
    {Rstar y:(extension_l M Z Pstd Lstd Pstd (fun p=>X.mem (j.map p) F)).Domain}
    (bounded:∀x,X.mem x (r.map Rstar)↔VpNativeBoundedReal Z j w lam F x)
    (af:M.IsSetFunctionFromTo I η w U)
    (big:∀i κ,Rd_entry_d i κ η→M.IsUncountableCardinal I w κ)
    (inc:∀i n κ δ,M.mem i n→Rd_entry_d i κ η→Rd_entry_d n δ η→M.mem κ δ)
    (prod:Fp_product_d Z w η P R)
    (comp:VpStandardComparison CM w η P R lam T U0 Q S B LB Kstd Pstd L1 F1 F2 F3 F0)
    {G:M.Domain→Prop}(gen:Generic_d M P R P G)
    (read:∀q,X.mem (j.map q) F↔Push_generic_d Pstd L1 F0 G q)
    (p:ZhuBornPrefixReceipt CM w lam η P R G u y)
    (cof:∀α,M.mem α lam→∃κ,M.mem κ lam∧M.mem α κ∧M.mem w κ∧
      M.IsRegularCardinal I κ∧M.IsStrongLimitCardinal I κ)
    (fa':M.IsSetFunctionFromTo I η' w U')
    (inc':∀i n κ δ,M.mem i n→Rd_entry_d i κ η'→Rd_entry_d n δ η'→M.mem κ δ)
    (sup':∀ξ,M.mem ξ lam↔∃i κ,M.mem i w∧Rd_entry_d i κ η'∧M.mem ξ κ)
    (wood':∀i δ,Rd_entry_d i δ η'→Woodin_d I δ)
    (later:∀i δ,Rd_entry_d i δ η'→M.mem p.κ δ)
    (prod':Fp_product_d Z w η' P' L'):
    Nonempty (ZhuBornTailFactor CM p η' P' L' Rstar):=by
  obtain ⟨s,succ,iso⟩:=zhu_native_born_standard_stage CM hw af big inc prod comp high gen hg read u ug p
  have above i δ (id:Rd_entry_d i δ η'):M.mem s.α δ:=by
    obtain ⟨_,_,_,_,reg,_,_,_⟩:=wood' i δ id
    let lim:=reg.isLimitOrdinal
    have h:=later i δ id
    obtain ⟨d,dd,kd⟩:=lim.2.2 p.κ h
    have oa:=KP.successor_isOrdinal K p.card.1.1 succ
    rcases KP.ordinal_trichotomy_l K oa (lim.1.mem dd) with eq|lt|gt
    · exact eq.symm ▸ dd
    · exact lim.1.transitive d dd _ lt
    · rcases (succ d).mp gt with g|g
      · exact (KP.mem_irrefl_d K p.κ (p.card.1.1.transitive d g _ kd)).elim
      · exact (KP.mem_irrefl_d K p.κ (Z.1.eq_of_same_members d p.κ g ▸ kd)).elim
  exact zhu_born_native_tail_factor CM ZX j hw inf high hg u ug r rg bounded p s iso cof fa' inc' sup' wood' above prod'
#print axioms zhu_born_tail_factor_from_comparison
end UltimateL.RouteCol
