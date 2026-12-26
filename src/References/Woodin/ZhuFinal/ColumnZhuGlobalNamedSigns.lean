import ColumnZhuSmallProbeNamedFormation

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6000000

/-- Every genuinely complemented global pair has the indicated signs
of this exact bounded probe in its own actual generic. Thus any
additional probe (in particular one whose alphabet is the last
Woodin of the real's actual birth prefix) can compute the global
pair's sign on a new real. -/
theorem zhu_global_pair_named_signs
    {φ:Formula 1 4} {hc:φ.FreeClosed} {w R D lam α Vm a Y F T S:M.Domain}
    (global:GroundPair Z w R D lam Y F T S)
    (comp:∀ B Q,M.CardinalLess I B lam→Cond_order_d M B Q B→QComplements (M:=M) B Q w Y F T S)
    (inf:M.IsInfiniteCardinal I w lam)
    (cnt:∃e:Nat→M.Domain,Function.Surjective e)
    (s:ZhuNonstationaryProbe CM φ hc w D lam α)
    (h:ZhuProbeHighData CM s Vm a)
    {G:M.Domain→Prop} (g:Generic_d M s.p.val s.q.val s.p.val G)
    (j:FullMap M (extension_l M Z s.p.val s.q.val s.p.val G))
    (jg:∀c,Gval_d M s.p.val s.q.val s.p.val G c (j.map c)):
    let E:=extension_l M Z s.p.val s.q.val s.p.val G
    let J:=kp_pair_l (ZF.modelsKP (preserves_zf_l s.O Z g))
    ∀ x:E.Domain,Fn0_d (j.map w) (j.map w) x→
      (Tp_projection_d J (j.map w) (j.map w) (j.map Y) (j.map F) (j.map T) x→
        ZhuProbeNamedSign CM global.1.1 h G j.map x true)∧
      (Tp_projection_d J (j.map w) (j.map w) (j.map Y) (j.map F) (j.map S) x→
        ZhuProbeNamedSign CM global.1.1 h G j.map x false):=by
  have κinf:M.IsInfiniteCardinal I w s.κ:=⟨s.card.1,ZF.exists_inclusionInjection Z I
    (s.card.1.1.transitive.memberSubset s.card.2)⟩
  obtain ⟨ι,ii⟩:=ZF.exists_identityBijection Z I s.κ
  obtain ⟨k,kk⟩:=ZF.fseq_bound_l I Z global.1.1 κinf ⟨ι,ii.1⟩ s.space
  obtain ⟨l,ll⟩:=ZF.exists_inclusionInjection Z I (inf.1.1.transitive.memberSubset s.κlam)
  have small:M.CardinalLess I s.p.val lam:=⟨ZF.exists_compositionInjection Z I kk ll,fun eq=>by
    obtain ⟨v,vv⟩:=eq.symm Z I
    exact ZF.cardinal_not_le_member_l I Z inf.1 s.κlam (ZF.exists_compositionInjection Z I vv.1 kk)⟩
  obtain ⟨μ,Y',F',T',S',_,_,pair,c,sign⟩:=zhu_nonstationary_probe_named_pair CM global.1 inf cnt s h
  have same:=zhu_pair_sign_unique CM global pair (comp s.p.val s.q.val small s.O) c s.O g j jg
  dsimp only
  intro x xr
  have r:=same x xr
  have r':=sign g j.map jg x xr
  exact ⟨fun yes=>r'.1 (r.1.mp yes),fun no=>r'.2 (r.2.mp no)⟩

#print axioms zhu_global_pair_named_signs
end UltimateL.RouteCol
