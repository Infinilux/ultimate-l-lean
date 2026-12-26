import ColumnZhuRankRangeTrace
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M N:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)
set_option maxHeartbeats 6000000

/-- Lower and upper names are interpreted on the SAME generic.
Here the source-to-target map is an actual full rank range map,
not a tower map with changed ordinal labels. -/
structure ZhuRankJointGeneric (d:ZhuStableDeck M)(d':ZhuStableDeck N)
    (j:FullMap M N) where
  G:M.Domain→Prop
  G':N.Domain→Prop
  src:ZhuTraceGenericDeck Z d G
  gen:Generic_d N d'.P d'.L d'.P G'
  e:FullMap N (extension_l N W d'.P d'.L d'.P G')
  ground:∀x,Gval_d N d'.P d'.L d'.P G' x (e.map x)
  t:FullMap (extension_l M Z d.P d.L d.P G) (extension_l N W d'.P d'.L d'.P G')
  m:(extension_l N W d'.P d'.L d'.P G').Domain
  V:(extension_l N W d'.P d'.L d'.P G').Domain
  window:ZhuRankRange (preserves_zf_l d'.order W gen) t m V
  checks:∀a,t.map (src.e.map a)=e.map (j.map a)
  u:(extension_l N W d'.P d'.L d'.P G').Domain
  uv:Qval_d N d'.P d'.L d'.P G' d'.τ u
  ue:t.map src.cert.y=u
  pack:j.map d.a=d'.a
  sp:G d.p
  tp:G' d'.p

theorem zhu_rank_joint_generic_truth (d:ZhuStableDeck M)(d':ZhuStableDeck N)
    (j:FullMap M N)(v:ZhuRankJointGeneric Z W d d' j)(β X:M.Domain):
    Formula.satisfies (⟨fun k=>[v.src.e.map β,v.src.e.map X,v.src.e.map d.a,v.src.cert.y].get k,
      fun _=>v.src.e.map d.P⟩:Env (extension_l M Z d.P d.L d.P v.G) 4) zhuCertTraceFormula↔
    Formula.satisfies (⟨fun k=>[v.e.map (j.map β),v.e.map (j.map X),v.e.map d'.a,v.u].get k,
      fun _=>v.e.map d'.P⟩:Env (extension_l N W d'.P d'.L d'.P v.G') 4) zhuCertTraceFormula:=by
  let V:=preserves_zf_l d.order Z v.src.gen
  let V':=preserves_zf_l d'.order W v.gen
  have h:=zhu_rank_range_trace_formula V V' v.t v.window v.src.cert v.src.frame (a:=v.src.e.map β)
    (X:=v.src.e.map X) (free:=v.src.e.map d.P) v.src.packet
  refine h.trans (Formula.closed_env_l _ zhuCertTraceFormula_closed ?_)
  exact funext (Fin.cases (v.checks β) (Fin.cases (v.checks X) (Fin.cases
    ((v.checks d.a).trans (congrArg v.e.map v.pack)) (Fin.cases v.ue (fun i=>i.elim0)))))

include Z W in
/-- The exact fixed trace forcing predicate agrees at every literal
checked index and whole trace, using actual same-rank generics
through EACH condition on either side. -/
theorem zhu_rank_stable_force_equiv (d:ZhuStableDeck M)(d':ZhuStableDeck N)(j:FullMap M N)
    (forward:∀q,Below_d N d'.P d'.L d'.P q d'.p→∃v:ZhuRankJointGeneric Z W d d' j,v.G' q)
    (back:∀q,Below_d M d.P d.L d.P q d.p→∃v:ZhuRankJointGeneric Z W d d' j,v.G q)
    (β X:M.Domain):
    ZhuStableForce zhuCertTraceFormula d.P d.L d.b d.p d.τ d.a β X↔
    ZhuStableForce zhuCertTraceFormula d'.P d'.L d'.b d'.p d'.τ d'.a (j.map β) (j.map X):=by
  constructor
  · intro h
    apply zhu_stable_force_from_joint W _ zhuCertTraceFormula_closed d'.order d'.bp d'.pp d'.top d'.nt
    intro q qp
    obtain ⟨v,qg⟩:=forward q qp
    have bg:=v.src.gen.upward d.p d.b v.sp d.bp (d.top d.p d.pp)
    have hit:=zhu_stable_force_truth Z _ zhuCertTraceFormula_closed d.order v.src.gen bg v.sp
      v.src.e v.src.ground v.src.uv h
    exact ⟨v.G',v.gen,qg,v.e,v.ground,v.u,v.uv,(zhu_rank_joint_generic_truth Z W d d' j v β X).mp hit⟩
  · intro h
    apply zhu_stable_force_from_joint Z _ zhuCertTraceFormula_closed d.order d.bp d.pp d.top d.nt
    intro q qp
    obtain ⟨v,qg⟩:=back q qp
    have bg:=v.gen.upward d'.p d'.b v.tp d'.bp (d'.top d'.p d'.pp)
    have hit:=zhu_stable_force_truth W _ zhuCertTraceFormula_closed d'.order v.gen bg v.tp v.e v.ground v.uv h
    exact ⟨v.G,v.src.gen,qg,v.src.e,v.src.ground,v.src.cert.y,v.src.uv,
      (zhu_rank_joint_generic_truth Z W d d' j v β X).mpr hit⟩
#print axioms zhu_rank_joint_generic_truth
#print axioms zhu_rank_stable_force_equiv
end UltimateL.RouteCol
