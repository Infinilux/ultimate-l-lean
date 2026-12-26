import ColumnZhuEvalPair

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2700000

set_predicate ZhuEvalValue / zhu_eval_value_m (X G y) in M satisfies zhu_eval_value_read :=
  ⟪∃ a ∈ G, ∃ f ∈ X, ∃ B ∈ X, fn0_sat_l(a,B,f) ∧
      ∃ t ∈ a, ch_hit_sat_l(a,X,t) ∧ rd_entry0_sat_l(t,y,f)⟫

theorem zhu_eval_domain_exists (ZF0 : M.Models ZF) {H X G : M.Domain} (tr : M.TransitiveSet H)
    (sub : M.MemberSubset X H) :
    ∃ E,M.MemberSubset E H∧∀ y,M.mem y E ↔ ZhuEvalValue X G y := by
  obtainₛ E,read := ⟪y ∈ H | ZhuEvalValue(X,G,y)⟫
  exact ⟨E,fun y hy=>((read y).mp hy).1,fun y=>⟨fun hy=>((read y).mp hy).2,
    fun hy=>by
      obtain ⟨a,ag,f,fx,B,BX,fn,t,ta,ht,tf⟩ := hy
      exact (read y).mpr ⟨tr B (sub B BX) y (fn.bound_l tf).2,⟨a,ag,f,fx,B,BX,fn,t,ta,ht,tf⟩⟩⟩⟩

set_predicate ZhuConstGraph / zhu_const_graph_m (a B x F) in M satisfies zhu_const_graph_read :=
  ⟪fn0_sat_l(a,B,F) ∧ ∀ t ∈ a, rd_entry0_sat_l(t,x,F)⟫

theorem zhu_const_graph_delta {n} (a B x F : Term n) : (zhu_const_graph_m a B x F).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (rd_entry0_delta_l ..))

theorem zhu_eval_constant
    {w χ H c R X d T G a t x : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H) (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (aG : M.mem a G) (aX : M.mem a X) (ta : M.mem t a) (hit : Ch_hit_d a X t)
    (xX : M.mem x X) : ZhuEvalValue X G x := by
  obtain ⟨B,BX,br⟩ := mh_pair_l CM hw reg above hH model sub elem xX xX
  obtain ⟨f,fn,fr⟩ := ZF.exists_constantFunction Z I (source:=a) ((br x).mpr (.inl rfl))
  have fg : ZhuConstGraph a B x f :=
    ⟨fn0_of_function_l (ZF.modelsKP Z) fn,fun z za=>(fr z x).mpr ⟨za,rfl⟩⟩
  have fH := ZFC.h_relation_l CM hw reg above hH (sub.subset _ aX) (sub.subset _ BX) fg.1.1
  let ρ : Env M 3 := ⟨fun i=>[a,B,x].get i,fun _=>a⟩
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ zhu_const_graph_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ zhu_const_graph_delta .. }
  have rd F : φ.toUnarySchema.denote ρ F ↔ ZhuConstGraph a B x F := by
    simp only [φ,schema_eval,zhu_const_graph_read Z.1]
    rfl
  obtain ⟨F,FX,FR⟩ := mh_delta_witness_l I Z hw (ZF.h_transitive_l I Z hH) model sub elem φ ρ
    (Fin.cases aX (Fin.cases BX (Fin.cases xX (fun i=>Fin.elim0 i)))) fH ((rd f).mpr fg)
  have hh := (rd F).mp FR
  exact ⟨a,aG,F,FX,B,BX,hh.1,t,ta,hit,hh.2 t ta⟩

theorem zhu_hit_trace {a A X t : M.Domain} (au : M.IsUnionOf A a)
    (hit : Ch_hit_d a X t) : Sp_inter_d A X t := fun x=>⟨
  fun hx=>⟨hit.1 x hx,(au x).mpr (hit.2.1 x hx)⟩,
  fun h=>by obtain ⟨z,za,xz⟩ := (au x).mp h.2; exact hit.2.2 z za x xz h.1⟩

theorem zhu_eval_pair
    {w χ H c R X d T G x y p : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H) (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (gsub : M.MemberSubset G X)
    (dir : ∀ a b,M.mem a G→M.mem b G→∃ e,M.mem e G∧
      (∃ t,M.mem t e∧Ch_hit_d e X t)∧Ft_le_d e a∧Ft_le_d e b)
    (hx : ZhuEvalValue X G x) (hy : ZhuEvalValue X G y) (pair : KPair_d M p x y) :
    ZhuEvalValue X G p := by
  obtain ⟨a,aG,f,fX,A,AX,fn,s,sa,sh,sx⟩ := hx
  obtain ⟨b,bG,g,gX,B,BX,gn,u,ub,uh,uy⟩ := hy
  obtain ⟨e,eG,⟨t,te,th⟩,ea,eb⟩ := dir a b aG bG
  have aX := gsub a aG
  have bX := gsub b bG
  have eX := gsub e eG
  obtain ⟨aS,aSX,au⟩ := mh_union_l CM hw reg above hH model sub elem aX
  obtain ⟨bS,bSX,bu⟩ := mh_union_l CM hw reg above hH model sub elem bX
  obtain ⟨eS,_,eu⟩ := mh_union_l CM hw reg above hH model sub elem eX
  obtain ⟨F,FX,FF,tx⟩ := zhu_eval_pull_graph CM hw reg above hH model sub elem aX aSX fX AX eX fn au eu ea te sa
    (zhu_hit_trace eu th) (zhu_hit_trace au sh) sx
  obtain ⟨J,JX,JJ,ty⟩ := zhu_eval_pull_graph CM hw reg above hH model sub elem bX bSX gX BX eX gn bu eu eb te ub
    (zhu_hit_trace eu th) (zhu_hit_trace bu uh) uy
  obtain ⟨D,K,DX,KX,KK,tp⟩ := zhu_eval_pair_graph CM hw reg above hH model sub elem eX AX BX FX JX FF JJ te tx ty pair
  exact ⟨e,eG,K,KX,D,DX,KK,t,te,th,tp⟩

theorem zhu_eval_binary_witness
    {w χ H c R X d T G : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H) (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (gsub : M.MemberSubset G X) (hn : Nonempty {x // M.mem x H})
    (φ : BinarySchema 0) (x f0 : (rt_model_l H hn).Domain)
    (hx : ZhuEvalValue X G x.val)
    (ex : ∃ y,φ.denote ⟨Fin.elim0,fun _=>f0⟩ x y) :
    ∃ y : (rt_model_l H hn).Domain, ZhuEvalValue X G y.val∧φ.denote ⟨Fin.elim0,fun _=>f0⟩ x y := by
  obtain ⟨a,aG,f,fX,A,AX,fn,t,ta,ht,tx⟩ := hx
  have tr := ZF.h_transitive_l I Z hH
  have AH : M.MemberSubset A H := tr A (sub.subset _ AX)
  obtain ⟨B,F,BX,FX,FF,pick⟩ := zhu_eval_witness CM hw reg above hH model sub elem
    (gsub a aG) fX fn AH hn φ
  obtain ⟨y,yB,ty⟩ := FF.2.1 t ta
  let tN : (rt_model_l H hn).Domain := ⟨t,tr a (sub.subset _ (gsub a aG)) t ta⟩
  let yN : (rt_model_l H hn).Domain := ⟨y,tr B (sub.subset _ BX) y yB⟩
  let fN : (rt_model_l H hn).Domain := ⟨f,sub.subset _ fX⟩
  have free (z : (rt_model_l H hn).Domain) :
      φ.denote ⟨Fin.elim0,fun _=>fN⟩ x z ↔ φ.denote ⟨Fin.elim0,fun _=>f0⟩ x z :=
    by
      simp only [schema_eval]
      exact Formula.closed_env_l _ φ.code.closed rfl
  exact ⟨yN,⟨a,aG,F,FX,B,BX,FF,t,ta,ht,ty⟩,(free yN).mp
    (pick tN x yN ta tx ty (by obtain ⟨z,hz⟩:=ex; exact ⟨z,(free z).mpr hz⟩))⟩

#print axioms zhu_eval_domain_exists
#print axioms zhu_eval_constant
#print axioms zhu_hit_trace
#print axioms zhu_eval_pair
#print axioms zhu_eval_binary_witness
end UltimateL.RouteCol
