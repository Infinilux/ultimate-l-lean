import ColumnZhuFiniteAdequateCapture
import ColumnZhuEvalAmbientCounted
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 4500000

structure ZhuEvaluatedMap {w η C A:M.Domain}{Φ:List Lr_formula}
    (S:ZhuFiniteAdequateCapture CM w η C A Φ)(j:M.Domain):Prop where
  inj:M.IsSetInjectionFromTo I j S.W0 S.U
  read:∀a b,Rd_entry_d a b j↔∃t,Rd_entry_d t a S.F0∧Rd_entry_d t b S.FU

theorem zhu_evaluated_map {w η C A:M.Domain}{Φ:List Lr_formula}
    (S:ZhuFiniteAdequateCapture CM w η C A Φ):
    ∃j,ZhuEvaluatedMap CM S j:=by
  obtainₛ (point) j,jf,jr:=⟪a∈S.W0 ↦ b∈S.U |
    ∃t∈S.X,rd_entry0_sat_l(t,a,S.F0)∧rd_entry0_sat_l(t,b,S.FU)⟫ using I
  case value =>
    intro a aw
    obtain ⟨t,ta⟩:=S.F0iso.onto a aw
    have tx:=(S.F0iso.function.bound_l ta).1
    obtain ⟨b,bu,tb⟩:=S.FUiso.function.2.1 t (S.XE t tx)
    refine ⟨b,bu,⟨t,tx,ta,tb⟩,?_⟩
    rintro b' ⟨t',tx',ta',tb'⟩
    obtain rfl:=S.F0iso.injective t t' a ta ta'
    exact S.FUiso.function.2.2 t (S.XE t tx) b bu b' (S.FUiso.function.bound_l tb').2 tb tb'
  have read a b:Rd_entry_d a b j↔∃t,Rd_entry_d t a S.F0∧Rd_entry_d t b S.FU:=
    (jr a b).trans ⟨fun h=>⟨h.2.choose,h.2.choose_spec.2⟩,
      fun ⟨t,ta,tb⟩=>⟨(S.F0iso.function.bound_l ta).2,t,(S.F0iso.function.bound_l ta).1,ta,tb⟩⟩
  refine ⟨j,⟨jf,?_⟩,read⟩
  intro a a' b ab a'b
  obtain ⟨t,ta,tb⟩:=(read a b).mp ab
  obtain ⟨t',ta',tb'⟩:=(read a' b).mp a'b
  obtain rfl:=S.FUiso.injective t t' b tb tb'
  exact S.F0iso.function.2.2 t (S.F0iso.function.bound_l ta).1 a (S.F0iso.function.bound_l ta).2 a' (S.F0iso.function.bound_l ta').2 ta ta'

theorem zhu_evaluated_map_mem {w η C A j:M.Domain}{Φ:List Lr_formula}
    {S:ZhuFiniteAdequateCapture CM w η C A Φ}
    (map:ZhuEvaluatedMap CM S j)
    {a b a' b':M.Domain}(aa:Rd_entry_d a a' j)(bb:Rd_entry_d b b' j):
    M.mem a b↔M.mem a' b':=by
  obtain ⟨s,sa,sa'⟩:=(map.read a a').mp aa
  obtain ⟨t,tb,tb'⟩:=(map.read b b').mp bb
  exact (S.F0iso.member s t a b sa tb).symm.trans (S.FUiso.member s t a' b' sa' tb')

theorem zhu_evaluated_map_delta {w η C A j:M.Domain}{Φ:List Lr_formula}
    {S:ZhuFiniteAdequateCapture CM w η C A Φ}(map:ZhuEvaluatedMap CM S j)
    (hw:M.IsOmega w)
    {n:Nat}(φ:Formula 1 n)(cl:φ.FreeClosed)(db:φ.IsDelta0)(pos:0<n)
    (ρ ρ':Env M n)(pins:∀i,Rd_entry_d (ρ.bound i) (ρ'.bound i) j):
    Formula.satisfies ρ φ↔Formula.satisfies ρ' φ:=by
  let t:Fin n→M.Domain:=fun i=>Classical.choose ((map.read _ _).mp (pins i))
  have a i:Rd_entry_d (t i) (ρ.bound i) S.F0:=(Classical.choose_spec ((map.read _ _).mp (pins i))).1
  have b i:Rd_entry_d (t i) (ρ'.bound i) S.FU:=(Classical.choose_spec ((map.read _ _).mp (pins i))).2
  let τ:Env M n:=⟨t,fun _=>w⟩
  let tr:=ZF.h_transitive_l I Z S.hereditary
  have old:=zhu_ground_collapse_delta CM hw tr S.model S.sub S.elem S.W0tr S.F0iso φ cl db τ ρ a ⟨⟨w,S.omegaIn⟩⟩
  have new:=zhu_eval_collapse_delta CM hw tr ⟨⟨w,S.sub.subset _ S.omegaIn⟩⟩ ⟨⟨w,S.XE _ S.omegaIn⟩⟩ S.EH S.witness
    S.Utr S.FUiso φ cl db pos τ ρ' b
  exact old.symm.trans new

theorem zhu_evaluated_map_natural {w η C A j i:M.Domain}{Φ:List Lr_formula}
    {S:ZhuFiniteAdequateCapture CM w η C A Φ}(map:ZhuEvaluatedMap CM S j)
    (hw:M.IsOmega w)(iw:M.mem i w):Rd_entry_d i i j:=by
  have ins:M.MemberSubset w S.X:=fun n nw=>mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem nw
  obtain ⟨a,_,ia⟩:=S.F0iso.function.2.1 i (ins i iw)
  obtain ⟨b,_,ib⟩:=S.FUiso.function.2.1 i (S.XE i (ins i iw))
  have ia':i=a:=zhu_ground_natural_fixed CM hw ins S.F0read iw ia
  have ib':i=b:=zhu_ground_natural_fixed CM hw (fun n nw=>S.XE n (ins n nw)) S.FUread iw ib
  exact (map.read i i).mpr ⟨i,ia'.symm▸ia,ib'.symm▸ib⟩

#print axioms zhu_evaluated_map
#print axioms zhu_evaluated_map_mem
#print axioms zhu_evaluated_map_delta
#print axioms zhu_evaluated_map_natural
end UltimateL.RouteCol
