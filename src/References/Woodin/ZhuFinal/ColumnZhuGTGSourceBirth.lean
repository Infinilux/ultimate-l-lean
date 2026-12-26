import ColumnZhuGTGSourceTop
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open UltimateL.Intro.WeakCollapse UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {W X:Structure.{0}}(CW:W.Models ZFC)(ZX:X.Models ZF)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w lam K P R:W.Domain}{f:X.Domain}(j:FullMap W X)
local notation "G" => (fun p=>X.mem (j.map p) f)
local_alias "E" => extension_l W Z P R P (fun p=>X.mem (j.map p) f)
variable (e:FullMap W E)
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=lam) CW e
set_option maxHeartbeats 5000000

include ZX in
/-- Once the original 18-slot deck is born in a genuine bounded stage,
the additional fixed ordinal source deck, including β0 (an actual
checked ordinal), occurs in THAT SAME stage without any further
collapse. The literal packet is not independently chosen. -/
theorem zhu_gtg_source_packet_birth (s:Stage)
    (eg:∀a,Gval_d W P R P G a (e.map a))
    (r:FullMap E X)(rg:∀a y,Gval_d W P R P G a y→r.map y=j.map a)
    {d:s.model.Domain}{deck source:X.Domain}
    (de:r.map (s.i.map d)=deck)
    (v:Fin 6→W.Domain)
    (pack:Rt_tuple_d (Fin.cases deck (fun i=>j.map (v i))) source):
    ∃b:s.model.Domain,Rt_tuple_d (Fin.cases d (fun i=>s.j.map (v i))) b∧r.map (s.i.map b)=source:=by
  let ZS:=ZFC.models_zf_l s.zfc
  let k:FullMap s.model X:=s.i.composed r
  let a:Fin 7→s.model.Domain:=Fin.cases d (fun i=>s.j.map (v i))
  obtain ⟨p,pk⟩:=rt_tuple_exists_l (ZF.modelsKP ZS) a
  have eq:(fun i=>k.map (a i))=Fin.cases deck (fun i=>j.map (v i)):=by
    funext i
    refine Fin.cases de (fun n=>?_) i
    change r.map (s.i.map (s.j.map (v n)))=j.map (v n)
    rw [s.square]
    exact rg _ _ (eg _)
  exact ⟨p,pk,rt_tuple_unique_l ZX.1 (eq ▸ zhu_trace_tuple_image k pk) pack⟩
#print axioms zhu_gtg_source_packet_birth
end UltimateL.RouteCol
