import ColumnZhuClassModel
import ColumnDirectFullCore
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3200000

include Z ZE in
theorem zhu_class_full_los_core {e:FullMap M E} {w R S D b C μ P L o tsec:M.Domain}{H:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H) (frm:ZhuLocalFrame R S tsec)
    {n} (p:VpFullCore n)
    (fs:Fin n→M.Domain) (ss:Fin n→(zhuClassModel Z ZE base).Domain)
    (vals:∀i,ZhuClassValue Z e R S o H (fs i) (ss i).val)
    (free:FreeVarId→(zhuClassModel Z ZE base).Domain):
    GroundLarge (fun p=>E.mem (e.map p) H) (VpLocalTruth p.form tsec fs)↔
      Formula.satisfies (⟨ss,free⟩:Env (zhuClassModel Z ZE base) n) p.form := by
  have body:=zhu_positive_body_law Z base.data base.pc base.order base.gen
  have sub p pg:=body.sub p (base.gen.proper p pg).1
  induction p with
  | atom p de cl=>exact zhu_class_delta_los_model Z ZE base frm de cl fs ss vals free
  | neg p ih=>
    have sec i:=zhu_class_value_section Z (vals i)
    obtain ⟨V,fn⟩:=zhu_class_common_functions Z ZE base (fin_cases tsec fs) (Fin.cases frm.sec sec)
    have neg d (dd:M.mem d R):VpLocalTruth (.neg p.form) tsec fs d↔¬VpLocalTruth p.form tsec fs d :=
      ground_truth_neg Z fn dd
    change GroundLarge (fun p=>E.mem (e.map p) H) (VpLocalTruth (.neg p.form) tsec fs)↔_
    rw [VpFullCore.form,Formula.satisfies_neg_iff]
    have code:∃B,∀d,M.mem d B↔M.mem d R∧VpLocalTruth p.form tsec fs d:=by
      change ∃B,∀d,M.mem d B↔M.mem d R∧GroundTruthAt (vpLocalForm p.form) (fin_cases tsec fs) d
      exact ground_truth_set Z (vpLocalForm_closed p.closed) (fin_cases tsec fs) R
    have no : GroundLarge (fun p=>E.mem (e.map p) H) (fun d=>¬VpLocalTruth p.form tsec fs d)↔
        ¬GroundLarge (fun p=>E.mem (e.map p) H) (VpLocalTruth p.form tsec fs) :=zhu_large_truth_not Z base.real body base.order base.gen code
    exact (large_truth_congr sub neg).trans (no.trans (not_congr (ih fs ss vals)))
  | conj p q ih iq=>
    have sec i:=zhu_class_value_section Z (vals i)
    obtain ⟨V,fn⟩:=zhu_class_common_functions Z ZE base (fin_cases tsec fs) (Fin.cases frm.sec sec)
    have both d (dd:M.mem d R):VpLocalTruth (.conj p.form q.form) tsec fs d↔
        VpLocalTruth p.form tsec fs d∧VpLocalTruth q.form tsec fs d:=ground_truth_conj Z fn dd
    change GroundLarge (fun p=>E.mem (e.map p) H) (VpLocalTruth (.conj p.form q.form) tsec fs)↔_
    rw [VpFullCore.form,Formula.satisfies_conj_iff]
    exact (large_truth_congr sub both).trans
      ((large_truth_and (fun p q h=>((base.order p q).mp h).2.2) base.gen).trans (and_congr (ih fs ss vals) (iq fs ss vals)))
  | ex p ih=>
    have sec i:=zhu_class_value_section Z (vals i)
    change GroundLarge (fun p=>E.mem (e.map p) H) (VpLocalTruth (.existsE p.form) tsec fs)↔_
    rw [VpFullCore.form,Formula.satisfies_exists_iff]
    constructor
    · rintro ⟨G,gu,hit⟩
      obtain ⟨g,gs,gr⟩:=zhu_class_local_witness Z base frm p.closed fs gu hit
      obtain ⟨b,bv⟩:=zhu_class_value_exists Z ZE base gs
      let y:(zhuClassModel Z ZE base).Domain:=⟨b,g,bv⟩
      let fs':Fin (_+1)→M.Domain:=fin_cases g fs
      let ss':Fin (_+1)→(zhuClassModel Z ZE base).Domain:=fin_cases y ss
      have vals':∀i,ZhuClassValue Z e R S o H (fs' i) (ss' i).val:=Fin.cases bv vals
      have large:GroundLarge (fun p=>E.mem (e.map p) H) (VpLocalTruth p.form tsec fs'):=by
        refine ⟨G,gu,fun d dg=>?_⟩
        obtain ⟨V,fn,loc⟩:=gs
        obtain ⟨z,_,dz⟩:=fn.2.1 d (sub G gu d dg)
        exact (zhu_class_local_witness_read Z frm p.closed fs sec ⟨V,fn,loc⟩ (sub G gu d dg)).mpr ⟨z,dz,gr d z dg dz⟩
      exact ⟨y,(ih fs' ss' vals').mp large⟩
    · rintro ⟨y,yes⟩
      obtain ⟨g,gv⟩:=y.property
      have gs:=zhu_class_value_section Z gv
      let fs':Fin (_+1)→M.Domain:=fin_cases g fs
      let ss':Fin (_+1)→(zhuClassModel Z ZE base).Domain:=fin_cases y ss
      have vals':∀i,ZhuClassValue Z e R S o H (fs' i) (ss' i).val:=Fin.cases gv vals
      obtain ⟨G,gu,hit⟩:=(ih fs' ss' vals').mpr yes
      refine ⟨G,gu,fun d dg=>?_⟩
      obtain ⟨z,dz,body⟩:=(zhu_class_local_witness_read Z frm p.closed fs sec gs (sub G gu d dg)).mp (hit d dg)
      exact (vp_local_exists_read p.closed tsec fs d).mpr ⟨z,body⟩

include Z ZE in
theorem zhu_class_full_los {e:FullMap M E} {w R S D b C μ P L o tsec:M.Domain}{H:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H) (frm:ZhuLocalFrame R S tsec)
    {n} (p:Formula 1 n) (cl:p.FreeClosed)
    (fs:Fin n→M.Domain) (ss:Fin n→(zhuClassModel Z ZE base).Domain)
    (vals:∀i,ZhuClassValue Z e R S o H (fs i) (ss i).val)
    (free:FreeVarId→(zhuClassModel Z ZE base).Domain):
    GroundLarge (fun p=>E.mem (e.map p) H) (VpLocalTruth p tsec fs)↔
      Formula.satisfies (⟨ss,free⟩:Env (zhuClassModel Z ZE base) n) p := by
  obtain ⟨q,qr⟩:=vp_full_core_conversion p cl
  have sec i:=zhu_class_value_section Z (vals i)
  exact (large_truth_congr (fun p pg=>((base.pc p).mp (base.gen.proper p pg).1).1)
    (fun d dd=>zhu_local_form_congr Z frm dd cl q.closed fs sec qr)).trans
    ((zhu_class_full_los_core Z ZE base frm q fs ss vals free).trans (qr _).symm)

#print axioms zhu_class_full_los_core
#print axioms zhu_class_full_los
end UltimateL.RouteCol
