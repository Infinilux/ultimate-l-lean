import ColumnDirectClassAtom
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3200000

include Z in
theorem vp_class_full_los_core {w cf x D A a U o tsec:M.Domain}
    (base:VpDirectBase Z w x cf D A a o U) (frm:VpLocalFrame cf x D tsec)
    {n} (p:VpFullCore n)
    (fs:Fin n→M.Domain) (ss:Fin n→(vpClassModel Z base).Domain)
    (vals:∀i,VpClassValue Z cf x D a U o (fs i) (ss i).val)
    (free:FreeVarId→(vpClassModel Z base).Domain):
    GroundLarge (M.mem · U) (VpLocalTruth p.form tsec fs)↔
      Formula.satisfies (⟨ss,free⟩:Env (vpClassModel Z base) n) p.form := by
  have sub P pu:=base.ultra.1.1 P pu
  induction p with
  | atom p de cl=>exact vp_class_delta_los_model Z base frm de cl fs ss vals free
  | neg p ih=>
    have sec i:=vp_class_value_section Z (vals i)
    obtain ⟨V,fn⟩:=vp_class_common_functions Z base (fin_cases tsec fs) (Fin.cases frm.sec sec)
    have neg d (dd:M.mem d D):VpLocalTruth (.neg p.form) tsec fs d↔¬VpLocalTruth p.form tsec fs d :=
      ground_truth_neg Z fn dd
    change GroundLarge (M.mem · U) (VpLocalTruth (.neg p.form) tsec fs)↔_
    rw [VpFullCore.form,Formula.satisfies_neg_iff]
    have code:∃B,∀d,M.mem d B↔M.mem d D∧VpLocalTruth p.form tsec fs d:=by
      change ∃B,∀d,M.mem d B↔M.mem d D∧GroundTruthAt (vpLocalForm p.form) (fin_cases tsec fs) d
      exact ground_truth_set Z (vpLocalForm_closed p.closed) (fin_cases tsec fs) D
    have no : GroundLarge (M.mem · U) (fun d=>¬VpLocalTruth p.form tsec fs d)↔
        ¬GroundLarge (M.mem · U) (VpLocalTruth p.form tsec fs) :=vp_mu_large_not Z base.ultra code
    exact (large_truth_congr sub neg).trans (no.trans (not_congr (ih fs ss vals)))
  | conj p q ih iq=>
    have sec i:=vp_class_value_section Z (vals i)
    obtain ⟨V,fn⟩:=vp_class_common_functions Z base (fin_cases tsec fs) (Fin.cases frm.sec sec)
    have both d (dd:M.mem d D):VpLocalTruth (.conj p.form q.form) tsec fs d↔
        VpLocalTruth p.form tsec fs d∧VpLocalTruth q.form tsec fs d:=ground_truth_conj Z fn dd
    change GroundLarge (M.mem · U) (VpLocalTruth (.conj p.form q.form) tsec fs)↔_
    rw [VpFullCore.form,Formula.satisfies_conj_iff]
    exact (large_truth_congr sub both).trans
      ((vp_mu_large_and base.ultra.1).trans (and_congr (ih fs ss vals) (iq fs ss vals)))
  | ex p ih=>
    have sec i:=vp_class_value_section Z (vals i)
    change GroundLarge (M.mem · U) (VpLocalTruth (.existsE p.form) tsec fs)↔_
    rw [VpFullCore.form,Formula.satisfies_exists_iff]
    constructor
    · rintro ⟨G,gu,hit⟩
      obtain ⟨g,gs,gr⟩:=vp_class_local_witness Z base frm.read p.closed fs gu hit
      obtain ⟨b,bv⟩:=vp_class_value_exists Z base gs
      let y:(vpClassModel Z base).Domain:=⟨b,g,bv⟩
      let fs':Fin (_+1)→M.Domain:=fin_cases g fs
      let ss':Fin (_+1)→(vpClassModel Z base).Domain:=fin_cases y ss
      have vals':∀i,VpClassValue Z cf x D a U o (fs' i) (ss' i).val:=Fin.cases bv vals
      have large:GroundLarge (M.mem · U) (VpLocalTruth p.form tsec fs'):=by
        refine ⟨G,gu,fun d dg=>?_⟩
        obtain ⟨V,fn,loc⟩:=gs
        obtain ⟨z,_,dz⟩:=fn.2.1 d (sub G gu d dg)
        exact (vp_class_local_witness_read Z base frm p.closed fs sec ⟨V,fn,loc⟩ (sub G gu d dg)).mpr ⟨z,dz,gr d z dg dz⟩
      exact ⟨y,(ih fs' ss' vals').mp large⟩
    · rintro ⟨y,yes⟩
      obtain ⟨g,gv⟩:=y.property
      have gs:=vp_class_value_section Z gv
      let fs':Fin (_+1)→M.Domain:=fin_cases g fs
      let ss':Fin (_+1)→(vpClassModel Z base).Domain:=fin_cases y ss
      have vals':∀i,VpClassValue Z cf x D a U o (fs' i) (ss' i).val:=Fin.cases gv vals
      obtain ⟨G,gu,hit⟩:=(ih fs' ss' vals').mpr yes
      refine ⟨G,gu,fun d dg=>?_⟩
      obtain ⟨z,dz,body⟩:=(vp_class_local_witness_read Z base frm p.closed fs sec gs (sub G gu d dg)).mp (hit d dg)
      exact (vp_local_exists_read p.closed tsec fs d).mpr ⟨z,body⟩

include Z in
theorem vp_class_full_los {w cf x D A a U o tsec:M.Domain}
    (base:VpDirectBase Z w x cf D A a o U) (frm:VpLocalFrame cf x D tsec)
    {n} (p:Formula 1 n) (cl:p.FreeClosed)
    (fs:Fin n→M.Domain) (ss:Fin n→(vpClassModel Z base).Domain)
    (vals:∀i,VpClassValue Z cf x D a U o (fs i) (ss i).val)
    (free:FreeVarId→(vpClassModel Z base).Domain):
    GroundLarge (M.mem · U) (VpLocalTruth p tsec fs)↔
      Formula.satisfies (⟨ss,free⟩:Env (vpClassModel Z base) n) p := by
  obtain ⟨q,qr⟩:=vp_full_core_conversion p cl
  have sec i:=vp_class_value_section Z (vals i)
  exact (large_truth_congr (fun P pu=>base.ultra.1.1 P pu)
    (fun d dd=>vp_local_form_congr Z base.cfFn frm dd cl q.closed fs sec qr)).trans
    ((vp_class_full_los_core Z base frm q fs ss vals free).trans (qr _).symm)

#print axioms vp_class_full_los_core
#print axioms vp_class_full_los
end UltimateL.RouteCol

