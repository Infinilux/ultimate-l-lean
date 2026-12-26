import UltimateL_WoodinGHNormAssignmentShelf
import UltimateL_WoodinGHNormSuccessorFlatSeed
import UltimateL_WoodinGHLocalNamePack
import UltimateL_WoodinGHCountedQuery

/-! If the original Jensen successor internally real-names Y then it
contains the full **ambient** Y^omega, not merely its own sequences;
it also real-names the entire function space there. The naming graph
of Y need not itself belong to Y or to the eventual hull. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1800000

set_predicate GhNormOmegaNameRow / ghNormOmegaNameRow_m (w R f g Y G c p) in M :=
  ⟪∃ i ∈ w, ∃ y ∈ Y, kpair0_sat_l(p,i,y) ∧ ∃ r ∈ R,
    GhLNPayload(w,f,g,c,i,r) ∧ rd_entry0_sat_l(r,y,G)⟫

theorem gh_norm_omega_name_row_delta {n} (w R f g Y G c p : Term n) :
    (ghNormOmegaNameRow_m w R f g Y G c p).IsDelta0 := .existsMem _ (.existsMem _
      (.conj (kpair0_delta_l ..) (.existsMem _ (.conj (gh_ln_payload_delta ..) (rd_entry0_delta_l ..)))))

set_predicate GhNormOmegaName / ghNormOmegaName_m (w R f g Y G P c h) in M :=
  ⟪∀ p ∈ P, p ∈ h ↔ GhNormOmegaNameRow(w,R,f,g,Y,G,c,p)⟫

theorem gh_norm_omega_name_delta {n} (w R f g Y G P c h : Term n) :
    (ghNormOmegaName_m w R f g Y G P c h).IsDelta0 := .forallMem _ (.iff (.mem ..) (gh_norm_omega_name_row_delta ..))

theorem gh_norm_omega_code {w R f g Y G h : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (dc : Dc_d J w) (names : GhNormPartialNames (M:=M) R Y G) (fn : M.IsSetFunctionFromTo J h w Y) :
    ∃ c,M.mem c R ∧ ∀ p, M.mem p h ↔ GhNormOmegaNameRow (M:=M) w R f g Y G c p := by
  obtainₛ B,join := ⟪w ∪ R⟫
  obtainₛ Q,_rel,read := ⟪i,r ∈ B | ∃y∈Y,rd_entry0_sat_l(i,y,h) ∧ rd_entry0_sat_l(r,y,G)⟫ using J
  have total i (iw : M.mem i w) : ∃r,M.mem r R ∧ Rd_entry_d i r Q := by
    obtain ⟨y,yy,iy⟩ := fn.2.2 i iw
    obtain ⟨r,rr,ry⟩ := names.1 y yy
    exact ⟨r,rr,(read i r).mpr ⟨(join i).mpr (.inl iw),(join r).mpr (.inr rr),y,yy,iy,ry⟩⟩
  obtain ⟨S,sn,all⟩ := dc_uniformize_l Z real.1 dc total
  obtain ⟨c,cr,code⟩ := gh_ln_matrix Z real idx (fn0_function_l K sn)
  refine ⟨c,cr,fun p=>⟨?_,?_⟩⟩
  · intro ph
    obtain ⟨i,y,pc⟩ := fn.1.1 p ph
    have iy : Rd_entry_d i y h := ⟨p,pc,ph⟩
    have iw := fn.input_mem_of_pairMember iy
    obtain ⟨r,rr,ir⟩ := sn.2.1 i iw
    obtain ⟨_,_,v,_,iv,rv⟩ := (read i r).mp (all i r ir)
    exact ⟨i,iw,y,fn.output_mem_of_pairMember iy,pc,r,rr,code i r ir,fn.1.2 _ _ _ iv iy ▸ rv⟩
  · rintro ⟨i,iw,y,yy,pc,r,rr,rc,ry⟩
    obtain ⟨s,sr,is⟩ := sn.2.1 i iw
    obtain rfl := gh_ln_payload_unique Z real sr rr (code i s is) rc
    obtain ⟨_,_,v,vy,iv,sv⟩ := (read i s).mp (all i s is)
    obtain rfl := names.unique Z sr vy yy sv ry
    obtain ⟨p',pc',m⟩ := iv
    exact kpair_unique_l M Z.1 pc' pc ▸ m

theorem gh_norm_successor_named_omega_stock {V U w R f g Y G : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w)
    (tv : M.TransitiveSet V) (step : Jh_step_d V U) (ru : M.mem R U)
    (yu : M.mem Y U) (gu : M.mem G U) (names : GhNormPartialNames (M:=M) R Y G) :
    ∃ E N, M.mem E U ∧ M.IsFunctionSpace J E w Y ∧ M.mem N U ∧ GhNormPartialNames (M:=M) R E N := by
  have tr := jh_step_transitive_l K₁ tv step
  have rud := (jh_step_spec_l K₁ step).1
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real rud ru
  have fu := tr R ru f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have gu' := tr R ru g ((real.2 g).mpr (fn0_function_l K idx.snd))
  obtain ⟨P,pu,prod⟩ := gh_club_product Z rud wu yu
  let φ : Delta0BinarySchema 6 := {
    code := closedₛ ghNormOmegaNameRow_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest (.bound 1)
    delta0 := deltaₛ gh_norm_omega_name_row_delta .. }
  let ρ : Env M 6 := ⟨fun j=>[w,R,f,g,Y,G].get j,fun _=>w⟩
  obtain ⟨D,du,shelf⟩ := gh_norm_successor_row_shelf Z tv step pu ru φ ρ
    (Fin.cases wu (Fin.cases ru (Fin.cases fu (Fin.cases gu' (Fin.cases yu (Fin.cases gu (fun j=>j.elim0)))))))
  have below {h} (fn : M.IsSetFunctionFromTo J h w Y) : M.MemberSubset h P := by
    intro p ph
    obtain ⟨n,y,pc⟩ := fn.1.1 p ph
    have ny : Rd_entry_d n y h := ⟨p,pc,ph⟩
    exact (prod p).mpr ⟨n,fn.input_mem_of_pairMember ny,y,fn.output_mem_of_pairMember ny,pc⟩
  have cover h (fn : M.IsSetFunctionFromTo J h w Y) : M.mem h D := by
    obtain ⟨c,cr,code⟩ := gh_norm_omega_code Z real idx dc names fn
    obtain ⟨k,kd,bnd,val⟩ := shelf c cr
    have eq : k=h := by
      apply Z.1.eq_of_same_members
      intro p
      have law (pp : M.mem p P) : M.mem p k ↔ M.mem p h := (val p pp).trans (by
        simp only [φ,schema_eval,ghNormOmegaNameRow_sat_l Z.1];exact (code p).symm)
      exact ⟨fun pk=>(law (bnd p pk)).mp pk,fun ph=>(law (below fn p ph)).mpr ph⟩
    exact eq ▸ kd
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ fn0_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ fn0_delta_l .. }
  let η : Env M 2 := ⟨fun j=>[w,Y].get j,fun _=>w⟩
  obtain ⟨E,eu,eq⟩ := gh_norm_successor_separation Z tv step du ψ η (Fin.cases wu (Fin.cases yu (fun j=>j.elim0)))
  have space : M.IsFunctionSpace J E w Y := by
    intro h
    have law : M.mem h E ↔ M.mem h D ∧ Fn0_d w Y h := by
      rw [eq];simp only [ψ,schema_eval,fn0_sat_l Z.1];rfl
    exact law.trans ⟨fun v=>fn0_function_l K v.2,fun fn=>⟨cover h fn,fn0_of_function_l K fn⟩⟩
  let τ : Delta0BinarySchema 7 := {
    code := closedₛ ghNormOmegaName_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest
    delta0 := deltaₛ gh_norm_omega_name_delta .. }
  let ε : Env M 7 := ⟨fun j=>[w,R,f,g,Y,G,P].get j,fun _=>w⟩
  obtain ⟨N,nu,tab⟩ := gh_norm_successor_binary Z tv step ru eu τ ε
    (Fin.cases wu (Fin.cases ru (Fin.cases fu (Fin.cases gu' (Fin.cases yu (Fin.cases gu (Fin.cases pu (fun j=>j.elim0))))))))
  have edge c h (cr : M.mem c R) (he : M.mem h E) : Rd_entry_d c h N ↔
      GhNormOmegaName (M:=M) w R f g Y G P c h := by
    rw [tab c h cr he];simp only [τ,schema_eval,ghNormOmegaName_sat_l Z.1];rfl
  refine ⟨E,N,eu,space,nu,?_,?_⟩
  · intro h he
    obtain ⟨c,cr,read⟩ := gh_norm_omega_code Z real idx dc names ((space h).mp he)
    exact ⟨c,cr,(edge c h cr he).mpr fun p _=>read p⟩
  · intro c cr h he k ke ch ck
    apply (gh_norm_obj_eq Z).mpr
    apply Z.1.eq_of_same_members
    intro p
    have law (pp : M.mem p P) := (((edge c h cr he).mp ch p pp).trans ((edge c k cr ke).mp ck p pp).symm)
    exact ⟨fun ph=>(law (below ((space h).mp he) p ph)).mp ph,
      fun pk=>(law (below ((space k).mp ke) p pk)).mpr pk⟩

#print axioms gh_norm_omega_code
#print axioms gh_norm_successor_named_omega_stock
end UltimateL.Intro.RankMarker
