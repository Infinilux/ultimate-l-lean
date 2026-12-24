import UltimateL_WoodinGHNormSuccessorFlatSeed
import UltimateL_WoodinGHLocalNameCover
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFinite

/-! A *single* bounded real program names the full rudimentary closure,
not just one finite substep. The finite table of values is bounded by the
old rud-closed object C itself. Its ordinal leaf tape is stored as a finite
prefix of an actual Baire real. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R f g e γ U V C D S F G : M.Domain}
variable (real : Baire_d J w R) (idx : Kc_index_d J w f g)
set_option maxHeartbeats 2700000

include Z in
theorem gh_norm_partial_names_clean (_tv : M.TransitiveSet V) (step : Jh_step_d V U)
    (ru : M.mem R U) (su : M.mem S U) (fu : M.mem F U) (names : GhNormPartialNames (M:=M) R S F) :
    ∃ H, M.mem H U ∧ M.IsSetSurjectiveOnto J H R S ∧
      ∀ i a b, Rd_entry_d i a H → Rd_entry_d i b H → a=b := by
  have rud := (jh_step_spec_l (ZF.models_kpi_l Z) step).1
  obtain ⟨P,pu,prod⟩ := gh_club_product Z rud ru su
  obtain ⟨A,au,aa⟩ := rud.exists_l K .diff fu pu fu
  obtain ⟨H,hu,hh⟩ := rud.exists_l K .diff fu au fu
  have cut p : M.mem p H ↔ M.mem p F ∧ M.mem p P := by
    rw [hh p];change (M.mem p F ∧ ¬M.mem p A) ↔ _
    rw [aa p]; change (M.mem p F ∧ ¬(M.mem p F ∧ ¬M.mem p P)) ↔ _
    exact ⟨fun ⟨pf,no⟩=>⟨pf,Classical.byContradiction (fun h=>no ⟨pf,h⟩)⟩,fun h=>⟨h.1,fun n=>n.2 h.2⟩⟩
  have edge i a : Rd_entry_d i a H ↔ M.mem i R ∧ M.mem a S ∧ Rd_entry_d i a F := by
    constructor
    · rintro ⟨p,ip,ph⟩
      obtain ⟨pf,pp⟩ := (cut p).mp ph
      obtain ⟨x,xr,y,ys,xy⟩ := (prod p).mp pp
      obtain ⟨rfl,rfl⟩ := J.injective ip xy
      exact ⟨xr,ys,p,ip,pf⟩
    · rintro ⟨ir,as',p,ip,pf⟩
      exact ⟨p,ip,(cut p).mpr ⟨pf,(prod p).mpr ⟨i,ir,a,as',ip⟩⟩⟩
  refine ⟨H,hu,?_,?_⟩
  · intro a as'
    obtain ⟨i,ir,ia⟩ := names.1 a as'
    exact ⟨i,ir,(edge i a).mpr ⟨ir,as',ia⟩⟩
  · intro i a b ia ib
    obtain ⟨ir,as',fa⟩ := (edge i a).mp ia
    obtain ⟨_,bs,fb⟩ := (edge i b).mp ib
    exact names.unique Z ir as' bs fa fb

set_predicate GhNormProgRead / ghNormProgRead_m (w R f g e C γ F G k z) in M using Z :=
  ⟪∃ t ∈ R, ∃ h ∈ R, ∃ v ∈ R, ∃ r ∈ R, ∃ n ∈ w, ∃ p ∈ C,
    GhCodePair(w,f,g,t,h,k) ∧ GhCodePair(w,f,g,v,r,h) ∧ rd_entry0_sat_l(e,n,t) ∧ Fn0_d(n,γ,p) ∧
    (∀ i ∈ n, ∀ a ∈ γ, rd_entry0_sat_l(i,a,p) → rd_entry0_sat_l(i,a,v)) ∧
      GhLNRead(w,f,g,R,C,γ,F,G,C,p,r,z)⟫

private theorem prog_delta {d} (w R f g e C γ F G k z : Term d) :
    (ghNormProgRead_m w R f g e C γ F G k z).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .conj (gh_norm_successor_pair_delta ..) <| .conj (gh_norm_successor_pair_delta ..) <|
    .conj (rd_entry0_delta_l ..) <| .conj (fn0_delta_l ..) <|
    .conj (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))) (gh_ln_read_delta ..)

include real idx in
private theorem prog_one {k x y : M.Domain}
    (field : ∀ i a b, Rd_entry_d i a F → Rd_entry_d i b F → a=b)
    (stages : ∀ i a b, Rd_entry_d i a G → Rd_entry_d i b G → a=b)
    (hx : GhNormProgRead w R f g e C γ F G k x) (hy : GhNormProgRead w R f g e C γ F G k y) : x=y := by
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  obtain ⟨t,tr,h,hr,v,vr,r,rr,n,_,p,_,th,pr,tn,pn,pv,xx⟩ := hx
  obtain ⟨t',tr',h',hr',v',vr',r',rr',n',_,p',_,th',pr',tn',pn',pv',yy⟩ := hy
  obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf t tr) (rf h hr) (rf t' tr') (rf h' hr') th th'
  obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf v vr) (rf r rr) (rf v' vr') (rf r' rr') pr pr'
  obtain rfl := ((real.2 t).mp tr).1.2 e n n' tn tn'
  have eq : p=p' := pn.ext_l Z.1 pn' (by
    intro i ii
    obtain ⟨a,ag,ia⟩ := pn.2.1 i ii
    obtain ⟨b,bg,ib⟩ := pn'.2.1 i ii
    have eq := ((real.2 v).mp vr).1.2 i a b (pv i ii a ag ia) (pv' i ii b bg ib)
    exact ⟨a,ia,eq.symm ▸ ib⟩)
  exact gh_ln_read_unique Z real idx field stages xx (eq ▸ yy)

include real idx in
theorem gh_norm_program_names_full (tv : M.TransitiveSet V) (level : Jh_step_d V U)
    (ru : M.mem R U) (cu : M.mem C U) (gu : M.mem G U) (fu : M.mem F U)
    (γu : M.mem γ U) (small : M.MemberSubset γ w) (γc : M.MemberSubset γ C)
    (nonzero : ∃ i, M.mem i γ) (nc : ∃ y, M.mem y C) (rudC : Rd_closed_d C)
    (closure : Rd_closure_d D C) (gen : ∀ y, M.mem y D ↔ M.mem y S ∨ ∃ i, M.mem i γ ∧ Rd_entry_d i y G)
    (onto : M.IsSetSurjectiveOnto J F R S)
    (field : ∀ i a b, Rd_entry_d i a F → Rd_entry_d i b F → a=b)
    (stages : ∀ i a b, Rd_entry_d i a G → Rd_entry_d i b G → a=b) :
    ∃ H, M.mem H U ∧ GhNormPartialNames (M:=M) R C H := by
  let kpi := ZF.models_kpi_l Z
  have tr := jh_step_transitive_l kpi tv level
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real (jh_step_spec_l kpi level).1 ru
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  obtain ⟨e,_,ew⟩ := real.1.1.1
  let φ : Delta0BinarySchema 9 := {
    code := closedₛ ghNormProgRead_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 1) .newest
    delta0 := deltaₛ prog_delta .. }
  let ρ : Env M 9 := ⟨fun i=>[w,R,f,g,e,C,γ,F,G].get i,fun _=>w⟩
  obtain ⟨H,hu,hh⟩ := gh_norm_successor_binary Z tv level ru cu φ ρ
    (Fin.cases wu (Fin.cases ru (Fin.cases (tr R ru f fr) (Fin.cases (tr R ru g gr)
      (Fin.cases (tr w wu e ew) (Fin.cases cu (Fin.cases γu (Fin.cases fu (Fin.cases gu (fun i=>i.elim0))))))))))
  have read {q y} (qr : M.mem q R) (yc : M.mem y C) : Rd_entry_d q y H ↔ GhNormProgRead w R f g e C γ F G q y := by
    rw [hh q y qr yc]; simp only [φ,schema_eval]; apply ghNormProgRead_sat_l <;> first | exact Z | exact K | exact Z.1
  obtain ⟨default,dc⟩ := nc
  refine ⟨H,hu,?_,fun q qr x xc y yc qx qy=>(gh_norm_obj_eq Z).mpr
    (prog_one Z real idx field stages ((read qr xc).mp qx) ((read qr yc).mp qy))⟩
  intro y yc
  obtain ⟨A,space⟩ := ZF.fseq_space_exists_l J Z real.1 C
  obtain ⟨P,words⟩ := ZF.fseq_space_exists_l J Z real.1 γ
  obtain ⟨p,pp,r,rr,q,qr,s,sr,qs,n,nw,L,_,run,j,jn,jq,jy⟩ :=
    gh_ln_cover Z real idx space words nonzero closure gen onto yc
  have pf := fn0_function_l K run.1
  have pc := rd_finite_seq_mem_l Z real.1 rudC dc nw (pf.mono_target_l J γc)
  have lc := rd_finite_seq_mem_l Z real.1 rudC dc nw (fn0_function_l K run.2.1)
  obtain ⟨v,fill,vf⟩ := Internal.senv_fill_exists_l J Z (ω:=w) (pf.mono_target_l J small) ew
  have vr := (real.2 v).mpr vf
  obtain ⟨t,tf,tRead⟩ := fn0_constant_l K (A:=w) nw
  have tt := (real.2 t).mpr (fn0_function_l K tf)
  obtain ⟨h,vp⟩ := gh_codePair_exists Z real.1 idx (fn0_of_function_l K vf) (fn0_of_function_l K ((real.2 r).mp rr))
  have hr := (real.2 _).mpr (fn0_function_l K vp.1)
  obtain ⟨a,tag⟩ := gh_codePair_exists Z real.1 idx tf vp.1
  have ar := (real.2 a).mpr (fn0_function_l K tag.1)
  exact ⟨a,ar,(read ar yc).mpr
    ⟨t,tt,h,hr,v,vr,r,rr,n,nw,p,pc,tag,vp,(tRead e n).mpr ⟨ew,rfl⟩,run.1,
      fun i ii b _ ib => (fill.2 i b).mpr ⟨real.1.transitive K n nw i ii,.inl ⟨ii,ib⟩⟩,
      q,qr,s,sr,qs,n,nw,L,lc,run,j,jn,jq,jy⟩⟩

#print axioms gh_norm_partial_names_clean
#print axioms gh_norm_program_names_full
end UltimateL.Intro.RankMarker
