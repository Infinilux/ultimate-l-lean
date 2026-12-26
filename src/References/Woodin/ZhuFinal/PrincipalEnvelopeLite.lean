import PrincipalTraceEnlarge
import UltimateL_WoodinGHTraceHeight
import UltimateL_WoodinGHRelativeDC
import UBOrdSCSHighHom
namespace UltimateL.RouteOrdGame
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.HODSeat.UBScaleSource
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

def HasPrincipalEnvelope {R Γ A S : M.Domain}
    (s : Seed (M:=M) A R S) (v γ E : (relativeModel Z S).Domain) : Prop :=
  ∃ B T, M.mem B Γ ∧ ∃ seed : Seed (M:=M) B R T,
    let P := relativeModel Z T
    let ZP := la_model_zf_l T Z seed.transitive
    let J' := kp_pair_l (ZF.modelsKP ZP)
    ∃ inc : FullMap (relativeModel Z S) P, (∀ x,(inc.map x).val=x.val) ∧ AD_d J' ∧
      Dc_d J' (inc.map v) ∧ Baire_d J' (inc.map v) (inc.map (s.real Z)) ∧
      ∃ θ,Theta J' (inc.map (s.real Z)) θ ∧ P.mem (inc.map γ) θ ∧
      GhTwoSuslin ZP (inc.map v) (inc.map (s.real Z)) (inc.map E)

set_option maxHeartbeats 2200000 in
theorem actual_principal_game_envelope {w R Γ A S T : M.Domain}
    (count : ∃ f : Nat → M.Domain,Function.Surjective f) (pc : Wd_proper_d (pairs C))
    (real : Baire_d J w R) (top : TopGamma (M:=M) w R Γ) (tr : Trace (M:=M) R Γ)
    (ag : M.mem A Γ) (s : Seed (M:=M) A R S) (big : Seed (M:=M) Γ R T) :
    let N := relativeModel Z S
    let W := la_model_zf_l S Z s.transitive
    ∀ (v θ γ E : N.Domain), Baire_d (kp_pair_l (ZF.modelsKP W)) v (s.real Z) →
      Theta (kp_pair_l (ZF.modelsKP W)) (s.real Z) θ → N.mem γ θ → N.MemberSubset E (s.real Z) →
      HasPrincipalEnvelope C (Γ:=Γ) s v γ E := by
  intro N W v θ γ E nr nt ng er
  let D := relativeModel Z T
  let ZD := la_model_zf_l T Z big.transitive
  obtain ⟨asub,aub⟩ := (top A).mp ag
  obtain ⟨aD,e,ce,rr,_⟩ := gh_trace_common_ad_scale_cover_l C count pc real top tr asub aub s big
  have adD := (ad_axiom_sat_l (ZF.modelsKP ZD)).mp aD
  obtain ⟨h,hd⟩ := reflect_reals Z ZD (la_inner_l Z big.transitive) (r:=big.real Z) real
  obtain rfl : h=e.map v := hd.1.eq_l ZD.1 (image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP ZD) nr.1)
  obtain ⟨η,dt⟩ := theta_exists ZD (big.real Z)
  have dg := alphabet_below_up ZD W e nr nt (rr.symm ▸ dt) ng
  obtain ⟨κ,F,gk,kt,neg,pos,notree⟩ := actual_common_two_signed_trees C count pc real top tr big
    (e.map v) η (e.map γ) (e.map E) hd dt dg (rr ▸ (image_subset_iff_l e.map e.inj e.full).mpr er)
  obtain ⟨B,P,bg,p,ap,bound⟩ := actual_cofinal_principal_extension C real top tr big ag (e.map v) η κ hd dt kt
  let L := relativeModel Z P
  let ZL := la_model_zf_l P Z p.transitive
  obtain ⟨j,cj⟩ := common_map Z s p ap
  obtain ⟨bs,ub⟩ := (top B).mp bg
  obtain ⟨_,d,cd,dr,_⟩ := gh_trace_common_ad_scale_cover_l C count pc real top tr bs ub p big
  have commuting (a : N.Domain) : d.map (j.map a)=e.map a :=
    Subtype.ext ((cd _).trans ((cj a).trans (ce a).symm))
  have rj : j.map (s.real Z)=p.real Z := Subtype.ext (cj (s.real Z))
  obtain ⟨l,lr⟩ := reflect_reals Z ZL (la_inner_l Z p.transitive) (r:=p.real Z) real
  obtain rfl : l=j.map v := lr.1.eq_l ZL.1 (image_omega_kp_l j.map j.inj j.full W (ZF.modelsKP ZL) nr.1)
  obtain ⟨θ',lt⟩ := theta_exists ZL (p.real Z)
  have ordκ := (image_ordinal_kp_iff_l Subtype.val (la_inner_l Z big.transitive).inj (la_inner_l Z big.transitive).full
    (ZF.modelsKP ZD) (ZF.modelsKP Z)).mp (dt.1.mem kt)
  let a : L.Domain := ⟨κ.val,la_ordinal_l P (ZF.models_kpi_l Z) p.transitive ordκ⟩
  have da : d.map a=κ := Subtype.ext (cd a)
  have at' : L.mem a θ' := bound θ' lt
  have hgt : L.mem (j.map γ) θ' := lt.1.transitive a at' (j.map γ)
    (d.mem.mp (da.symm ▸ commuting γ ▸ gk))
  have eqv := commuting v
  have eqE := commuting E
  have bigR := hd
  rw [← eqv,← dr] at bigR
  have op : GhOrdinaryProjection ZL (j.map v) a (j.map E) := same_small_tree_down ZD ZL d lr bigR adD lt
    at' (da.symm ▸ eqv.symm ▸ eqE.symm ▸ pos)
  let rrL := p.real Z
  let eeL := j.map E
  obtainₛ G,own := ⟪x ∈ rrL | x ∉ eeL⟫
  have eg : d.map G=F := by
    apply ZD.1.eq_of_same_members
    intro y
    constructor
    · intro yg
      obtain ⟨x,xg,rfl⟩ := (d.full G y).mp yg
      obtain ⟨xr,no⟩ := (own x).mp xg
      exact (neg _).mpr ⟨dr ▸ d.mem.mpr xr,fun xe=>no (d.mem.mp (eqE.symm ▸ xe))⟩
    · intro yf
      obtain ⟨yr,no⟩ := (neg y).mp yf
      obtain ⟨x,xr,rfl⟩ := (d.full (p.real Z) y).mp (dr.symm ▸ yr)
      exact d.mem.mpr ((own x).mpr ⟨xr,fun xe=>no (eqE ▸ d.mem.mpr xe)⟩)
  have dual : GhOrdinaryProjection ZL (j.map v) a G := same_small_tree_down ZD ZL d lr bigR adD lt at'
    (da.symm ▸ eqv.symm ▸ eg.symm ▸ notree)
  have adL := gh_trace_ad M C count pc ((satisfies_trace Z).mpr ⟨w,R,Γ,real,top,tr⟩) real bs ub p
  have dcL := gh_relative_dc C real bs p (j.map v) lr.1
  refine ⟨B,P,bg,p,j,cj,adL,dcL,rj.symm ▸ lr,θ',rj.symm ▸ lt,hgt,
    (image_subset_iff_l j.map j.inj j.full).mpr er,G,a,a,?_,lt.1.mem at',op,lt.1.mem at',dual⟩
  exact rj.symm ▸ own

#print axioms actual_principal_game_envelope
end UltimateL.RouteOrdGame
