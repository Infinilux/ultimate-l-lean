import UltimateL_WoodinGHNormIntrinsicSelected

/-! A single real-named chart and its actual Jensen recursion certificate already
contain every earlier true stage. A change of the stage marker does not require
a new hull, a new graph of memberships, or a new recursion certificate. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead
local_alias "ev" => ghNormExternalEval ghNormActualWindowRead

include Z in
theorem gh_norm_chart_earlier_stage {S T A F W β α U : M.Domain}
    (tr : M.TransitiveSet T) (ft : M.mem F T)
    (cert : Rc_cert_d ja_op_s (ja_env_l S) A F W) (ba : M.mem β A)
    (ab : M.mem α β) (stage : Ja_d S α U) :
    M.mem α A ∧ Rd_entry_d α U F ∧ M.mem α T ∧ M.mem U T := by
  have aa := cert.hereditary β ba α ab
  obtain ⟨V,_,vv⟩ := cert.function.2.1 α aa
  have jv : Relative.Ja_value_d S α V := (rc_value_sat_l Z.1 ..).mpr (cert.value_l vv)
  obtain rfl : V=U := ja_value_unique_l S (ZF.models_kpi_l Z) jv stage.2
  exact ⟨aa,vv,rd_entry_transitive_l tr ft vv⟩

/- The new packet may be a pullback of the entire old oracle, including
all uninspected lanes; no equality of the whole oracle to a specially
clean two-column encoding is assumed. Only this actual (passing) row is
required to read at the earlier stage. -/
set_option maxHeartbeats 1300000 in
theorem gh_norm_earlier_raw_of_row {w R I x f g H H' B P S β D α U t T L G A F W r E : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (frame : GhNormActualFrame Z R I H B P S β D t)
    (base : GhNormChartBase (M:=M) w R f g T L G)
    (st : M.mem S T) (at' : M.mem A T) (ft : M.mem F T) (wt : M.mem W T)
    (cert : Rc_cert_d ja_op_s (ja_env_l S) A F W) (ba : M.mem β A)
    (ab : M.mem α β) (stage : Ja_d S α U) (tu : M.mem t U)
    (sub : M.MemberSubset H' R) (tags : GhNormChartTags (M:=M) w R f g H' L G U t)
    (rr : M.mem r R) (er : M.MemberSubset E R) (goal : GhFixedGoal (M:=M) x f g E R)
    (least : ∀ Y, M.MemberSubset Y R → GhFixedGoal (M:=M) x f g Y R → GhSignedReducible Z R I E Y)
    (read : ∀ z, M.mem z R → (M.mem z E ↔ St_d U ghNormODRealRead_m (fun i => [z,r,t].get i))) :
    GhNormActualRaw Z ev w R I x f g H' B α t := by
  obtain ⟨_,br,cone,seed,_,ot,_,_⟩ := frame
  have sd : Seed (M:=M) P R S := seed
  have rs : M.mem R S := by
    obtain ⟨p,hp,tc⟩ := sd
    exact tc.1 p tc.2.1 R ((hp R).mpr (.inr rfl))
  have ru : M.MemberSubset R U := fun z zr =>
    ja_seed_l S (ZF.models_kpi_l Z) stage.2 z (sd.transitive R rs z zr)
  obtain ⟨aa,au,atT,_⟩ := gh_norm_chart_earlier_stage Z base.2.1 ft cert ba ab stage
  refine ⟨?_,P,S,U,T,L,G,⟨sub,br,cone,sd,stage,ot,tu,ru⟩,base,tags,st,atT,A,at',F,ft,W,wt,cert,aa,au⟩
  apply (gh_norm_admitted_pass_iff Z _ w R I x f g H').mpr
  refine ⟨r,E,rr,er,?_,goal,least⟩
  intro z zr
  have same c (p : GhCodePair w f g r z c) := (read z zr).trans
    (gh_norm_actual_packet_reads Z real idx sub xr base tags rr zr p).symm
  constructor
  · intro ez
    obtain ⟨c,p⟩ := gh_codePair_exists Z real.1 idx
      (fn0_of_function_l K ((real.2 r).mp rr)) (fn0_of_function_l K ((real.2 z).mp zr))
    exact ⟨c,(real.2 c).mpr (fn0_function_l K p.1),p,(same c p).mp ez⟩
  · rintro ⟨c,_,p,y⟩
    exact (same c p).mpr y

#print axioms gh_norm_chart_earlier_stage
#print axioms gh_norm_earlier_raw_of_row
end UltimateL.Intro.RankMarker
