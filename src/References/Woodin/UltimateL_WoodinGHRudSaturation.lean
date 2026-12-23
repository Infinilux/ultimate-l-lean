import UltimateL_WoodinGHRudDCStages
/-! One sequence *inside* M, chosen by its existing full DC on a bounded
set of candidate charts. No sequence of homogeneous trees is selected,
and there is no claim that the individual inclusion steps are minimal. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g T S F C V L : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)

include real ad dc th idx in
set_option maxHeartbeats 1250000 in
theorem gh_rud_stage_lifts
    (seqF : M.IsSetFunctionFromTo J L w V)
    (step : ∀ i j G H, M.SuccessorOf j i → Rd_entry_d i G L → Rd_entry_d j H L →
      GhRudChartAdvance Z w R θ f g G H) :
    ∀ j, M.mem j w → ∀ H, Rd_entry_d j H L → ∀ i, (i=j ∨ M.mem i j) →
      ∀ F, Rd_entry_d i F L → GhStageLift Z w R θ f g F H := by
  apply real.1.induction (fun j => ∀ H, Rd_entry_d j H L → ∀ i, (i=j ∨ M.mem i j) →
      ∀ F, Rd_entry_d i F L → GhStageLift Z w R θ f g F H)
  · obtainₛ B,bb := ⟪j ∈ w | ∀ H, rd_entry0_sat_l(j,H,L) → ∀ i, (GhEqual(i,j) ∨ i ∈ j) →
      ∀ F, rd_entry0_sat_l(i,F,L) → GhStageLift(w,R,θ,f,g,F,H)⟫ using J
    exact ⟨B,bb⟩
  · intro e emp H eh i le F ih
    rcases le with rfl|lt
    · exact (seqF.1.2 i F H ih eh) ▸ gh_stage_lift_id Z real ad dc th idx F
    · exact (emp _ lt).elim
  · intro k kw ih j sj H jh i ij F iff'
    rcases ij with rfl|lt
    · exact (seqF.1.2 i F H iff' jh) ▸ gh_stage_lift_id Z real ad dc th idx F
    · obtain ⟨G,_,kg⟩ := seqF.2.2 k kw
      have ik : i=k ∨ M.mem i k := ((sj i).mp lt).elim Or.inr (fun eq => Or.inl (Z.1.eq_of_same_members _ _ eq))
      exact gh_stage_lift_comp Z real ad dc th idx (ih G kg i ik F iff') (step k j G H sj kg jh).1

include real in
set_option maxHeartbeats 1800000 in
theorem gh_rud_saturation_range (rc : Rd_closure_d T C)
    (onto : M.IsSetSurjectiveOnto J F R T)
    (seqF : M.IsSetFunctionFromTo J L w V)
    (vr : ∀ H, M.mem H V → M.IsSetFunctionFromTo J H R C)
    (zero : ∀ e, (∀ a, ¬ M.mem a e) → Rd_entry_d e F L)
    (stamp : ∀ i, M.mem i w → ∀ H, Rd_entry_d i H L → GhFixedStarStamp Z w R θ f g S H)
    (lift : ∀ j, M.mem j w → ∀ H, Rd_entry_d j H L → ∀ i, (i=j ∨ M.mem i j) →
      ∀ F, Rd_entry_d i F L → GhStageLift Z w R θ f g F H)
    (step : ∀ i j H G, M.SuccessorOf j i → Rd_entry_d i H L → Rd_entry_d j G L →
        GhRudChartAdvance Z w R θ f g H G) :
    M.TransitiveSet C ∧ ∀ z, M.mem z C ↔ GhOmegaHit (M:=M) w R L z := by
  obtainₛ U,ur := ⟪z ∈ C | GhOmegaHit(w,R,L,z)⟫
  have law z : M.mem z U ↔ GhOmegaHit (M:=M) w R L z := (ur z).trans (and_iff_right_of_imp
    (fun ⟨i,_,H,ih,p,_,pz⟩ => (vr H (seqF.output_mem_of_pairMember ih)).output_mem_of_pairMember pz))
  have ordered {i j} (iw : M.mem i w) (jw : M.mem j w) :
      ∃ k, M.mem k w ∧ (i=k ∨ M.mem i k) ∧ (j=k ∨ M.mem j k) := by
    have ord := real.1.isOrdinal K
    rcases KP.ordinal_trichotomy_l K (ord.mem iw) (ord.mem jw) with rfl|lt|gt
    · exact ⟨i,iw,.inl rfl,.inl rfl⟩
    · exact ⟨j,jw,.inr lt,.inl rfl⟩
    · exact ⟨i,iw,.inl rfl,.inr gt⟩
  let atStage z i := ∃ H, Rd_entry_d i H L ∧ ∃ p, M.mem p R ∧ Rd_entry_d p z H
  have fwd {z i k} (kw : M.mem k w) (le : i=k ∨ M.mem i k) (v : atStage z i) : atStage z k := by
    obtain ⟨H,ih,p,pr,pz⟩ := v
    obtain ⟨G,_,kg⟩ := seqF.2.2 k kw
    obtain ⟨_,_,tot,rules⟩ := lift k kw G kg i le H ih
    obtain ⟨q,qr,got⟩ := tot p pr
    exact ⟨G,kg,q,qr,(rules p pr q qr got z).mp pz⟩
  have tr : M.TransitiveSet U := by
    intro z zu y yz
    obtain ⟨i,iw,H,ih,p,_,pz⟩ := (law z).mp zu
    obtain ⟨D,_,_,_,_,wc,_⟩ := stamp i iw H ih
    obtain ⟨q,qr,qy⟩ := wc.onto y (wc.transitive z (wc.function.bound_l pz).2 y yz)
    exact (law y).mpr ⟨i,iw,H,ih,q,qr,qy⟩
  have tu : M.MemberSubset T U := by
    intro z zt
    obtain ⟨e,ee,ew⟩ := real.1.1.1
    obtain ⟨p,pr,pz⟩ := onto z zt
    exact (law z).mpr ⟨e,ew,F,zero e ee,p,pr,pz⟩
  have closed : Rd_closed_d U := by
    intro k a b c au bu cu z op
    obtain ⟨i,iw,atI⟩ := (law a).mp au
    obtain ⟨j,jw,atJ⟩ := (law b).mp bu
    obtain ⟨n,nw,atN⟩ := (law c).mp cu
    obtain ⟨m,mw,im,jm⟩ := ordered iw jw
    obtain ⟨l,lw,ml,nl⟩ := ordered mw nw
    obtain ⟨H,lh,p,_,pa⟩ := fwd lw ml (fwd mw im atI)
    obtain ⟨H',lh',q,_,qb⟩ := fwd lw ml (fwd mw jm atJ)
    obtain ⟨H'',lh'',r,_,rc'⟩ := fwd lw nl atN
    obtain rfl := seqF.1.2 l H H' lh lh'
    obtain rfl := seqF.1.2 l H H'' lh lh''
    obtain ⟨l',sl,lw'⟩ := real.1.1.2 l lw
    obtain ⟨G,_,lg⟩ := seqF.2.2 l' lw'
    obtain ⟨_,D,chart,push⟩ := step l l' H G sl lh lg
    obtain ⟨_,_,_,wc,_⟩ := chart
    have zd : Rd_value_d D z := ⟨k,a,b,c,(wc.function.bound_l pa).2,(wc.function.bound_l qb).2,(wc.function.bound_l rc').2,op⟩
    obtain ⟨x,xr,xz⟩ := push z zd
    exact (law z).mpr ⟨l',lw',G,lg,x,xr,xz⟩
  have cu := (rd_closure_spec_l (ZF.models_kpi_l Z) rc).2.2 U closed tu
  have eq := Z.1.eq_of_same_members C U (fun z => ⟨cu z,fun zu => ((ur z).mp zu).1⟩)
  exact eq ▸ ⟨tr,law⟩

#print axioms gh_rud_saturation_range
end UltimateL.Intro.RankMarker
