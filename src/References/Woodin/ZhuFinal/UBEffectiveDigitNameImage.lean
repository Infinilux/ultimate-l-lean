import UBEffectiveDigitName
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M V:Structure.{0}} (Z:M.Models ZF) (W:V.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K0" => ZF.modelsKP W
local_alias "I" => kp_pair_l K0
set_option maxHeartbeats 3500000

include Z W in
theorem eff_digit_vote_image (e:FullMap V M)
    {w R F N T n v:V.Domain}(typed:∀r,V.mem r R→V.IsSetFunctionFromTo I r w w)(np:Npair_d I w N):
    EffDigitVote W w R F N T n v↔EffDigitVote Z (e.map w) (e.map R) (e.map F) (e.map N) (e.map T) (e.map n) (e.map v):=by
  have ent y:=image_entry_iff_l e.map e.inj e.full (KP.exists_pair K0) Z.1 n v y
  constructor
  · rintro ⟨nw,vw,law⟩
    refine ⟨e.mem.mpr nw,e.mem.mpr vw,?_⟩
    intro y yr hit
    obtain ⟨y0,yr0,rfl⟩:=(e.full R y).mp yr
    exact (ent y0).mp (law y0 yr0 ((eff_analytic_at_typed_image Z W e typed np yr0).mpr hit))
  · rintro ⟨nw,vw,law⟩
    exact ⟨e.mem.mp nw,e.mem.mp vw,fun y yr hit=>(ent y).mpr
      (law (e.map y) (e.mem.mpr yr) ((eff_analytic_at_typed_image Z W e typed np yr).mp hit))⟩

include Z in
theorem eff_name_relation {Q τ:M.Domain}(name:Name_d M Q τ):M.IsSetRelation J τ:=by
  obtain ⟨S,ts,supp⟩:=name
  intro a aτ
  obtain ⟨s,p,pair,_,_⟩:=supp τ ts a aτ
  exact ⟨s,p,pair⟩

include Z W in
/-- The canonical weighted digit name is literally identical under
the common old-R-coded forcing maps. -/
theorem eff_digit_name_image (e:FullMap V M)
    {w R F N Q b τ:V.Domain}{τ':M.Domain}
    (typed:∀r,V.mem r R→V.IsSetFunctionFromTo I r w w)(np:Npair_d I w N)
    (a:EffDigitName W w R F N Q b τ)
    (b':EffDigitName Z (e.map w) (e.map R) (e.map F) (e.map N) (e.map Q) (e.map b) τ'):
    e.map τ=τ':=by
  have rel:=eff_name_relation W a.name
  have imrel:=relation_image_l K0 K e.map e.full rel
  apply imrel.eq_of_pairMember_iff Z.1 (eff_name_relation Z b'.name)
  intro s T
  constructor
  · intro st
    obtain ⟨s0,T0,st0,rfl,rfl⟩:=(image_entries_l e.map e.full rel s T).mp st
    obtain ⟨tq,n,v,k,kp,ck,vote⟩:=(a.rows s0 T0).mp st0
    exact (b'.rows _ _).mpr ⟨e.mem.mpr tq,e.map n,e.map v,e.map k,image_kpair_l e.map e.full kp,
      image_check_l e.map e.inj e.full K0 Z.1 ck,(eff_digit_vote_image Z W e typed np).mp vote⟩
  · intro st
    obtain ⟨tq,n,v,k,kp,ck,vote⟩:=(b'.rows s T).mp st
    obtain ⟨T0,tq0,rfl⟩:=(e.full Q T).mp tq
    obtain ⟨n0,nw,rfl⟩:=(e.full w n).mp vote.1
    obtain ⟨v0,vw,rfl⟩:=(e.full w v).mp vote.2.1
    obtain ⟨k0,kp0⟩:=I.total n0 v0
    have eqK:=kpair_unique_l M Z.1 (image_kpair_l e.map e.full kp0) kp
    subst k
    obtain ⟨s0,ck0⟩:=check_exists_l V W.1 (check_ind_l V W) (check_ops_l V W) b k0
    have eqS:=check_unique_l M Z.1 (check_ind_l M Z) _ _ _ _ (image_check_l e.map e.inj e.full K0 Z.1 ck0) ck
    subst s
    exact (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K0) Z.1 s0 T0 τ).mp
      ((a.rows s0 T0).mpr ⟨tq0,n0,v0,k0,kp0,ck0,(eff_digit_vote_image Z W e typed np).mpr vote⟩)

#print axioms eff_digit_name_image
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
