import UltimateL_WoodinGHNormEarlierRow
import UltimateL_WoodinGHNormRetagLanes

/-! An earlier stage of the same signed cone seed cannot recover a single
winning *minimal* row of an actual selected packet with the same ordinal
tag.  The witness for the key comparison is a genuine real reduction code. -/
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
theorem gh_norm_selected_actual_chart {b : Basis M} {R x f g H B P S β D t : M.Domain}
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β D t) :
    ∃ T L G A F W,
      GhNormActualFrame Z R b.T H B P S β D t ∧ GhNormChartBase (M:=M) b.w R f g T L G ∧
      GhNormChartTags (M:=M) b.w R f g H L G D t ∧ M.mem S T ∧ M.mem A T ∧ M.mem F T ∧ M.mem W T ∧
      Rc_cert_d ja_op_s (ja_env_l S) A F W ∧ M.mem β A := by
  obtain ⟨_,P',S',D',T,L,G,fr,base,tags,st,_,A,at',F,ft,W,wt,cert,ba,_⟩ := sel.legal_core
  have ep : P'=P := Z.1.eq_of_same_members _ _ fun k => (fr.2.2.1 k).trans (sel.genuine.downset k).symm
  subst P'
  have es := Seed.unique Z (show Seed (M:=M) P R S' from fr.2.2.2.1) sel.genuine.seed
  subst S'
  have ed := ja_value_unique_l S (ZF.models_kpi_l Z) fr.2.2.2.2.1.2 sel.genuine.level.2
  subst D'
  exact ⟨T,L,G,A,F,W,fr,base,tags,st,at',ft,wt,cert,ba⟩

include Z in
set_option maxHeartbeats 1800000 in
theorem gh_norm_selected_no_earlier_row {b : Basis M} {R x f g H B P S β D t α U r E : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β D t)
    (ab : M.mem α β) (stage : Ja_d S α U) (rr : M.mem r R) (er : M.MemberSubset E R)
    (yes : GhFixedGoal (M:=M) x f g E R)
    (least : ∀ Y, M.MemberSubset Y R → GhFixedGoal (M:=M) x f g Y R → GhSignedReducible Z R b.T E Y)
    (read : ∀ z, M.mem z R → (M.mem z E ↔ St_d U ghNormODRealRead_m (fun i => [z,r,t].get i))) :
    False := by
  obtain ⟨T,L,G,A,F,W,fr,base,tags,st,at',ft,wt,cert,ba⟩ := gh_norm_selected_actual_chart Z sel
  have tu := gh_norm_fixed_row_tag_mem Z bs.reals dc idx xr er yes (fun z ze => (read z (er z ze)).mp ze)
  have ut := (gh_norm_chart_earlier_stage Z base.2.1 ft cert ba ab stage).2.2.2
  obtain ⟨m,n,mr,nr,marked,retag⟩ := gh_norm_earlier_tag_names Z bs.reals idx base tags ut
  obtain ⟨H',hr,up,down,unchanged,replaced⟩ := gh_norm_retag_lanes Z bs.reals idx fr.1 mr nr marked
  have lane := tags.elim fun _ ⟨_,_,_,_,_,_,_,_,l,_⟩ => l
  have tag' := retag H' (fun u ur => (lane u ur).trans (unchanged u ur).symm) replaced
  have raw := gh_norm_earlier_raw_of_row Z bs.reals idx xr fr base st at' ft wt cert ba ab stage tu hr tag'
    rr er yes least read
  have cmp := (gh_signed_iff_either_reduces Z bs.reals bs.finite fr.1).mpr (.inl up)
  have co := (gh_signed_iff_either_reduces Z bs.reals bs.finite hr).mpr (.inl down)
  obtain ⟨d,dr,rd⟩ := gh_read_cone Z bs co
  have refl := (gh_signed_iff_either_reduces Z bs.reals bs.finite sel.genuine.generatorSubset (B:=B)).mpr
    (.inl (reduces_refl Z bs.reals))
  obtain ⟨p,pr,tc⟩ := sel.genuine.seed
  have rs := tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl))
  have ru : M.MemberSubset R U := fun z zr => ja_seed_l S (ZF.models_kpi_l Z) stage.2 z (tc.1 R rs z zr)
  have good : GhNormEligible Z R b.T (GhNormActualRaw Z ev b.w R b.T x f g) H' B α t :=
    ⟨raw,P,S,U,hr,sel.genuine.generatorSubset,sel.genuine.downset,sel.genuine.seed,stage,sel.genuine.tagOrdinal,tu,ru⟩
  exact sel.minimum_key d H' B α t ⟨dr,rd⟩ cmp good (.inr ⟨⟨refl,refl⟩,.inl ab⟩)

#print axioms gh_norm_selected_actual_chart
#print axioms gh_norm_selected_no_earlier_row
end UltimateL.Intro.RankMarker
