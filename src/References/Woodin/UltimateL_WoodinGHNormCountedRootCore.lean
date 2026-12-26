import UltimateL_WoodinGHHcTruthClosed
import UltimateL_WoodinGHNativeJensenReadyAboveOmega
import UltimateL_WoodinGHReadyDecodeTape
import UltimateL_WoodinGHFamilyAlternatives
import UltimateL_WoodinRemark44CountableBasis

/-! Every internally countable set of reals can be fixed pointwise in an actual
countable elementary collapse of the passing chart. Its transitive universe is
a genuine ready Jensen limit over a local seed, with the original OD decoder.
The local seed is not asserted to be the original (uncountable) seed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R σ x U B S : M.Domain}
set_option maxHeartbeats 1900000

theorem gh_norm_counted_real_core (real : Baire_d J w R) (xr : M.mem x R)
    (sr : M.MemberSubset σ R) (small : M.CardinalLessOrEqual J σ w)
    (tu : M.TransitiveSet U) (wu : M.mem w U) (all : M.MemberSubset R U) :
    ∃ A, M.TransitiveSet A ∧ M.CardinalLessOrEqual J A w ∧ M.MemberSubset A U ∧
      M.MemberSubset σ A ∧ M.mem x A ∧ M.mem w A := by
  obtain ⟨id,inj,_⟩ := ZF.exists_identityBijection Z J w
  obtain ⟨C,tc,sc,wc,pairs⟩ := countable_pair_enclosure Z real.1 (real.1.transitive K) ⟨id,inj⟩
  obtain ⟨D,td,sd,cd,wd⟩ := countable_transitive_insert Z real.1 tc sc wc
  obtainₛ P,sp := ⟪σ ∪ {x}⟫
  have ps := ZF.countable_insert_l J Z real.1 small sp
  obtainₛ V,sv := ⟪D ∪ P⟫
  have vs := ZF.countable_union_two_l J Z real.1 sd ps sv
  have rc (r) (rr : M.mem r R) : M.MemberSubset r C := by
    intro v vr
    have f := (real.2 r).mp rr
    obtain ⟨a,b,ab⟩ := f.1.1 v vr
    have e : M.PairMember J a b r := ⟨v,ab,vr⟩
    exact pairs v a b (f.input_mem_of_pairMember e) (f.output_mem_of_pairMember e) ab
  have tv : M.TransitiveSet V := by
    intro r rv v vr
    apply (sv v).mpr
    apply Or.inl
    rcases (sv r).mp rv with rd|rp
    · exact td r rd v vr
    · have rr : M.mem r R := ((sp r).mp rp).elim (sr r) (fun h=>h ▸ xr)
      exact cd v (rc r rr v vr)
  obtainₛ A,cut := ⟪v ∈ V | v ∈ U⟫
  have av : M.MemberSubset A V := fun v va => ((cut v).mp va).1
  have au : M.MemberSubset A U := fun v va => ((cut v).mp va).2
  obtain ⟨_,incl⟩ := ZF.exists_inclusionInjection Z J av
  obtain ⟨_,iv⟩ := vs
  refine ⟨A,fun r ra v vr => (cut v).mpr ⟨tv r (av r ra) v vr,tu r (au r ra) v vr⟩,
    ZF.exists_compositionInjection Z J incl iv,au,?_,?_,(cut w).mpr ⟨(sv w).mpr (.inl wd),wu⟩⟩
  · exact fun r rs => (cut r).mpr ⟨(sv r).mpr (.inr ((sp r).mpr (.inl rs))),all r (sr r rs)⟩
  · exact (cut x).mpr ⟨(sv x).mpr (.inr ((sp x).mpr (.inr rfl))),all x xr⟩

/-- No enumeration of the support or choice among elementary submodels is
used to formulate this existence assertion. -/
theorem gh_norm_counted_root_collapse {f g E : M.Domain} (real : Baire_d J w R)
    (dc : Dc_d J w) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (er : M.MemberSubset E R) (goal : GhFixedGoal (M:=M) x f g E R)
    (sr : M.MemberSubset σ R) (small : M.CardinalLessOrEqual J σ w) :
    ∃ U A B j s γ q, GhHullMap Z w U A B j ∧ M.MemberSubset σ A ∧ M.mem x A ∧
      M.mem w A ∧ M.TransitiveSet B ∧ M.CardinalLessOrEqual J B w ∧ Rd_closed_d B ∧
      (∃ sb : M.mem s B, GhReadyAt (M:=M) s B sb) ∧
      M.IsLimitOrdinal γ ∧ Ja_d (M:=M) s γ B ∧ GhFixedHit (M:=M) B q x ∧ GhRootTape Z B w q x := by
  obtain ⟨_,U,_,_,S,wf,_,_,_,_,seed,⟨su,ready⟩,root⟩ :=
    (gh_trace_native_decoder_iff Z real dc idx xr er decode decode_closed).mp goal
  have tu := wf.transitive
  obtain ⟨β,lim,stage,height,_⟩ := gh_ready_limit Z tu su ready
  have wu := ((height w).mp (gh_native_ready_above_omega Z real seed stage tu su ready)).1
  have ru : Rd_closed_d U := plain_jensen_limit_rud Z lim stage
  have all : M.MemberSubset R U := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tu R (tu S su R (tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))))
  obtain ⟨A,ta,smallA,au,sa,xa,wa⟩ := gh_norm_counted_real_core Z real xr sr small tu wu all
  obtain ⟨B,j,emb⟩ := gh_hull_collapse Z real.1 dc tu ta ⟨x,xa⟩ au smallA
  have xb := emb.2.2.1 x xa
  have xu := au x xa
  have wb := emb.2.2.1 w wa
  have rb := gh_hc_hull_rud Z real.1 tu ru emb xa xu
  let nb : Nonempty {v // M.mem v B} := ⟨⟨x,xb⟩⟩
  let nu : Nonempty {v // M.mem v U} := ⟨⟨x,xu⟩⟩
  let η : Env (rt_model_l B nb) 1 := ⟨fun _ => ⟨x,xb⟩,fun _ => ⟨x,xb⟩⟩
  let ρ : Env (rt_model_l U nu) 1 := ⟨fun _ => ⟨x,xu⟩,fun _ => ⟨x,xu⟩⟩
  have law (φ : Formula 1 1) (cl : φ.FreeClosed) :=
    gh_hull_agree Z real.1 emb nb nu φ cl η ρ (fun _ => emb.2.2.2.1 x xa)
  have rootB : GhNativeRootDecoder (M:=M) B x decode :=
    ⟨xb,(law (gh_raw_od_m decode) (gh_raw_od_closed decode decode_closed)).mpr root.choose_spec⟩
  obtain ⟨q,hit⟩ := (gh_fixed_hit_exists Z emb.1 rb real.1 wb).mp rootB
  have readyU : Formula.satisfies ρ (.existsE (ghReady_m .newest)) := by
    rw [Formula.satisfies_exists_iff]
    exact ⟨⟨S,su⟩,(ghReady_sat_l (rt_model_ext_l Z.1 tu nu) (ρ.push ⟨S,su⟩) .newest).mpr ready⟩
  have someB := (law (.existsE (ghReady_m .newest)) (ghReady_m_freeClosed _ rfl)).mpr readyU
  rw [Formula.satisfies_exists_iff] at someB
  obtain ⟨s,good⟩ := someB
  have readyB : GhReadyAt (M:=M) s.val B s.property :=
    (ghReady_sat_l (rt_model_ext_l Z.1 emb.1 nb) (η.push s) .newest).mp good
  obtain ⟨γ,lc,jb,_,_⟩ := gh_ready_limit Z emb.1 s.property readyB
  exact ⟨U,A,B,j,s.val,γ,q,emb,sa,xa,wa,emb.1,emb.2.1,rb,⟨s.property,readyB⟩,
    lc,jb,hit,(gh_root_tape_read Z emb.1 rb real.1 wb).mp hit⟩

#print axioms gh_norm_counted_real_core
#print axioms gh_norm_counted_root_collapse
end UltimateL.Intro.RankMarker
