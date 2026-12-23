import UltimateL_WoodinGHWitnessDigitRead

/-! A direct alternative decoder at the first failed union. A
bounded matrix certifying the entries separately only has to be
sound for candidates and witnesses that belong to the cut. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {w R κ A S U Y α X B D F V i T C E q x : M.Domain}
    (real : Baire_d J w R) (wk : M.mem w κ) (reg : M.IsRegularCardinal J κ)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (ju : Ja_d (M:=M) S κ U) (ty : M.TransitiveSet Y) (uy : M.MemberSubset U Y)

variable (ψ : Formula 1 3) (cl : ψ.FreeClosed) (dl : ψ.IsDelta0)
local_alias "Pat" => (⟨Definitional.ClosedFormula.of_open ψ cl⟩ : BinarySchema 1)

variable (xr : M.mem x R) (qk : M.mem q κ)
    (cover : GhEntryCover (M:=M) Pat q x U)
    (sound : ∀ p, M.mem p U → ∀ t, M.mem t U → Pat.denote (ja_env_l q) p t → M.mem p x)

include real wk reg ar seed ju dl xr qk cover sound in
set_option maxHeartbeats 1800000 in
theorem gh_entry_ready_club :
    ∃ H, Oc_club_d κ H ∧ ∀ b, M.mem b H → ∀ T, Ja_d (M:=M) S b T →
      M.TransitiveSet T ∧ (∃ st : M.mem S T, GhReadyAt (M:=M) S T st) ∧
      M.mem q T ∧ GhNativeRootDecoder (M:=M) T x (ghEntryDecoder Pat) := by
  obtain ⟨z,zk,all⟩ := gh_entry_cover_bound Z wk reg ju Pat
    (fn0_of_function_l K ((real.2 x).mp xr)) cover
  obtain ⟨d,dk,zd,qd⟩ := gh_max_nat Z ju.1 zk qk
  obtain ⟨C,club,read⟩ := gh_club_ready Z real wk reg ar seed
  obtain ⟨P,pc,tail⟩ := oc_tail_club_l K reg.isLimitOrdinal dk
  obtain ⟨H,hc,test⟩ := oc_inter_club_l J Z real.1 wk reg club pc
  refine ⟨H,hc,fun b bh T jt => ?_⟩
  obtain ⟨bc,bp⟩ := (test b).mp bh
  obtain ⟨bk,db⟩ := (tail b).mp bp
  obtain ⟨tr,_,st,ready⟩ := (read b bc).2.2 T jt.2
  have qb : M.mem q b := by
    rcases KP.ordinal_trichotomy_l K (ju.1.mem qk) (ju.1.mem dk) with e|lt|gt
    · exact e.symm ▸ db
    · exact jt.1.transitive d db q lt
    exact (KP.mem_irrefl_d K d (qd d gt)).elim
  have qt := ja_ordinal_subset_l P₀ seed.transitive jt.1 jt.2 q qb
  have tu := ja_mono_l S P₀ (ju.1.transitive.memberSubset bk) jt.2 ju.2
  have xt : M.mem x T := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tr R (tr S st R (tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl)))) x xr
  refine ⟨tr,⟨st,ready⟩,qt,gh_entry_native_root Z ψ cl dl tr xt qt (ju.1.mem qk)
    (all b T bk (fun a az => jt.1.transitive d db a (zd a az)) jt) ?_⟩
  exact fun p pt t tt => sound p (tu p pt) t (tu t tt)

variable {θ f g : M.Domain}

include real ar seed ju dl xr qk cover sound in
theorem gh_entry_decoder_at_exit (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (ok : M.IsOrdinal κ)
    (early : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i) (bad : ¬ GhUnionClosed Z w R θ κ)
    (pres : GhPresented Z w R θ A) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  have wk := gh_exit_uncountable Z real ad dc th ok bad
  have reg := gh_exit_regular Z real ad dc th ok early bad
  obtain ⟨H,hc,read⟩ := gh_entry_ready_club Z real wk reg ar seed ju ψ cl dl xr qk cover sound
  obtain ⟨b,bh,_⟩ := hc.2 w wk
  obtain ⟨T,jt⟩ := ja_value_exists_l S P₀ b
  have bk := hc.1.1 b bh
  have lev : Ja_d (M:=M) S b T := ⟨ok.mem bk,jt⟩
  obtain ⟨_,ready,_,root⟩ := read b bh T lev
  obtain ⟨E,P,F,presE,wf,rd,edge,lit⟩ :=
    gh_presented_jensen_below_first_exit Z real ad dc th idx ok early bad ar seed pres bk lev
  have er : M.MemberSubset E R := by
    obtain ⟨_,_,_,_,_,_,law⟩ := presE
    exact fun c ce => ((law c).mp ce).1
  exact ⟨ghEntryDecoder Pat,gh_entry_decoder_closed Pat,E,
    gh_trace_of_native_decoder_data Z real dc idx xr er _ (gh_entry_decoder_closed Pat)
      ⟨P,T,F,A,S,wf,rd,edge,lit,ar,seed,ready,root⟩,presE⟩

#print axioms gh_entry_ready_club
#print axioms gh_entry_decoder_at_exit
end UltimateL.Intro.RankMarker
