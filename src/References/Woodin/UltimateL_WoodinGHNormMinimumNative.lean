import UltimateL_WoodinGHNormNativeColumn

/-! Reexpose the native graph in the existing minimal-witness proof,
so its literal anchors and its exact rank cut are about the same U.
An older GhSlidingMinimum input need not silently identify its carrier
with the recovered carrier; its rank is matched by actual uniqueness. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1600000 in
/-- Preserve the original E and all native data used to obtain its
exact rank, instead of rebuilding an unrelated chart. -/
theorem gh_norm_native_of_true_minimum {w R I x f g E : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (finite : Fseq_space_d J w w I) (xr : M.mem x R) (mn : GhDegreeMinimum Z R I)
    (er : M.MemberSubset E R) (yes : GhFixedGoal (M:=M) x f g E R)
    (least : ∀ B, M.MemberSubset B R → GhFixedGoal (M:=M) x f g B R → GhSignedReducible Z R I E B) :
    ∃ U P F X α H ζ, GhNormNativeRow (M:=M) w R f g E U P F ∧
      RankedWadge (D:=M) w R X α H ∧ Rd_entry_d E ζ H ∧
      ∀ B i, Rd_entry_d B i H → (M.mem B U ↔ M.mem i ζ) := by
  obtain ⟨P,U,F,A,S,wf,read,edge,literal,ar,seed,⟨su,ready⟩,root⟩ :=
    (gh_trace_native_decoder_iff Z real dc idx xr er decode decode_closed).mp yes
  obtain ⟨β,lim,up,_,_⟩ := gh_ready_limit Z wf.transitive su ready
  have rs : M.mem R S := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  have ru := wf.transitive S su R rs
  have rud := plain_jensen_limit_rud Z lim up
  have first := gh_fixed_min_native_first_root Z real dc idx finite xr er least seed ar up su ready
    root wf read edge literal
  have cf := gh_first_root_cof_omega Z real dc seed first
  have excludes := gh_fixed_min_excludes_local_solution Z real dc idx finite xr er least seed su ready
    wf read edge literal
  have out : ¬ M.mem E U := fun eu => excludes ⟨E,eu,er,yes⟩
  obtain ⟨ζ,height⟩ := gh_sliding_height Z real ad finite mn seed wf.transitive su ready er out
  obtain ⟨B,Q,T,L,all,names,tt,iso,fix,st,good,dec⟩ :=
    gh_sliding_fixed_collapse Z real idx dc xr seed ar up su ready root cf
  obtain ⟨D,z,dr,hit,zw,patch⟩ :=
    gh_sliding_recode Z real idx dc xr seed ar up su ready all names tt iso fix st good dec
  have sharp : GhSlideSharp (M:=M) w R U E := fun _ br miss =>
    gh_sliding_exact Z real ad dc finite seed wf.transitive su ready er least dr hit zw patch br miss
  obtain ⟨X,α,H,rw,ez,cut⟩ := gh_sliding_exact_height Z height er out sharp
  exact ⟨U,P,F,X,α,H,ζ,⟨wf,read,edge,literal,ru,rud⟩,rw,ez,cut⟩

/-- A given minimum witness proves the same ordinal rank for the same
E. We do not need to identify the two witnesses' underlying carriers. -/
theorem gh_norm_native_of_sliding_minimum {w R I x f g E A S U β ζ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (finite : Fseq_space_d J w w I) (xr : M.mem x R) (mn : GhDegreeMinimum Z R I)
    (h : GhSlidingMinimum Z w R I x f g E A S U β ζ) :
    ∃ U' P F X α H, GhNormNativeRow (M:=M) w R f g E U' P F ∧
      RankedWadge (D:=M) w R X α H ∧ Rd_entry_d E ζ H ∧
      ∀ B i, Rd_entry_d B i H → (M.mem B U' ↔ M.mem i ζ) := by
  obtain ⟨er,yes,le,_,_,_,_,_,_,_,_,_,_,_,Y,δ,G,rG,eζ,_⟩ := h
  obtain ⟨U',P,F,X,α,H,η,native,rH,eη,cut⟩ :=
    gh_norm_native_of_true_minimum Z real ad dc idx finite xr mn er yes le
  have eq := ranked_wadge_agrees Z rH rG E η ζ eη eζ
  subst η
  exact ⟨U',P,F,X,α,H,native,rH,eη,cut⟩

/-- The old minimum theorem alone already yields the correct full real
length at the same `ζ`, but does not put this comparison graph in U. -/
theorem gh_norm_ambient_length_of_sliding_minimum {w R I x f g E A S U β ζ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (finite : Fseq_space_d J w w I) (xr : M.mem x R) (mn : GhDegreeMinimum Z R I)
    (h : GhSlidingMinimum Z w R I x f g E A S U β ζ) : GhAmbientSlideLength Z R ζ := by
  obtain ⟨_,_,_,_,_,_,row,rw,ez,cut⟩ := gh_norm_native_of_sliding_minimum Z real ad dc idx finite xr mn h
  exact gh_norm_ambient_length_of_exact_row Z real idx row rw ez cut

#print axioms gh_norm_native_of_true_minimum
#print axioms gh_norm_native_of_sliding_minimum
#print axioms gh_norm_ambient_length_of_sliding_minimum
end UltimateL.Intro.RankMarker
