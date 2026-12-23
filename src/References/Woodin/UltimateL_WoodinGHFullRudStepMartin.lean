import UltimateL_WoodinGHFullRudStep
import UltimateL_WoodinGHPresentedLayerInSource
import UltimateL_WoodinGHPrefixBase
/-! One Martin-prefix witness containing the entire thirteen-operation standard rudimentary step from the
pair-prepared carrier, not one prefix for each bound on the depth. Source
decomposition and presentation of the original seed parameter remain
explicit; no Jensen-ready conclusion is asserted. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1600000 in
theorem gh_actual_jensen_full_rud_step_source {w R θ f g A S x : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (idx : Kc_index_d J w f g) (th : Theta J R θ)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (pre : GhPresented Z w R θ A)
    (all : ∀ y, La_d S y) (xr : M.mem x R) (od : Od_d x) :
    ∃ T P U V E D, GhLayerProtection Z w R θ f g U V E D ∧
      M.mem S T ∧ M.MemberSubset R T ∧ GhBinaryPairClosure (M:=M) T P ∧ Rd_step_d P U := by
  obtain ⟨β,γ,N,V,_,_,bg,gθ,lim,lo,hi,trN,trV,nv,⟨sn,_⟩,_,_⟩ :=
    gh_actual_clopen_jensen_names Z real idx th ar seed all xr od
  obtain ⟨G,gf,go⟩ := ja_below_theta_surjected_by_reals Z real th gθ ar seed hi
  have nt := ja_mem_l S (ZF.models_kpi_l Z) bg lo.2 hi.2
  obtain ⟨T,car,st,rt,tn⟩ := gh_actual_presented_seed_native_carrier Z real ad dc idx th ar seed pre
    trN trV sn nv nt gf go
  obtain ⟨P,U,exact',step,car'⟩ := gh_native_pair_then_full_rud_step Z real ad dc th idx car st
  have rud := plain_jensen_limit_rud Z lim lo
  have pn : M.MemberSubset P N := exact'.2.2 N tn (fun x y xn yn z pair => by
    obtain ⟨p,pn,pr⟩ := rud.exists_l K .pair xn yn xn
    exact (Z.1.eq_of_same_members p z fun v => (pr v).trans (pair v).symm) ▸ pn)
  have un : M.MemberSubset U N := by
    intro z zu
    rcases (step z).mp zu with zp|⟨k,a,b,c,ap,bp,cp,op⟩
    · exact pn z zp
    · obtain ⟨t,tn,rt'⟩ := rud.exists_l K k (pn a ap) (pn b bp) (pn c cp)
      exact (rd_fun_unique_l Z.1 rt' op) ▸ tn
  obtain ⟨E,D,prot⟩ := gh_protect_presented_layer_in_source Z real ad dc idx th car' trV
    (fun z zu => nv z (un z zu)) nt (fun nU => KP.mem_irrefl_d K N (un N nU)) gf go
  exact ⟨T,P,U,V,E,D,prot,st,rt,exact',step⟩

theorem gh_presented_martin_full_rud_step_slice {w R θ f g T P U V E B S κ W : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ok : M.IsOrdinal κ) (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)
    (parts : ∀ i, M.mem i κ → ∀ A', GhIndexCell (M := M) R W i A' → GhPresented Z w R θ A')
    (union : GhIndexUnion (M := M) R W κ E)
    (prot : GhLayerProtection Z w R θ f g U V E B)
    (st : M.mem S T) (rt : M.MemberSubset R T) (exact' : GhBinaryPairClosure (M:=M) T P) (step : Rd_step_d P U) :
    ∃ Y Q C F, GhPresented Z w R θ Y ∧ Wc_map_d R Q C F ∧
      (∀ a b, Rd_entry_d a b Q ↔ M.mem a R ∧ M.mem b R ∧
        ∃ c, GhCodePair w f g a b c ∧ M.mem c Y) ∧
      M.MemberSubset U C ∧ M.mem S C ∧ M.MemberSubset R C ∧ GhLiteralAnchors (M:=M) w R f g F := by
  obtain ⟨_,D,H,X,I,u,_,_,chart,vote,_,_,Y₀,yi,sand⟩ :=
    gh_martin_vote_with_base Z real ad dc th ok small bad parts union prot.presented prot.included
  have large : GhSliceLarge (M:=M) I R H u (fun Y => M.MemberSubset B Y ∧ M.MemberSubset Y E) :=
    ⟨Y₀,yi,fun d Y dy sl => sand d dy Y sl⟩
  obtain ⟨space,_,_,cols⟩ := chart
  obtain ⟨⟨n,nw,xs⟩,maxI,_,_,map,_⟩ := vote
  obtain ⟨d,Y,dx,sl,by',ye⟩ := gh_slice_witness Z maxI large
  obtain ⟨Q,C,F,wc,read,cover,lit⟩ := prot.slices Y by' ye
  exact ⟨Y,Q,C,F,gh_presented_slice Z real ad dc th map (cols d (gh_words_inside Z space nw xs d dx)) sl,
    wc,read,cover,cover S ((step S).mpr (.inl (exact'.1 S st))),fun r rr => cover r ((step r).mpr (.inl (exact'.1 r (rt r rr)))),lit⟩
#print axioms gh_actual_jensen_full_rud_step_source
#print axioms gh_presented_martin_full_rud_step_slice
end UltimateL.Intro.RankMarker
