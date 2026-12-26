import UltimateL_WoodinGHCodingDerivation
import UltimateL_WoodinGHReflectingRanks
import UltimateL_WoodinGHRankAlphabet

/-! One real chart suffices for every representative function
used in the whole family of quotient orders. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {ω R θ P κ I F C s n U X D p g : M.Domain} (real : Baire_d J ω R)
    (th : Theta J R θ) (pt : M.mem P θ) (wk : M.mem ω κ) (kt : M.mem κ θ)
    (index : Fseq_space_d J ω ω I) (tab : Fn0_d I C F)

include real th in
theorem gh_small_powerset (ad : AD_d J) {η} (et : M.mem η θ)
    (small : M.CardinalLessOrEqual J X η) :
    ∃ G, M.IsSetFunction J G ∧ ∀ B, M.MemberSubset B X →
      ∃ r, M.mem r R ∧ Rd_entry_d r B G := by
  obtain ⟨μ,H,om,_,em,fh,surj⟩ := gh_seed_norm Z real th et
  have sub : M.MemberSubset η μ := em.elim (fun eq => eq ▸ (fun _ h => h)) om.transitive.memberSubset
  obtain ⟨t,it⟩ := ZF.exists_inclusionInjection Z J sub
  obtain ⟨_,incl⟩ := small
  obtain ⟨h,inj⟩ := ZF.exists_compositionInjection Z J incl it
  obtainₛ Y,pow := ⟪𝒫(μ)⟫
  obtain ⟨L,fl,onto⟩ := gh_subset_surjection Z real ad om fh.1.2 surj pow
  obtainₛ W,pw := ⟪𝒫(X)⟫
  obtainₛ (point) G,fn,read := ⟪r ∈ R ↦ B ∈ W | ∃ A, rd_entry0_sat_l(r,A,L) ∧
    FilterZF.Pull_d(X,h,A,B)⟫ using J
  case value =>
    intro r rr
    obtain ⟨A,_,ra⟩ := fl.2.2 r rr
    obtain ⟨B,pull⟩ := ed_pull_l Z X h A
    refine ⟨B,(pw B).mpr (fun x hx => ((pull x).mp hx).1),⟨A,ra,pull⟩,?_⟩
    rintro T ⟨A',ra',pre⟩
    obtain rfl := fl.1.2 _ _ _ ra ra'
    exact Z.1.eq_of_same_members B T fun x => (pull x).trans (pre x).symm
  refine ⟨G,fn.1,fun B bx => ?_⟩
  obtainₛ A,hA := ⟪i ∈ μ | ∃ x ∈ B, rd_entry0_sat_l(x,i,h)⟫
  obtain ⟨r,rr,ra⟩ := onto A ((pow A).mpr fun i hi => ((hA i).mp hi).1)
  refine ⟨r,rr,(read r B).mpr ⟨rr,A,ra,fun x => ?_⟩⟩
  constructor
  · intro xb
    obtain ⟨i,im,xi⟩ := inj.1.2.2 x (bx x xb)
    exact ⟨bx x xb,i,(hA i).mpr ⟨im,x,xb,xi⟩,xi⟩
  · rintro ⟨_,i,ia,xi⟩
    obtain ⟨_,z,zb,zi⟩ := (hA i).mp ia
    exact inj.2 z x i zi xi ▸ zb

include real th pt kt wk in
theorem gh_rep_chart (ad : AD_d J) :
    ∃ G, M.IsSetFunction J G ∧ ∀ i A f, M.mem i ω → Rq_words_d i P A →
      Fn0_d A κ f → ∃ r, M.mem r R ∧ Rd_entry_d r f G := by
  have wt := th.1.transitive κ kt ω wk
  obtain ⟨ν,vt,inf,pv,kv⟩ := ZF.common_cardinal_l J Z th.1 wt pt kt
  obtain ⟨A,words⟩ := ZF.fseq_space_exists_l J Z real.1 P
  obtainₛ W,prod := ⟪A × κ⟫ using J
  have small := ZF.infinite_product_l J Z real.1 inf (ZF.fseq_bound_l J Z real.1 inf pv words) kv prod
  obtain ⟨G,fg,onto⟩ := gh_small_powerset Z real th ad vt small
  refine ⟨G,fg,fun i B f iw bw fn => onto f ?_⟩
  intro q qf
  obtain ⟨x,xb,y,yk,pair⟩ := fn.1 q qf
  exact (prod q).mpr ⟨x,(words x).mpr ⟨i,iw,fn0_function_l K ((bw x).mp xb)⟩,y,yk,pair⟩

#print axioms gh_small_powerset
#print axioms gh_rep_chart
end UltimateL.Intro.RankMarker
