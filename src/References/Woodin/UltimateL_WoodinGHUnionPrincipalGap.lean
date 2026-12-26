import UltimateL_WoodinGHUnionGenerator

/-! Localize an actual indexed failure to its principal relative model. The downward transfer keeps the original marked test and all alternative decoder failures. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}

variable (gap : GhIndexedGap Z w R θ I x f g)
    (point : GhPrincipalPoint Z R θ I x A S)

include gap point in
set_option maxHeartbeats 5500000 in
theorem gh_union_principal_gap :
    let L := relativeModel Z S
    let W := la_model_zf_l S Z point.2.1.transitive
    let r := point.2.1.real Z
    ∃ v b q y i j : L.Domain, v.val=w ∧ y.val=x ∧ i.val=f ∧ j.val=g ∧
      ThetaAt Z point.2.1 b.val ∧ GhIndexedGap W v r b q y i j ∧ GhGeneratingTests (M:=L) r y i j := by
  let L := relativeModel Z S
  let W := la_model_zf_l S Z point.2.1.transitive
  let k := ZF.modelsKP W
  let incl := la_inner_l Z point.2.1.transitive
  let e : FullMap L M := ⟨Subtype.val,incl.inj,incl.full⟩
  let r := point.2.1.real Z
  have self := (point.2.2.2 A S point.1 point.2.1).1.mp point.2.2.1
  have named := (point.2.2.2 A S point.1 point.2.1).2.1.mp self
  obtain ⟨y,hx,od⟩ := (point.2.2.2 A S point.1 point.2.1).2.2.2.mp named
  obtain ⟨E,er,es,yes,_⟩ := gh_point_forces_nonpresented_in_seed Z gap point point.1 point.2.1 self
  let E' : L.Domain := ⟨E,es⟩
  obtain ⟨v,hv⟩ := Wadge.reflect_reals Z W incl (r:=r) gap.real
  have ev : e.map v = w := KP.kp_omega_image_eq_l k K e.map e.inj e.full hv.1 gap.real.1
  obtain ⟨i,j,idx⟩ := kc_index_exists_l W hv.1
  have up : Kc_index_d J (e.map v) (e.map i) (e.map j) := idx.image_l W Z e.map e.inj e.full hv.1
  rw [ev] at up
  obtain ⟨hf,hg⟩ := gh_index_unique Z up gap.idx
  obtain ⟨q,fq⟩ := ZF.fseq_space_exists_l (kp_pair_l k) W hv.1 v
  obtain ⟨b,hb⟩ := theta_exists W r
  have high : Baire_d J (e.map v) (e.map r) := ev.symm ▸ gap.real
  have finite : Fseq_space_d J (e.map v) (e.map v) I := ev.symm ▸ gap.finite
  have mn := gh_degree_minimum_down Z W e high hv finite fq gap.minimum
  have aux := gh_union_ad_down Z W e hv high incl gap.ad
  have dep := gh_relative_dc_of_dc Z gap.real gap.dc point.1 point.2.1 v hv.1
  have yr : L.mem y r := e.mem.mp (show M.mem y.val R from hx.symm ▸ gap.xr)
  refine ⟨v,b,q,y,i,j,ev,hx,hf,hg,⟨b,rfl,hb⟩,?_,
    gh_union_principal_generates Z gap point y i j hx hf hg⟩
  refine ⟨hv,aux,dep,hb,gh_union_seed_self Z point.2.1 point.1,fq,mn,yr,od,idx,
    ⟨E',fun u h => er u.val h,?_⟩,?_⟩
  · apply (gh_union_decoder_iff e decode decode_closed E' r y i j).mpr
    have ex : e.map y = x := hx
    rw [ex,hf,hg]
    exact yes
  apply gh_union_miss_down Z W e hv high (θ:=θ) gap.ad (ev.symm ▸ gap.dc)
    gap.theta aux dep hb
  have ex : e.map y = x := hx
  rw [ev,ex,hf,hg]
  exact gap.miss

def GhGeneratingCounterexample : Prop :=
  ∃ (L : Structure.{0}) (W : L.Models ZF) (w R θ I x f g : L.Domain),
    GhIndexedGap W w R θ I x f g ∧ GhGeneratingTests (M:=L) R x f g

theorem gh_union_generating_counterexample (bad : GhIndexedCounterexample) :
    GhGeneratingCounterexample := by
  obtain ⟨L,W,w,R,θ,I,x,f,g,gap⟩ := bad
  obtain ⟨D,V,dr,t,all⟩ := gap.generator
  obtain ⟨A,S,point⟩ := gh_principal_point_of_od W gap.real gap.dc gap.theta dr t all
    gap.finite gap.minimum gap.xr gap.od
  obtain ⟨v,b,q,y,i,j,_,_,_,_,_,g',full⟩ := gh_union_principal_gap W gap point
  exact ⟨relativeModel W S,la_model_zf_l S W point.2.1.transitive,v,point.2.1.real W,b,q,y,i,j,g',full⟩

theorem gh_union_separation_of_no_generating (no : ¬ GhGeneratingCounterexample) :
    Derives ultimateZFC (negative traceSentence) :=
  gh_separation_of_no_indexed_counterexample fun bad => no (gh_union_generating_counterexample bad)

#print axioms gh_union_principal_gap
#print axioms gh_union_generating_counterexample
#print axioms gh_union_separation_of_no_generating
end UltimateL.Intro.RankMarker
