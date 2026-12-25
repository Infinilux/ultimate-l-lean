import UltimateL_WoodinGHSlidingPower
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}
variable {I α ζ V θ ν ξ τ δ : M.Domain}
variable {o v : M.Domain}



set_predicate GhWideTag / ghWideTag_m (w f g R z i j a c) in M :=
  ⟪∃ u ∈ R, ∃ v ∈ R, ∃ t ∈ R, rd_entry0_sat_l(z,i,u) ∧ rd_entry0_sat_l(z,j,v) ∧
    GhCodePair(w,f,g,v,a,t) ∧ GhCodePair(w,f,g,u,t,c)⟫

theorem gh_wide_tag_delta {n} (w f g R z i j a c : Term n) :
    (ghWideTag_m w f g R z i j a c).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .existsMem _ <| .conj (rd_entry0_delta_l ..) <|
    .conj (rd_entry0_delta_l ..) <| .conj (gh_ordinal_pair_delta ..) (gh_ordinal_pair_delta ..)

include Z in
theorem gh_wide_tag_exists (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (zw : M.mem z w) (iw : M.mem i w) (jw : M.mem j w) (ar : M.mem a R) :
    ∃ c, M.mem c R ∧ GhWideTag (M:=M) w f g R z i j a c := by
  obtain ⟨u,uf,read⟩ := ZF.exists_constantFunction Z J (source:=w) iw
  obtain ⟨v,vf,read'⟩ := ZF.exists_constantFunction Z J (source:=w) jw
  obtain ⟨t,vt⟩ := gh_codePair_exists Z real.1 idx (fn0_of_function_l K vf)
    (fn0_of_function_l K ((real.2 a).mp ar))
  obtain ⟨c,uc⟩ := gh_codePair_exists Z real.1 idx (fn0_of_function_l K uf) vt.1
  exact ⟨c,(real.2 c).mpr (fn0_function_l K uc.1),u,(real.2 u).mpr uf,
    v,(real.2 v).mpr vf,t,(real.2 t).mpr (fn0_function_l K vt.1),
    (read z i).mpr ⟨zw,rfl⟩,(read' z j).mpr ⟨zw,rfl⟩,vt,uc⟩

include Z in
theorem gh_wide_tag_unique (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (ar : M.mem a R) (br : M.mem b R)
    (one : GhWideTag w f g R z i j a c) (two : GhWideTag w f g R z k l b c) :
    i=k ∧ j=l ∧ a=b := by
  have raw y (yr : M.mem y R) := fn0_of_function_l K ((real.2 y).mp yr)
  obtain ⟨u,ur,v,vr,t,tr,zi,zj,vt,uc⟩ := one
  obtain ⟨u',ur',v',vr',t',tr',zk,zl,vt',uc'⟩ := two
  obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (raw _ ur) (raw _ tr)
    (raw _ ur') (raw _ tr') uc uc'
  obtain ⟨rfl,ab⟩ := gh_codePair_inj Z idx (raw _ vr) (raw _ ar)
    (raw _ vr') (raw _ br) vt vt'
  exact ⟨((real.2 u).mp ur).1.2 z _ _ zi zk,((real.2 v).mp vr).1.2 z _ _ zj zl,ab⟩

set_predicate GhWideBit / ghWideBit_m (w f g R z o e D P G p r L c) in M :=
  ⟪GhWideTag(w,f,g,R,z,z,z,r,c) ∨
    (∃ i ∈ w, ∃ d ∈ D, ∃ k ∈ w, ∃ a ∈ R, rd_entry0_sat_l(i,d,p) ∧
      rd_entry0_sat_l(d,k,G) ∧ rd_entry0_sat_l(z,k,a) ∧ GhWideTag(w,f,g,R,z,o,i,a,c)) ∨
    (∃ i ∈ w, ∃ Y ∈ P, ∃ a ∈ R, rd_entry0_sat_l(i,Y,L) ∧ a ∈ Y ∧ GhWideTag(w,f,g,R,z,e,i,a,c))⟫

theorem gh_wide_bit_delta {n} (w f g R z o e D P G p r L c : Term n) :
    (ghWideBit_m w f g R z o e D P G p r L c).IsDelta0 :=
  .disj (gh_wide_tag_delta ..) <| .disj
    (.existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
      .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <|
        .conj (rd_entry0_delta_l ..) (gh_wide_tag_delta ..))
    (.existsMem _ <| .existsMem _ <| .existsMem _ <|
      .conj (rd_entry0_delta_l ..) <| .conj (.mem _ _) (gh_wide_tag_delta ..))

set_predicate GhWideReads / ghWideReads_m (w f g R z o e D P G p r L B) in M :=
  ⟪∀ c ∈ R, c ∈ B ↔ GhWideBit(w,f,g,R,z,o,e,D,P,G,p,r,L,c)⟫

theorem gh_wide_reads_delta {n} (w f g R z o e D P G p r L B : Term n) :
    (ghWideReads_m w f g R z o e D P G p r L B).IsDelta0 :=
  .forallMem _ (.iff (.mem _ _) (gh_wide_bit_delta ..))

#print axioms gh_wide_tag_unique
end UltimateL.Intro.RankMarker
