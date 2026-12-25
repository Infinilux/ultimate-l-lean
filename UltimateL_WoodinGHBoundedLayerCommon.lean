import UltimateL_WoodinGHBoundedLayerHF

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

variable {I f g x q α ζ τ η F W u v y p : M.Domain}

variable {o P G P₁ G₁ U₁ X₁ D₁ S₁ β₁ T₁ : M.Domain}


theorem GhLayerCharts.flip (charts : GhLayerCharts (M:=M) R P U U₁ G G₁) :
    GhLayerCharts (M:=M) R P U₁ U G₁ G := by
  obtain ⟨gu,gu₁,law,onto,single⟩ := charts
  refine ⟨gu₁,gu,fun r y => (law r y).symm,?_,?_⟩
  · intro y yp
    obtain ⟨r,rr,ry⟩ := onto y yp
    exact ⟨r,rr,(law r y).mp ry⟩
  · exact fun r u v a b => single r u v ((law r u).mpr a) ((law r v).mpr b)

include Z in
set_option maxHeartbeats 1500000 in
/-- Transfer an actual subset of the common quotient. Unlike the
earlier spill argument neither stage need include the other. -/
theorem gh_layer_common_subset
    (lim : M.IsLimitOrdinal β) (tr : M.TransitiveSet S) (up : Ja_d S β U) (ru : M.mem R U)
    (lim₁ : M.IsLimitOrdinal β₁) (tr₁ : M.TransitiveSet S₁) (up₁ : Ja_d S₁ β₁ U₁)
    (agree : ∀ B, M.MemberSubset B R → (M.mem B U ↔ M.mem B U₁))
    (charts : GhLayerCharts (M:=M) R P U U₁ G G₁)
    (pu₁ : M.mem P U₁) (yu : M.mem Y U) (yp : M.MemberSubset Y P) : M.mem Y U₁ := by
  obtain ⟨gu,gu₁,law,onto,single⟩ := charts
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ ghSpillDomain_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ : Env M 2 := ⟨fun i => [G,Y].get i,fun _ => G⟩
  obtain ⟨B,bu,read⟩ := plain_jensen_limit_separation Z lim tr up ru φ ρ
    (Fin.cases gu (Fin.cases yu (fun i => i.elim0)))
  have dom r : M.mem r B ↔ M.mem r R ∧ GhSpillDomain G Y r := by
    rw [read]
    simp only [φ,schema_eval,ghSpillDomain_sat_l Z.1]
    rfl
  have bu₁ := (agree B (fun r rb => ((dom r).mp rb).1)).mp bu
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ ghSpillRange_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let σ : Env M 2 := ⟨fun i => [G₁,B].get i,fun _ => G₁⟩
  obtain ⟨D,du₁,row⟩ := plain_jensen_limit_separation Z lim₁ tr₁ up₁ pu₁ ψ σ
    (Fin.cases gu₁ (Fin.cases bu₁ (fun i => i.elim0)))
  have ran z : M.mem z D ↔ M.mem z P ∧ GhSpillRange G₁ B z := by
    rw [row]
    simp only [ψ,schema_eval,ghSpillRange_sat_l Z.1]
    rfl
  have eq : D=Y := by
    apply Z.1.eq_of_same_members
    intro z
    rw [ran]
    constructor
    · rintro ⟨_,r,rb,rz⟩
      obtain ⟨_,y,hy,ry⟩ := (dom r).mp rb
      exact single r y z ry ((law r z).mpr rz) ▸ hy
    · intro zy
      obtain ⟨r,rr,rz⟩ := onto z (yp z zy)
      exact ⟨yp z zy,r,(dom r).mpr ⟨rr,z,zy,rz⟩,(law r z).mp rz⟩
  exact eq ▸ du₁

include Z in
set_option maxHeartbeats 1700000 in
/-- A single first digit supplies the row number of the assignment
code. The two product charts have exactly the same edges. -/
theorem gh_layer_product_charts
    (real : Baire_d J w R) (lim : M.IsLimitOrdinal β) (wb : M.mem w β)
    (tr : M.TransitiveSet S) (up : Ja_d S β U) (ru : M.mem R U)
    (lim₁ : M.IsLimitOrdinal β₁) (wb₁ : M.mem w β₁)
    (tr₁ : M.TransitiveSet S₁) (up₁ : Ja_d S₁ β₁ U₁) (ru₁ : M.mem R U₁)
    (pu : M.mem P U) (pu₁ : M.mem P U₁)
    (charts : GhLayerCharts (M:=M) R P U U₁ G G₁) :
    ∃ B F F₁, M.mem B U ∧ M.mem B U₁ ∧ M.IsCartesianProduct J B w P ∧
      GhLayerCharts (M:=M) R B U U₁ F F₁ := by
  obtain ⟨gu,gu₁,law,onto,single⟩ := charts
  obtain ⟨B,F,o,bu,prod,fu,oz,ow,read⟩ :=
    gh_sliding_spill_product_read Z real lim wb tr up ru pu gu
  obtain ⟨B₁,F₁,o₁,bu₁,prod₁,fu₁,oz₁,_,read₁⟩ :=
    gh_sliding_spill_product_read Z real lim₁ wb₁ tr₁ up₁ ru₁ pu₁ gu₁
  have eq := Z.1.eq_of_same_members o₁ o (fun i => iff_of_false (oz₁ i) (oz i))
  subst o₁
  have eq' := Z.1.eq_of_same_members B₁ B (fun p => (prod₁ p).trans (prod p).symm)
  subst B₁
  refine ⟨B,F,F₁,bu,bu₁,prod,fu,fu₁,?_,?_,?_⟩
  · intro r y
    rw [read,read₁]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨n,nw,u,up,t,rt,p,head,e⟩
      exact ⟨n,nw,u,up,t,rt,p,head,(law t u).mp e⟩
    · rintro ⟨n,nw,u,up,t,rt,p,head,e⟩
      exact ⟨n,nw,u,up,t,rt,p,head,(law t u).mpr e⟩
  · intro p pd
    obtain ⟨n,nw,y,yp,pr⟩ := (prod p).mp pd
    obtain ⟨t,rt,ty⟩ := onto y yp
    obtain ⟨r,rr,ht⟩ := gh_spill_prepend Z real oz ow nw rt
    exact ⟨r,rr,(read r p).mpr ⟨rr,pd,n,nw,y,yp,t,rt,pr,ht,ty⟩⟩
  · intro r a b wa wb'
    obtain ⟨rr,_,n,_,y,_,t,rt,pr,ht,ty⟩ := (read r a).mp wa
    obtain ⟨_,_,n',_,y',_,t',rt',pr',ht',ty'⟩ := (read r b).mp wb'
    obtain ⟨rfl,rfl⟩ := gh_spill_head_tail_unique Z real rr rt rt' ht ht'
    have e := single t y y' ty ty'
    exact J.unique pr (e.symm ▸ pr')

#print axioms GhLayerCharts.flip
#print axioms gh_layer_common_subset
#print axioms gh_layer_product_charts
end UltimateL.Intro.RankMarker
