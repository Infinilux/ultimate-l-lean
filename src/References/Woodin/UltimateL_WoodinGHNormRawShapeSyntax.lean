import UltimateL_WoodinGHNormNamedCertifiedCore
import UltimateL_WoodinGHNormPackedLanesRead
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- Source coordinate ordering is R,B,P,S,β,D,t,A,F,W; the oracle's
packed lane binds the designated names of t and D, not arbitrary new
names with the same values. The unchanged parameters p,q hold f,g. -/
noncomputable def ghNormShapeAt {m} (p q : Fin m) (ns : Fin 10 → Fin m) : Rt_form_m m :=
  .conj (ghNormMainLaneAt ghNormRawChartTest (fun i=>[p,q].get i) p q)
    (.conj (ghNormMainLaneAt ghNormFullRealCarrier (fun i=>[ns 0,p,q].get i) p q)
      (.conj (ghNormMainLaneAt (ghNormChartCoreAt p q ns) id p q)
        (kc_rt_rename_m ghNormNamesTag (fun i=>[ns 6,ns 5,p,q].get i))))

def GhNormPinnedTag (w R f g H nb nd : M.Domain) : Prop :=
  ∃ m, M.mem m R ∧ GhCodePair w f g nb nd m ∧
    ∀ u, M.mem u R → (u=m ↔ ∃ c, M.mem c H ∧ GhCodePair w f g u g c)

/-- Model-external vectors are just notation for a fixed finite list
of real variables and the actual sets they denote. -/
structure GhNormNamedShape {m} (w R f g H T L G : M.Domain) (ns : Fin 10 → Fin m)
    (v : Fin m → M.Domain) (objs : Fin 10 → M.Domain) : Prop where
  lane : GhNormMainLane (M:=M) w R f g H L
  chart : GhNormChartBase (M:=M) w R f g T L G
  values : ∀ i, Rd_entry_d (v (ns i)) (objs i) G
  full : objs 0 = R
  core : GhNormCertifiedCore (M:=M) (objs 0) (objs 1) (objs 2) (objs 3) (objs 4)
    (objs 5) (objs 6) (objs 7) (objs 8) (objs 9)
  tag : GhNormPinnedTag (M:=M) w R f g H (v (ns 6)) (v (ns 5))

section
variable {w R f g H : M.Domain} (real : Baire_d J w R)
    (dc : Dc_d J w) (idx : Kc_index_d J w f g) (hr : M.MemberSubset H R)
    {m : Nat} (p q : Fin m) (ns : Fin 10 → Fin m) (v : Fin m → M.Domain)
    (hp : v p=f) (hq : v q=g) (vr : ∀ i, M.mem (v i) R)

include Z real dc idx hr hp hq vr

private theorem shape_chart_iff {L : M.Domain} (lane : GhNormMainLane (M:=M) w R f g H L) :
    Rt_truth_d H R (ghNormMainLaneAt ghNormRawChartTest (fun i=>[p,q].get i) p q) v ↔
      ∃ T G, GhNormChartBase (M:=M) w R f g T L G := by
  have e : v ∘ (fun i : Fin 2=>[p,q].get i) = fun i=>[f,g].get i :=
    funext (Fin.cases hp (Fin.cases hq (fun j=>j.elim0)))
  exact (gh_norm_main_lane_at Z real idx hr lane _ _ p q v hp hq (fun _=>vr _)).trans
    ((Iff.of_eq (congrArg (Rt_truth_d L R ghNormRawChartTest) e)).trans
      (gh_norm_raw_chart_test_exact Z real dc idx lane.1))

private theorem shape_parts {T L G : M.Domain} (lane : GhNormMainLane (M:=M) w R f g H L)
    (chart : GhNormChartBase (M:=M) w R f g T L G) (o : Fin 10 → M.Domain)
    (vals : ∀ i,Rd_entry_d (v (ns i)) (o i) G) :
    Rt_truth_d H R (ghNormShapeAt p q ns) v ↔
      o 0=R ∧ GhNormCertifiedCore (M:=M) (o 0) (o 1) (o 2) (o 3) (o 4) (o 5) (o 6) (o 7) (o 8) (o 9) ∧
      GhNormPinnedTag (M:=M) w R f g H (v (ns 6)) (v (ns 5)) := by
  have e₀ : v ∘ (fun i : Fin 3 => [ns 0,p,q].get i) = fun i=>[v (ns 0),f,g].get i :=
    funext (Fin.cases rfl (Fin.cases hp (Fin.cases hq (fun j=>j.elim0))))
  have et : v ∘ (fun i : Fin 4=>[ns 6,ns 5,p,q].get i) = fun i=>[v (ns 6),v (ns 5),f,g].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases hp (Fin.cases hq (fun j=>j.elim0)))))
  have ok₀ := (shape_chart_iff Z real dc idx hr p q v hp hq vr lane).mpr ⟨T,G,chart⟩
  refine (and_iff_right ok₀).trans (and_congr ?_ (and_congr ?_ ?_))
  · exact (gh_norm_main_lane_at Z real idx hr lane _ _ p q v hp hq (fun _=>vr _)).trans
      ((Iff.of_eq (congrArg (Rt_truth_d L R ghNormFullRealCarrier) e₀)).trans
        (gh_norm_full_real_carrier Z real dc idx chart (vr _) (vals 0)))
  · exact (gh_norm_main_lane_at Z real idx hr lane _ id p q v hp hq vr).trans
      (gh_norm_chart_core_at Z real idx chart p q ns v o hp hq (fun _=>vr _) vals)
  · exact (kc_rt_rename_truth_l ..).trans ((Iff.of_eq (congrArg (Rt_truth_d H R ghNormNamesTag) et)).trans
      (gh_norm_names_tag Z real idx hr (vr _) (vr _)))

/-- One actual finite real formula is equivalent to genuine global
metadata with the exact named Jensen certificate and exact cone seed.
No outside list of names, ordinal isomorphism or collapsed carrier is
fed to the checks. The cone and the original passing row are checked
separately. -/
theorem gh_norm_shape_at_exact :
    Rt_truth_d H R (ghNormShapeAt p q ns) v ↔
      ∃ T L G o, GhNormNamedShape (M:=M) w R f g H T L G ns v o := by
  constructor
  · intro yes
    obtain ⟨L,lane,_⟩ := gh_norm_main_lane_exists Z w R f g H
    obtain ⟨T,G,chart⟩ := (shape_chart_iff Z real dc idx hr p q v hp hq vr lane).mp yes.1
    obtain ⟨_,_,Q,wc,_⟩ := show GhNormChartBase (M:=M) w R f g T L G from chart
    have names (i : Fin 10) := wc.function.2.1 (v (ns i)) (vr _)
    let o := fun i=>Classical.choose (names i)
    have vals i : Rd_entry_d (v (ns i)) (o i) G := (Classical.choose_spec (names i)).2
    obtain ⟨h₁,h₂,h₃⟩ := (shape_parts Z real dc idx hr p q ns v hp hq vr lane chart o vals).mp yes
    exact ⟨T,L,G,o,lane,chart,vals,h₁,h₂,h₃⟩
  · rintro ⟨T,L,G,o,a⟩
    exact (shape_parts Z real dc idx hr p q ns v hp hq vr a.lane a.chart o a.values).mpr ⟨a.full,a.core,a.tag⟩

end

#print axioms gh_norm_shape_at_exact
end UltimateL.Intro.RankMarker