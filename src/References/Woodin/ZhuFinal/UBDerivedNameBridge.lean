import UBDerivedAuxSymmetricReal
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W X : Structure.{0}} (ZW : W.Models ZF) (ZX : X.Models ZF)
local_alias "KW" => ZF.modelsKP ZW
local_alias "J" => kp_pair_l KW
local_alias "KX" => ZF.modelsKP ZX
local_alias "I" => kp_pair_l KX
set_option maxHeartbeats 3000000

include ZW ZX in
/-- A supported name has exactly its actual canonical quotient
interpretation, without assuming external Acc of the name. -/
theorem vp_nv_actual_qvalue_iff (j : FullMap W X) {P L : W.Domain} {H : X.Domain}
    (O : Cond_order_d W P L P) (hs : X.MemberSubset H (j.map P))
    (gen : Generic_d W P L P (fun q=>X.mem (j.map q) H))
    (r : FullMap (extension_l W ZW P L P (fun q=>X.mem (j.map q) H)) X)
    (law : ∀ a,ActualQValue ZW j P L P H a (r.map a))
    {V τ : W.Domain} (τV : W.mem τ V) (supp : Supp_d W P V)
    {y : (extension_l W ZW P L P (fun q=>X.mem (j.map q) H)).Domain}
    (ty : Qval_d W P L P (fun q=>X.mem (j.map q) H) τ y) :
    ∀ x,Nv_value_d (M:=X) H (j.map V) (j.map τ) x ↔ x=r.map y := by
  intro x
  constructor
  · rintro ⟨_,R,B,F,edges,ev,tx⟩
    exact (actual_qvalue_eq_iff ZW ZX j O hs gen ⟨τ,V,R,B,F,ty,τV,supp,edges,ev,tx⟩ (law y)).mpr rfl
  · rintro rfl
    obtain ⟨R,B,F,edges,ev⟩ := nv_eval_exists_l ZX H (j.map V)
    obtain ⟨x,_,tx⟩ := ev.function.2.1 (j.map τ) (j.mem.mpr τV)
    have eq := (actual_qvalue_eq_iff ZW ZX j O hs gen ⟨τ,V,R,B,F,ty,τV,supp,edges,ev,tx⟩ (law y)).mpr rfl
    exact ⟨j.mem.mpr τV,R,B,F,edges,ev,eq ▸ tx⟩

include ZW ZX in
/-- If two actual filters agree on the condition domain of a
supported old name, their actual supported valuations coincide.
All accepted edges in the name support are then literally equal. -/
theorem vp_nv_filter_agree (j : FullMap W X) {C V τ : W.Domain} {H F x : X.Domain}
    (supp : Supp_d W C V) (agree : ∀ p,W.mem p C→(X.mem (j.map p) H↔X.mem (j.map p) F)) :
    Nv_value_d (M:=X) H (j.map V) (j.map τ) x↔Nv_value_d (M:=X) F (j.map V) (j.map τ) x := by
  have support := (image_supp_l KW ZX.1 j.map j.inj j.full).mp supp
  have h {s t : X.Domain} (tV : X.mem t (j.map V)) {p : X.Domain} (sp : Entry_d X s p t) : X.mem p H↔X.mem p F := by
    have pC := (supp_entry_l X support tV sp).2
    obtain ⟨p₀,pC₀,rfl⟩ := (j.full C p).mp pC
    exact agree p₀ pC₀
  have ed R : Nv_edges_d H (j.map V) R↔Nv_edges_d F (j.map V) R := by
    constructor
    · intro e
      exact ⟨e.pairs,fun s t=>(e.read s t).trans ⟨fun ⟨sV,tV,p,pH,sp⟩=>⟨sV,tV,p,(h tV sp).mp pH,sp⟩,
        fun ⟨sV,tV,p,pF,sp⟩=>⟨sV,tV,p,(h tV sp).mpr pF,sp⟩⟩⟩
    · intro e
      exact ⟨e.pairs,fun s t=>(e.read s t).trans ⟨fun ⟨sV,tV,p,pF,sp⟩=>⟨sV,tV,p,(h tV sp).mpr pF,sp⟩,
        fun ⟨sV,tV,p,pH,sp⟩=>⟨sV,tV,p,(h tV sp).mp pH,sp⟩⟩⟩
  exact ⟨fun ⟨v,R,B,G,edges,ev,read⟩=>⟨v,R,B,G,(ed R).mp edges,ev,read⟩,
    fun ⟨v,R,B,G,edges,ev,read⟩=>⟨v,R,B,G,(ed R).mpr edges,ev,read⟩⟩

#print axioms vp_nv_actual_qvalue_iff
#print axioms vp_nv_filter_agree
end UltimateL.HODSeat.RelativeDegree.Vopenka
