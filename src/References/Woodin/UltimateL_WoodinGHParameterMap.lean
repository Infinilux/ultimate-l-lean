import UltimateL_WoodinGHParameterName

/-! The range is transitive and contains the set of all reals as an element, as well as each individual real. -/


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

variable (range : GhDigitRange (M:=M) w C) (ef : Fn0_d w C E)
  (onto : M.IsSetSurjectiveOnto J E w C)
  (zw : M.mem z w) (ow : M.mem o w) (zo : z ≠ o)

include real idx onto zw ow zo in
theorem gh_parameter_onto (oz : M.mem z o) (hit : u = R ∨ M.mem u R ∨ M.mem u C) :
    ∃ x, M.mem x R ∧ GhParameterName (M:=M) w R f g E z o x u := by
  rcases hit with rfl|ur|uc
  · exact gh_parameter_tag Z real idx zw zw ((real.2 f).mpr (fn0_function_l K idx.fst))
      ⟨fun _ => rfl,fun h => (zo h).elim,fun h => (h rfl).elim⟩
  · exact gh_parameter_tag Z real idx zw ow ur ⟨fun h => (zo h.symm).elim,
      fun _ => rfl,fun _ h => (h rfl).elim⟩
  obtain ⟨i,iw,iu⟩ := onto u uc
  obtain ⟨b,bf,read⟩ := ZF.exists_constantFunction Z J (source:=w) iw
  obtain ⟨t,suc,tw⟩ := real.1.1.2 o ow
  have tz : t ≠ z := fun h => KP.mem_irrefl_d K t (h.symm ▸ (suc z).mpr (.inl oz))
  have to' : t ≠ o := fun h => KP.mem_irrefl_d K o (h ▸ suc.predecessor_mem)
  exact gh_parameter_tag Z real idx zw tw ((real.2 b).mpr bf) ⟨fun h => (tz h).elim,
    fun h => (to' h).elim,fun _ _ => ⟨i,(read z i).mpr ⟨zw,rfl⟩,iu⟩⟩

include real idx range ef onto zw ow zo in
set_option maxHeartbeats 2600000 in
theorem gh_parameter_map (oz : M.mem z o) :
    ∃ T F, M.TransitiveSet T ∧ M.mem R T ∧ (∀ u, M.mem u T ↔ u = R ∨ M.mem u R ∨ M.mem u C) ∧
      M.IsSetFunctionFromTo J F R T ∧ M.IsSetSurjectiveOnto J F R T ∧
      ∀ x u, Rd_entry_d x u F ↔ M.mem x R ∧ GhParameterName (M:=M) w R f g E z o x u := by
  obtainₛ B,un := ⟪R ∪ C⟫
  obtainₛ S,sing := ⟪{R,R}⟫
  obtainₛ T,join := ⟪S ∪ B⟫
  have law u : M.mem u T ↔ u = R ∨ M.mem u R ∨ M.mem u C :=
    (join u).trans (or_congr ((sing u).trans ⟨fun h => h.elim id id,.inl⟩) (un u))
  have trans : M.TransitiveSet T := by
    intro u ut v vu
    apply (law v).mpr
    rcases (law u).mp ut with rfl|ur|uc
    · exact .inr (.inl vu)
    · exact .inr (.inr (range.2 u (fn0_of_function_l K ((real.2 u).mp ur)) v vu))
    exact .inr (.inr (range.1 u uc v vu))
  obtainₛ (point) F,fn,read := ⟪x ∈ R ↦ u ∈ T | GhParameterName(w,R,f,g,E,z,o,x,u)⟫ using J
  case value =>
    intro x xr
    obtain ⟨u,hit,name⟩ := gh_parameter_total Z real idx ef zw zo xr
    exact ⟨u,(law u).mpr hit,name,fun _ other => gh_parameter_unique Z real idx ef name other⟩
  refine ⟨T,F,trans,(law R).mpr (.inl rfl),law,fn,?_,read⟩
  intro u ut
  obtain ⟨x,xr,name⟩ := gh_parameter_onto Z real idx onto zw ow zo oz ((law u).mp ut)
  exact ⟨x,xr,(read x u).mpr ⟨xr,name⟩⟩

#print axioms gh_parameter_onto
#print axioms gh_parameter_map
end UltimateL.Intro.RankMarker
