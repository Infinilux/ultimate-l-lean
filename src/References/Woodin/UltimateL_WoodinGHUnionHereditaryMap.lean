import UltimateL_WoodinGHUnionHereditaryCode

/-! An internal real surjection onto H(κ⁺), obtained by evaluating the split relation and node codes. -/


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
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}


set_predicate GhUnionValue / ghUnionValue_m (w κ G C t u) in M using Z, Z.1, J :=
  ⟪∃ p x P i T F, GhSplit(w,t,p,x) ∧ rd_entry0_sat_l(p,P,C) ∧ rd_entry0_sat_l(x,i,G) ∧
    wc_map_sat_l(κ,P,T,F) ∧ rd_entry0_sat_l(i,u,F)⟫

include real in
set_option maxHeartbeats 3200000 in
theorem gh_union_hereditary_map (ok : M.IsOrdinal κ) (hart : M.IsHartogsNumber J η κ)
    (pr : M.IsCartesianProduct J W κ κ) (py : M.IsPowerSetOf Y W) (hh : H_d J η X)
    (gf : M.IsSetFunctionFromTo J G R κ) (go : M.IsSetSurjectiveOnto J G R κ)
    (cf : M.IsSetFunctionFromTo J C R Y) (wf : ∀ p P, Rd_entry_d p P C → Wf_rel_d κ P)
    (co : ∀ P, M.MemberSubset P W → Wf_rel_d κ P → ∃ p, M.mem p R ∧ Rd_entry_d p P C) :
    ∃ E, M.IsSetFunctionFromTo J E R X ∧ M.IsSetSurjectiveOnto J E R X ∧
      ∀ t u, Rd_entry_d t u E → GhUnionValue Z w κ G C t u := by
  obtain ⟨l,r,coord,spl⟩ := gh_coordinates_split Z real
  obtainₛ (point) E,ef,read := ⟪t ∈ R ↦ u ∈ X | GhUnionValue(w,κ,G,C,t,u)⟫ using J
  case value =>
    intro t tr
    have ft := fn0_of_function_l K ((real.2 _).mp tr)
    obtain ⟨P,py',pp⟩ := cf.2.2 _ ((real.2 _).mpr (fn0_function_l K (coord.1.2.2 _ ft)))
    obtain ⟨i,ik,xi⟩ := gf.2.2 _ ((real.2 _).mpr (fn0_function_l K (coord.2.1.2.2 _ ft)))
    obtain ⟨T,F,wc⟩ := wc_map_exists_l Z (wf _ _ pp)
    obtain ⟨u,ut,iu⟩ := wc.function.2.1 _ ik
    refine ⟨u,(gh_union_hereditary_iff Z ok hart pr hh).mpr ⟨P,T,F,(py _).mp py',wc,ut⟩,
      ⟨l t,r t,P,i,T,F,spl t ft,pp,xi,wc,iu⟩,?_⟩
    rintro v ⟨q,y,Q,j,V,L,s,qq,yj,wc',jv⟩
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (spl t ft) s
    obtain rfl := cf.1.2 _ _ _ pp qq
    obtain rfl := gf.1.2 _ _ _ xi yj
    obtain rfl := wc.graph_unique_l Z wc'
    exact (fn0_function_l K wc.function).1.2 _ _ _ iu jv
  refine ⟨E,ef,?_,fun _ _ tu => ((read _ _).mp tu).2⟩
  intro u ux
  obtain ⟨P,T,F,pw,wc,ut⟩ := (gh_union_hereditary_iff Z ok hart pr hh).mp ux
  obtain ⟨p,rp,pp⟩ := co _ pw (wc.well_founded_l K)
  obtain ⟨i,ik,iu⟩ := wc.onto _ ut
  obtain ⟨x,rx,xi⟩ := go _ ik
  obtain ⟨t,tr,s⟩ := gh_split_pair Z real rp rx
  exact ⟨t,tr,(read _ _).mpr ⟨tr,p,x,P,i,T,F,s,pp,xi,wc,iu⟩⟩

#print axioms gh_union_hereditary_map
end UltimateL.Intro.RankMarker
