import UltimateL_WoodinGHParameterSmall

/-! Real names with three tags. A single digit of the first component distinguishes ℝ, a literal real given by the second component, and a hereditarily finite value. -/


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

set_predicate GhParameterValue / ghParameterValue_m (R E z o t b u) in M using Z.1 :=
  ⟪(GhEqual(t,z) → GhEqual(u,R)) ∧ (GhEqual(t,o) → GhEqual(u,b)) ∧
    (¬ GhEqual(t,z) → ¬ GhEqual(t,o) → ∃ i, rd_entry0_sat_l(z,i,b) ∧ rd_entry0_sat_l(i,u,E))⟫

set_predicate GhParameterName / ghParameterName_m (w R f g E z o x u) in M using Z.1 :=
  ⟪∃ a ∈ R, ∃ b ∈ R, ∃ t ∈ w, GhCodePair(w,f,g,a,b,x) ∧ rd_entry0_sat_l(z,t,a) ∧
    GhParameterValue(R,E,z,o,t,b,u)⟫

include real idx ef in
theorem gh_parameter_unique (name : GhParameterName (M:=M) w R f g E z o x u)
    (other : GhParameterName (M:=M) w R f g E z o x v) : u = v := by
  have rf d (dr : M.mem d R) := fn0_of_function_l K ((real.2 d).mp dr)
  obtain ⟨a,ar,b,br,t,_,pair,zt,top,lit,small⟩ := name
  obtain ⟨a',ar',b',br',t',_,pair',zt',top',lit',small'⟩ := other
  obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf _ ar) (rf _ br) (rf _ ar') (rf _ br') pair pair'
  obtain rfl := ((real.2 a).mp ar).1.2 _ _ _ zt zt'
  by_cases tz : t = z
  · exact (top tz).trans (top' tz).symm
  by_cases to' : t = o
  · exact (lit to').trans (lit' to').symm
  obtain ⟨i,zi,iu⟩ := small tz to'
  obtain ⟨j,zj,jv⟩ := small' tz to'
  obtain rfl := ((real.2 b).mp br).1.2 _ _ _ zi zj
  exact (fn0_function_l K ef).1.2 _ _ _ iu jv

include real idx ef zw zo in
theorem gh_parameter_total (xr : M.mem x R) :
    ∃ u, (u = R ∨ M.mem u R ∨ M.mem u C) ∧ GhParameterName (M:=M) w R f g E z o x u := by
  obtain ⟨a,b,af,bf,pair⟩ := gh_unpair_real Z idx (fn0_of_function_l K ((real.2 x).mp xr))
  have ar := (real.2 a).mpr (fn0_function_l K af)
  have br := (real.2 b).mpr (fn0_function_l K bf)
  obtain ⟨t,tw,zt⟩ := af.2.1 z zw
  by_cases tz : t = z
  · exact ⟨R,.inl rfl,a,ar,b,br,t,tw,pair,zt,fun _ => rfl,
      fun h => (zo (tz.symm.trans h)).elim,fun h => (h tz).elim⟩
  by_cases to' : t = o
  · exact ⟨b,.inr (.inl br),a,ar,b,br,t,tw,pair,zt,fun h => (tz h).elim,fun _ => rfl,
      fun _ h => (h to').elim⟩
  obtain ⟨i,iw,zi⟩ := bf.2.1 z zw
  obtain ⟨u,uc,iu⟩ := ef.2.1 i iw
  exact ⟨u,.inr (.inr uc),a,ar,b,br,t,tw,pair,zt,fun h => (tz h).elim,fun h => (to' h).elim,
    fun _ _ => ⟨i,zi,iu⟩⟩

include real idx zw in
theorem gh_parameter_tag (tw : M.mem t w) (br : M.mem b R)
    (value : GhParameterValue (M:=M) R E z o t b u) :
    ∃ x, M.mem x R ∧ GhParameterName (M:=M) w R f g E z o x u := by
  obtain ⟨a,af,read⟩ := ZF.exists_constantFunction Z J (source:=w) tw
  obtain ⟨x,pair⟩ := gh_codePair_exists Z real.1 idx (fn0_of_function_l K af)
    (fn0_of_function_l K ((real.2 b).mp br))
  exact ⟨x,(real.2 x).mpr (fn0_function_l K pair.1),a,(real.2 a).mpr af,b,br,t,tw,pair,
    (read z t).mpr ⟨zw,rfl⟩,value⟩

#print axioms gh_parameter_unique
#print axioms gh_parameter_total
#print axioms gh_parameter_tag
end UltimateL.Intro.RankMarker
