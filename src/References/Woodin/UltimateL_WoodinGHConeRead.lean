import UltimateL_WoodinGHRealSplit

/-! Real codes for every signed continuous preimage of a fixed set.
The code supplies a graph and a sign, so no choice of reducing maps
over a family is necessary. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded

set_predicate GhFlag / ghFlag_m (d t) in M :=
  ⟪∃ z, rd_entry0_sat_l(d,z,t) ∧ GhDelayEmpty(z)⟫

set_predicate GhReadCone / ghReadCone_m (ω R T U V E d A r B) in M using Z, Z.1, J :=
  ⟪∃ c t f X, GhSplit(ω,r,c,t) ∧ GhDelayedGraphCode(ω,R,T,U,V,E,d,c,f) ∧
    cont_sat_l(T,R,f) ∧ ((GhFlag(d,t) ∧ GhEqual(X,A)) ∨ (¬ GhFlag(d,t) ∧ cm_sat_l(R,A,X))) ∧
    ip_sat_l(R,f,X,B)⟫

variable {b : Basis M} {R A B B' r : M.Domain} (basis : b.Valid Z R)

include basis in
theorem gh_choose_flag (p : Prop) :
    ∃ t, M.mem t R ∧ (GhFlag (M := M) b.d t ↔ p) := by
  obtain ⟨z,hz,zw⟩ := basis.reals.1.1.1
  by_cases h : p
  · obtain ⟨t,fn,read⟩ := fn0_constant_l K (A := b.w) zw
    exact ⟨t,(basis.reals.2 t).mpr (fn0_function_l K fn),
      iff_of_true ⟨z,(read _ _).mpr ⟨basis.digit,rfl⟩,hz⟩ h⟩
  · obtain ⟨l,sl,lw⟩ := basis.reals.1.1.2 z zw
    obtain ⟨t,fn,read⟩ := fn0_constant_l K (A := b.w) lw
    refine ⟨t,(basis.reals.2 t).mpr (fn0_function_l K fn),iff_of_false ?_ h⟩
    rintro ⟨v,dv,empty⟩
    obtain rfl := ((read _ _).mp dv).2
    exact empty z sl.predecessor_mem

include basis in
theorem gh_read_cone (red : GhSignedReducible Z R b.T B A) :
    ∃ r, M.mem r R ∧ GhReadCone Z b.w R b.T b.U b.V b.E b.d A r B := by
  rcases red with ⟨f,cont,read⟩|⟨X,f,cm,cont,read⟩
  · obtain ⟨c,cr,code⟩ := continuous_baire_graph_real_code Z basis cont
    obtain ⟨t,tr,flag⟩ := gh_choose_flag Z basis True
    obtain ⟨r,rr,sp⟩ := gh_split_pair Z basis.reals cr tr
    exact ⟨r,rr,c,t,f,A,sp,(fun x xr y yr => code x xr y yr x xr),cont,.inl ⟨flag.mpr trivial,rfl⟩,read⟩
  · obtain ⟨c,cr,code⟩ := continuous_baire_graph_real_code Z basis cont
    obtain ⟨t,tr,flag⟩ := gh_choose_flag Z basis False
    obtain ⟨r,rr,sp⟩ := gh_split_pair Z basis.reals cr tr
    exact ⟨r,rr,c,t,f,X,sp,(fun x xr y yr => code x xr y yr x xr),cont,.inr ⟨flag.mp,cm⟩,read⟩

include basis in
theorem gh_read_cone_unique (h : GhReadCone Z b.w R b.T b.U b.V b.E b.d A r B)
    (k : GhReadCone Z b.w R b.T b.U b.V b.E b.d A r B') : B = B' := by
  obtain ⟨c,t,f,X,sp,code,cf,sgn,pre⟩ := h
  obtain ⟨c',t',g,Y,sp',dec,cg,sgn',pre'⟩ := k
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z basis.reals.1 sp sp'
  have eq : f = g := by
    apply cf.1.1.1.eq_of_pairMember_iff Z.1 cg.1.1.1
    intro x y
    constructor
    · intro xy
      have xr := cf.1.input_mem_of_pairMember xy
      have yr := cf.1.output_mem_of_pairMember xy
      exact (dec x xr y yr).mp ((code x xr y yr).mpr xy)
    · intro xy
      have xr := cg.1.input_mem_of_pairMember xy
      have yr := cg.1.output_mem_of_pairMember xy
      exact (code x xr y yr).mp ((dec x xr y yr).mpr xy)
  have same : X = Y := by
    rcases sgn with ⟨a,e⟩|⟨a,e⟩ <;> rcases sgn' with ⟨b',d⟩|⟨b',d⟩
    · exact Eq.trans e (Eq.symm d)
    · exact (b' a).elim
    · exact (a b').elim
    · exact Z.1.eq_of_same_members _ _ fun u => (e u).trans (d u).symm
  subst g Y
  exact Z.1.eq_of_same_members _ _ fun u => (pre u).trans (pre' u).symm

#print axioms gh_choose_flag
#print axioms gh_read_cone
#print axioms gh_read_cone_unique
end UltimateL.Intro.RankMarker
