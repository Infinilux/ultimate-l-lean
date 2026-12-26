import UltimateL_WoodinGHHoldFixed

/-! Record a positive child row together with a witness contained
in the fixed set. Use a local probe, so the formula needs no powerset. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_option maxHeartbeats 2700000 in
set_predicate GhHoldSearch_d / ghHoldSearch_m (w B V a u i) in M using I :=
  ⟪∃ v ∈ V, v ⊆ B ∧ ∃ b L, Senv_update_d(u,i,v,b) ∧ b ∈ L ∧ GhEchoProbe_d(w,V,a,b,L)⟫
end

def GhHoldSearch (T w B V a u i : M.Domain) : Prop :=
  ∃ v b L, M.mem v V ∧ M.MemberSubset v B ∧ M.mem b T ∧ M.mem L T ∧
    Senv_update_d J u i v b ∧ M.mem b L ∧ GhEchoProbe Z T w V a b L

variable (nt : Nonempty {x // M.mem x T})
local_alias "N" => rt_model_l T nt
local_alias "I₀" => rt_pair_l tt nt Z.1 (gh_rud_pair Z rt)

set_option maxHeartbeats 2400000 in
theorem gh_hold_search_read (w B V a u i : (N).Domain) :
    GhHoldSearch_d I₀ w B V a u i ↔ GhHoldSearch Z T w.val B.val V.val a.val u.val i.val := by
  have probe := gh_echo_probe_read Z tt nt rt
  have change := gh_rud_update Z tt nt rt
  constructor
  · rintro ⟨v,vv,sub,b,L,up,hit,h⟩
    exact ⟨v.val,b.val,L.val,vv,fun z zv => sub ⟨z,tt v.val v.property z zv⟩ zv,
      b.property,L.property,(change u i v b).mp up,hit,(probe w V a b L).mp h⟩
  rintro ⟨v,b,L,vv,sub,bt,lt,up,hit,h⟩
  let z : (N).Domain := ⟨v,tt V.val V.property v vv⟩
  exact ⟨z,vv,fun x => sub x.val,⟨b,bt⟩,⟨L,lt⟩,(change u i z ⟨b,bt⟩).mpr up,
    hit,(probe w V a ⟨b,bt⟩ ⟨L,lt⟩).mpr h⟩

#print axioms gh_hold_search_read
end UltimateL.Intro.RankMarker
