import UltimateL_WoodinGHTotalResponses
import UltimateL_WoodinGHColumnRelation

/-! Flatten the diagonal evaluations of each code into one real, including nonstandard positions. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax
variable (np : Npair_d J w N) (zero : ∀ i, ¬ M.mem i z) (zw : M.mem z w)
    (resp : GhResponses (M := M) w R L) (chart : M.IsSetFunction J G)
variable {s v k d p t e o : M.Domain}
variable (total : GhTotalResponses (M := M) R L)

set_predicate GhOutputsAt / ghOutputsAt_m (w R L c k v) in M :=
  ⟪∃ p ∈ R, GhProbeKey(w,c,k,p) ∧ GhRun(L,c,p,v)⟫

set_predicate GhResponseRows / ghResponseRows_m (w R N L c s) in M using Z, J, Z.1 :=
  ⟪∀ k ∈ w, ∃ v ∈ R, GhOutputsAt(w,R,L,c,k,v) ∧ GhUnpack(w,N,s,k,v)⟫

include real total in
theorem gh_output_unique (cr : M.mem c R) (xr : M.mem x R) (yr : M.mem y R)
    (a : GhOutputsAt (M := M) w R L c k x) (b : GhOutputsAt (M := M) w R L c k y) : x = y := by
  obtain ⟨p,pr,pk,px⟩ := a
  obtain ⟨q,qr,qk,qy⟩ := b
  obtain rfl := gh_probe_key_unique Z real pr qr pk qk
  obtain ⟨_,_,_,uniq⟩ := total c cr p pr
  exact (uniq x xr px).symm.trans (uniq y yr qy)

include real np total in
theorem gh_response_rows (cr : M.mem c R) :
    ∃ s, M.mem s R ∧ GhResponseRows Z w R N L c s ∧
      ∀ t, M.mem t R → GhResponseRows Z w R N L c t → s = t := by
  obtainₛ (point) f,ff,read := ⟪k ∈ w ↦ v ∈ R | v ∈ R ∧ GhOutputsAt(w,R,L,c,k,v)⟫ using J
  case total =>
    intro k kw
    obtain ⟨p,pr,key⟩ := gh_probe_key Z real cr kw
    obtain ⟨v,vr,pv,_⟩ := total c cr p pr
    have hit : GhOutputsAt (M := M) w R L c k v := ⟨p,pr,key,pv⟩
    exact ⟨v,vr,hit⟩
  case unique =>
    intro _ _ _ _ h e
    exact gh_output_unique Z real total cr h.1 e.1 h.2 e.2
  obtain ⟨s,sf,flat⟩ := real_sequence_flatten Z real np (fn0_of_function_l K ff)
  have rows : GhResponseRows Z w R N L c s := by
    intro k kw
    obtain ⟨v,vr,kv⟩ := ff.2.2 k kw
    exact ⟨v,vr,((read k v).mp kv).2.2,flat k v kv⟩
  have sr := (real.2 s).mpr (fn0_function_l K sf)
  refine ⟨s,sr,rows,fun t tr h => gh_rows_ext Z real np sr tr ?_⟩
  intro k kw
  obtain ⟨v,vr,hit,a⟩ := rows k kw
  obtain ⟨u,ur,val,b⟩ := h k kw
  obtain rfl := gh_output_unique Z real total cr vr ur hit val
  exact ⟨v,a,b⟩

include real total in
theorem gh_response_hit (cr : M.mem c R) (rows : GhResponseRows Z w R N L c s)
    (kw : M.mem k w) :
    GhProbe (M := M) w R L G c k d ↔ GhRowHit Z w R N G s k d := by
  obtain ⟨v,vr,hit,h⟩ := rows k kw
  constructor
  · rintro ⟨p,pr,key,u,ur,run,m⟩
    obtain rfl := gh_output_unique Z real total cr vr ur hit ⟨p,pr,key,run⟩
    exact ⟨v,vr,h,m⟩
  · rintro ⟨u,ur,get,m⟩
    obtain rfl := gh_unpack_unique Z real vr ur h get
    obtain ⟨p,pr,key,run⟩ := hit
    exact ⟨p,pr,key,v,vr,run,m⟩

#print axioms gh_output_unique
#print axioms gh_response_rows
#print axioms gh_response_hit
end UltimateL.Intro.RankMarker
