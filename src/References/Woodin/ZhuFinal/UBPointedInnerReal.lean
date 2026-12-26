import UBPointedInnerPoset
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M N E V : Structure.{0}}
    (Z : M.Models ZF) (W : N.Models ZF) (ZE : E.Models ZF) (ZV : V.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "K0" => ZF.modelsKP W
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)
local_alias "JV" => kp_pair_l (ZF.modelsKP ZV)
set_option maxHeartbeats 2400000

include W ZV in
/-- Exact real capture in the local forcing extension from its
actual original tree generic. Four full maps commute on ground
objects; new branches are never confused with check-name reals. -/
theorem vp_inner_generic_real (j : FullMap N M) (e : FullMap M E)
    (k : FullMap N V) (h : FullMap V E)
    {w R F Q : N.Domain} {G r : E.Domain} {G0 : V.Domain}
    (align : ∀ a,h.map (k.map a)=e.map (j.map a))
    (Galign : h.map G0=G)
    (real : Baire_d J (j.map w) (j.map R))
    (perfect : ∀ t,N.mem t Q → VpPerfectTree (M:=N) R F t)
    (gsub : E.MemberSubset G (e.map (j.map Q)))
    (rf : E.IsSetFunctionFromTo JE r (e.map (j.map w)) (e.map (j.map w)))
    (read : ∀ n v,Rd_entry_d (e.map n) (e.map v) r ↔ M.mem n (j.map w) ∧
      ∃ t,E.mem (e.map t) G ∧ VpTreeVote (M:=M) (j.map R) (j.map F) t n v) :
    ∃ r0 : V.Domain,h.map r0=r := by
  have hrf : E.IsSetFunctionFromTo JE r (h.map (k.map w)) (h.map (k.map w)) :=
    (align w).symm ▸ rf
  have g0old t (tg : V.mem t G0) : ∃ t0,N.mem t0 Q ∧ k.map t0=t := by
    have ht : E.mem (h.map t) G := Galign ▸ h.mem.mpr tg
    obtain ⟨u,uq,eu⟩ := (e.full (j.map Q) _).mp (gsub _ ht)
    obtain ⟨t0,t0q,jt⟩ := (j.full Q u).mp uq
    exact ⟨t0,t0q,h.inj ((align t0).trans (congrArg e.map jt |>.trans eu))⟩
  have g0read t : V.mem (k.map t) G0 ↔ E.mem (e.map (j.map t)) G := by
    exact h.mem.symm.trans (align t ▸ Galign ▸ Iff.rfl)
  have vote t n v :
      VpTreeVote (M:=V) (k.map R) (k.map F) (k.map t) (k.map n) (k.map v) ↔
        VpTreeVote (M:=M) (j.map R) (j.map F) (j.map t) (j.map n) (j.map v) :=
    (vp_tree_vote_image W ZV k).symm.trans (vp_tree_vote_image W Z j)
  have narrow n v (nv : Rd_entry_d (h.map n) (h.map v) r) :
      V.mem n (k.map w) ∧ V.mem v (k.map w) :=
    ⟨h.mem.mp (hrf.input_mem_of_pairMember nv),h.mem.mp (hrf.output_mem_of_pairMember nv)⟩
  apply vp_capture_real_from_vote ZV ZE h hrf
  intro n v
  constructor
  · intro nv
    obtain ⟨nw,vw⟩ := narrow n v nv
    obtain ⟨n0,n0w,en⟩ := (k.full w n).mp nw
    obtain ⟨v0,v0w,ev⟩ := (k.full w v).mp vw
    subst n
    subst v
    have nv' : Rd_entry_d (e.map (j.map n0)) (e.map (j.map v0)) r := (align n0) ▸ (align v0) ▸ nv
    obtain ⟨_,t,tg,tv⟩ := (read _ _).mp nv'
    obtain ⟨t0,t0Q,et⟩ := (j.full Q t).mp (e.mem.mp (gsub _ tg))
    subst t
    exact ⟨nw,k.map t0,(g0read t0).mpr tg,(vote t0 n0 v0).mpr tv⟩
  · rintro ⟨nw,t,tg,tv⟩
    obtain ⟨t0,t0Q,et⟩ := g0old t tg
    subst t
    have perf := perfect t0 t0Q
    -- A local old branch exists, so the digit value cannot be a
    -- non-old/non-natural object in this candidate vote.
    obtain ⟨a,at'⟩ := perf.2.1
    obtain ⟨x,xr,_,_,xb,_,_,_,_⟩ := perf.2.2 a at'
    have xb' := (vp_branch_image_iff k).mp xb
    have xM : M.IsSetFunctionFromTo J (j.map x) (j.map w) (j.map w) :=
      (real.2 _).mp (j.mem.mpr xr)
    have xf := function_down Z W j xM
    have xV := image_function_l (hEN:=ZV.1) (hPN:=KP.exists_pair (ZF.modelsKP ZV)) k.map k.inj k.full xf
    have nv := tv (k.map x) (k.mem.mpr xr) xb'
    obtain ⟨n0,n0w,en⟩ := (k.full w n).mp nw
    obtain ⟨v0,v0w,ev⟩ := (k.full w v).mp (xV.output_mem_of_pairMember nv)
    subst n
    subst v
    have outer := (read (j.map n0) (j.map v0)).mpr
      ⟨j.mem.mpr n0w,j.map t0,(g0read t0).mp tg,(vote t0 n0 v0).mp tv⟩
    exact (align n0).symm ▸ (align v0).symm ▸ outer

#print axioms vp_inner_generic_real
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
