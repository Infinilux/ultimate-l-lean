import UltimateL_WoodinGHSlidingTruth
import UltimateL_WoodinGHSlidingRankAssign
import UltimateL_WoodinGHReadyDecodeTape
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}

theorem gh_step_tape_up (sub : M.MemberSubset D T)
    (h : GhStepTape Z D F H c) : GhStepTape Z T F H c := by
  rcases h with ⟨b,a,r,p⟩|miss
  · exact .inl ⟨b,a,r,gh_pair_cert_up Z sub p⟩
  · exact .inr miss

theorem gh_seq_tape_up (sub : M.MemberSubset D T)
    (h : GhSeqTape Z D w F c) : GhSeqTape Z T w F c := by
  obtain ⟨n,b,G,gd,nw,ord,seq,step,last,pair⟩ := h
  refine ⟨n,b,G,sub G gd,nw,ord,seq,?_,gh_step_tape_up Z sub last,gh_pair_cert_up Z sub pair⟩
  intro i ni y iy
  obtain ⟨V,v,act⟩ := step i ni y iy
  exact ⟨V,v,gh_step_tape_up Z sub act⟩

theorem gh_node_tape_up (sub : M.MemberSubset D T)
    (h : GhNodeTape Z D c z) : GhNodeTape Z T c z := by
  obtain ⟨k,p,i,j,t,cp,pp,pt,pz⟩ := h
  exact ⟨k,p,i,j,t,cp,pp,gh_pair_cert_up Z sub pt,gh_pair_cert_up Z sub pz⟩

theorem gh_syntax_tape_up (sub : M.MemberSubset D T)
    (h : GhSyntaxTape Z D w a z) : GhSyntaxTape Z T w a z := by
  obtain ⟨n,F,k,G,c,nd,fd,gd,form,rows,each,seq,pair⟩ := h
  refine ⟨n,F,k,G,c,sub n nd,sub F fd,sub G gd,form,rows,?_,
    gh_seq_tape_up Z sub seq,gh_pair_cert_up Z sub pair⟩
  intro r y ry
  obtain ⟨d,rr,tape⟩ := each r y ry
  exact ⟨d,rr,gh_node_tape_up Z sub tape⟩

section Raw
variable {N : Structure.{0}} {𝒞 : OrderedPairConvention}
  (I : 𝒞.Interpretation N) (hE : Extensional N)

set_option maxHeartbeats 2100000 in
set_predicate GhSlidingRawCodes / ghSlidingRawCodes_m (w α z t p q a s) in N using I,hE :=
  ⟪oc_pair_sat_l(α,z,t) ∧ oc_pair_sat_l(t,p,q) ∧ Sc_num_d(w,a,z) ∧ oc_seq_sat_l(w,s,p)⟫
end Raw

noncomputable def ghSlidingCodesVerify : Formula 1 9 :=
  ghSlide_m (ghSlidingRawCodes_m (𝒞 := kpair_convention_l)
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7))
    (.bound 8) (fun i => .bound i.castSucc)

theorem gh_sliding_codes_closed : ghSlidingCodesVerify.FreeClosed :=
  gh_slide_closed _ (ghSlidingRawCodes_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl)
    _ _ rfl (fun _ => rfl)

theorem gh_sliding_codes_delta : ghSlidingCodesVerify.IsDelta0 := gh_slide_delta ..

noncomputable def ghSlidingCodeQueries : Lr_family :=
  ghPureQueries ghSlidingCodesVerify gh_sliding_codes_closed

section Read
variable (tr : M.TransitiveSet D) (ne : Nonempty {v // M.mem v D}) (rd : Rd_closed_d D)
local_alias "N" => rt_model_l D ne
local_alias "DPair" => rt_pair_l tr ne Z.1 (gh_rud_pair Z rd)

include Z tr rd in
set_option maxHeartbeats 1700000 in
theorem gh_sliding_codes_read (w α z t p q a s : N.Domain)
    (ρ : Env M 9) (dd : ρ.bound 8 = D)
    (keys : ∀ i : Fin 8, ρ.bound i.castSucc = ([w,α,z,t,p,q,a,s].get i).val) :
    Formula.satisfies ρ ghSlidingCodesVerify ↔
      GhPairCert J D α.val z.val t.val ∧ GhPairCert J D t.val p.val q.val ∧
      GhSyntaxTape Z D w.val a.val z.val ∧ GhSeqTape Z D w.val s.val p.val := by
  let η : Env N 8 := ⟨fun i => [w,α,z,t,p,q,a,s].get i,fun _ => w⟩
  have raw := ghSlidingRawCodes_sat_l DPair (rt_model_ext_l Z.1 tr ne) η
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
  refine (gh_slide_sat tr ne _ (ghSlidingRawCodes_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl)
    η ρ (.bound 8) (fun i => .bound i.castSucc) dd keys).trans (raw.trans ?_)
  exact and_congr (gh_pair_cert_read Z tr ne rd α z t)
    (and_congr (gh_pair_cert_read Z tr ne rd t p q)
      (and_congr (gh_syntax_tape_read Z tr ne rd w a z) (gh_seq_tape_read Z tr ne rd w s p)))
end Read

#print axioms gh_sliding_codes_read
end UltimateL.Intro.RankMarker
