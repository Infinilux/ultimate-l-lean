import UltimateL_WoodinIssue30PrescribedSplice
/-!
# On a successor cut the checked interval can be replaced by a whole collapse
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
namespace SmallStep
open OrdinaryTailProof
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Symmetric

variable {w α κ β Ω A P R K Q S B V X T U Y : M.Domain}
    (hw : M.IsOmega w) (card : M.IsUncountableCardinal I w κ)
    (ob : M.IsOrdinal β) (succ : M.SuccessorOf β κ) (ak : M.MemberSubset α κ)
    (base : Levy Z w α A P R) (high : Levy Z w β K Q S)
variable {N : Structure.{0}} (W : N.Models ZF) (j : FullMap M N)
local_alias "J" => ZF.modelsKP W

include hw card ob succ ak base high in
set_option maxHeartbeats 1250000 in
theorem exchange (tail : OrdinaryTail (M:=M) A Q B V)
    {t : N.Domain → Prop} (gt : Generic_d N (j.map B) (j.map V) (j.map B) t) :
    ∃ G, Generic_d N (j.map Q) (j.map S) (j.map Q) G ∧
      Miso_over_d (extension_l N W (j.map B) (j.map V) (j.map B) t)
        (extension_l N W (j.map Q) (j.map S) (j.map Q) G)
        (Gval_d N (j.map B) (j.map V) (j.map B) t)
        (Gval_d N (j.map Q) (j.map S) (j.map Q) G) := by
  obtain ⟨D,O,sp,seq,law⟩ := fseq_collapse_order_l Z hw κ
  obtain ⟨F,df⟩ := prefix_dense C hw card ob succ high sp seq law
  obtain ⟨L,H,I₀,mid⟩ := levy_exists Z w κ
  obtain ⟨A₀,V₀,one⟩ := ordinary_tail_exists C A H
  obtain ⟨A₁,V₁,two⟩ := ordinary_tail_exists C L Q
  obtain ⟨U,du⟩ := ordinary_whole_tail_dense C base mid high one two tail hw ob card succ ak sp seq law
  have df' := checked_graph (C:=C) W j df law (order_image Z W j law)
  have du' := checked_graph (C:=C) W j du law (order_image Z W j law)
  have seq' := image_cond_order_l k W.1 j.map j.inj j.full seq
  have ot := image_cond_order_l k W.1 j.map j.inj j.full (tail.poset C)
  have reg := du'.regular_l ot
  obtain ⟨b,hb⟩ := gt.inhabited
  have pull := reg_generic_l seq' ot W reg gt
    (reg.dense_hit_l W ot gt hb (fun x hx => du'.dense x hx.1 hx.2.1))
  have iso := du'.ground_l W seq' ot gt
  have lev := levy_image Z W j hw high
  obtain ⟨a,ha,top⟩ := Levy.top W (image_omega_kp_l j.map j.inj j.full Z J hw) lev
  obtain ⟨gg,ge⟩ := df'.push_extension_l W seq' (Levy.poset W lev) ha top pull
  exact ⟨_,gg,iso.symm_l.trans_l ge⟩


variable {f H : M.Domain → Prop}
    (gen : Generic_d M P R P f) (gen' : Generic_d M Q S Q H)
local_alias "F" => extension_l M Z P R P f
local_alias "zF" => preserves_zf_l (Levy.poset Z base) Z gen
include hw card ob succ ak base high gen' in
theorem new_front (h : FullMap M F) (checks : ∀ a, Gval_d M P R P f a (h.map a))
    (oa : M.IsOrdinal α) (front : f = cut P H) :
    ∃ G, Generic_d F (h.map Q) (h.map S) (h.map Q) G ∧
      SameExtension Z zF (unitMap M) h Q S H G := by
  subst f
  have ab : M.MemberSubset α β := fun x hx => (succ x).mpr (.inl (ak _ hx))
  obtain ⟨B',V',tail,t,gt,iso,_⟩ :=
    split_checked_tail C base high gen' gen h checks hw oa ab
  obtain ⟨g,gg,move⟩ := exchange C hw card ob succ ak base high
    (preserves_zf_l (Levy.poset Z base) Z gen) h tail gt
  exact ⟨g,gg,iso.trans_l (move.comp_l h.map)⟩

#print axioms exchange
#print axioms new_front
end SmallStep
end UltimateL.Intro.WeakCollapse.Steel66
