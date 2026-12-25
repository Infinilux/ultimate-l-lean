import UltimateL_WoodinKWPowerStep
import UltimateL_WoodinTailDensity
import UltimateL_WoodinTailJoin

/-! The arbitrary collapse order returned by the quotient theorem
need only have the correct ordering *on its actual carrier*. Push its
given generic onto the full ordinary interval [α,κ] in the checked
ground, retaining the isomorphism on every parameter of the prefix. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 790000
open LargeCardinal Pmax

open UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open UltimateL.Sealing.Levy UltimateL.Sealing.Levy.CheckedRows

theorem gh_kw_source_congr {D S T P R F : M.Domain}
    (d : Dmap_d D S D P R P F) (same : ∀ a b,M.mem a D → M.mem b D →
      (Entry_d M a b S ↔ Entry_d M a b T)) : Dmap_d D T D P R P F := by
  refine ⟨d.total,d.domain,d.functional,?_,?_,d.dense⟩
  · intro p q x y px qy pq
    exact d.mono p q x y px qy
      ((same p q (d.domain p x px).1.1 (d.domain q y qy).1.1).mpr pq)
  · intro p q x y px qy cmp
    obtain ⟨s,h,le⟩ := d.compat p q x y px qy cmp
    exact ⟨s,⟨h.1,h.2.1,(same s p h.1 (d.domain p x px).1.1).mp h.2.2⟩,
      (same s q h.1 (d.domain q y qy).1.1).mp le⟩

variable {N : Structure.{0}} (C : N.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable (e : FullMap N M)
include C

theorem gh_kw_tail_push {v α κ β Ka Pa Ua Kb Pb Ub : N.Domain}
    (base : Levy W v α Ka Pa Ua) (high : Levy W v β Kb Pb Ub)
    (hw : N.IsOmega v) (ob : N.IsOrdinal β) (card : N.IsUncountableCardinal I v κ)
    (succ : N.SuccessorOf β κ) (ak : N.MemberSubset α κ)
    {D O : M.Domain} {G : M.Domain → Prop} (sp : Fseq_space_d J (e.map v) (e.map κ) D)
    (rd : ∀ q r, Entry_d M q r O ↔ M.mem q D ∧ M.mem r D ∧ M.MemberSubset r q)
    (ord : Cond_order_d M D O D) (g : Generic_d M D O D G) :
    ∃ B S, OrdinaryTail Ka Pb B S ∧
      ∃ H, Generic_d M (e.map B) (e.map S) (e.map B) H ∧
        Miso_over_d (extension_l M Z D O D G)
          (extension_l M Z (e.map B) (e.map S) (e.map B) H) (Gval_d M D O D G)
          (Gval_d M (e.map B) (e.map S) (e.map B) H) := by
  obtain ⟨K₀,P,U,middle⟩ := levy_exists W v κ
  obtain ⟨Bm,Sm,mid⟩ := ordinary_tail_exists C Ka P
  obtain ⟨Br,Sr,row⟩ := ordinary_tail_exists C K₀ Pb
  obtain ⟨B,S,full⟩ := ordinary_tail_exists C Ka Pb
  obtain ⟨A,T,space,seq,order⟩ := fseq_collapse_order_l W hw κ
  have hwN := image_omega_kp_l e.map e.inj e.full W K hw
  have fs := image_fseq_l W Z e.map e.inj e.full hw hwN space
  obtain rfl : D = e.map A := Z.1.eq_of_same_members _ _ fun q => (sp q).trans (fs q).symm
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have same q r (hq : M.mem q (e.map A)) (hr : M.mem r (e.map A)) :
      Entry_d M q r (e.map T) ↔ Entry_d M q r O := by
    obtain ⟨q,qA,rfl⟩ := (e.full A q).mp hq
    obtain ⟨r,rA,rfl⟩ := (e.full A r).mp hr
    exact (entry q r T).symm.trans ((order q r).trans
      ⟨fun h => (rd _ _).mpr ⟨hq,hr,(image_subset_iff_l e.map e.inj e.full).mpr h.2.2⟩,
      fun h => ⟨qA,rA,(image_subset_iff_l e.map e.inj e.full).mp ((rd _ _).mp h).2.2⟩⟩)
  obtain ⟨F,d⟩ := ordinary_whole_tail_dense C base middle high mid row full hw ob card succ ak space seq order
  have dense := gh_kw_source_congr (checked_dense C Z e d) same
  have tailOrder := image_cond_order_l (ZF.modelsKP W) Z.1 e.map e.inj e.full (full.poset C)
  obtain ⟨t,ht,top⟩ := middle_top C hw high full
  have topN q (hq : M.mem q (e.map B)) : Entry_d M q (e.map t) (e.map S) := by
    obtain ⟨q,hq₀,rfl⟩ := (e.full B q).mp hq
    exact (entry q t S).mp (top q hq₀)
  obtain ⟨gW,iso⟩ := dense.push_extension_l Z ord tailOrder (e.mem.mpr ht) topN g
  exact ⟨B,S,full,_,gW,iso⟩

#print axioms gh_kw_tail_push
end UltimateL.Intro.RankMarker
