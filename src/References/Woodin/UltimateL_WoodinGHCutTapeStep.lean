import YesMetaZFC.SetTheory.Ord.Code.Enumeration
import UltimateL_WoodinGHCutPair
import UltimateL_WoodinGHReadyDecodeTape

/-! Recover every ordinal-pair certificate used by the original decoder,
including the inner pair at each syntax node. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable {U : M.Domain} (hw : M.IsOmega w) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (tr : M.TransitiveSet S)
    (ju : Ja_d (M:=M) S κ U)

open Pmax
variable {G H i j t v n r s x e p q z : M.Domain}

include reg in
theorem gh_cut_sub_ordinal (ak : M.mem a κ) (ob : M.IsOrdinal b)
    (ba : M.MemberSubset b a) : M.mem b κ := by
  rcases KP.ordinal_trichotomy_l K ob (reg.isCardinal.1.mem ak) with e|h|h
  · exact e.symm ▸ ak
  · exact reg.isCardinal.1.transitive a ak b h
  exact (KP.mem_irrefl_d K a (ba a h)).elim

include hw wk reg tr ju in
theorem gh_cut_keep_pair (pk : M.mem p κ) (h : GhPairCert J Y a b p) :
    M.mem a κ ∧ M.mem b κ ∧ GhPairCert J U a b p := by
  have ambient := gh_pair_cert_ambient Z h
  obtain ⟨oa,ob,_⟩ := oc_pair_types_l J Z ambient
  obtain ⟨ap,bp⟩ := oc_pair_coord_l Z ambient
  have ak := gh_cut_sub_ordinal Z reg pk oa ap
  have bk := gh_cut_sub_ordinal Z reg pk ob bp
  exact ⟨ak,bk,(gh_cut_pair Z hw wk reg tr ju ak bk ambient).2⟩

include hw wk reg tr ju in
theorem gh_cut_keep_nested (pk : M.mem p κ) : GhPairBelow J Y U p := by
  intro a b h
  obtain ⟨_,bk,low⟩ := gh_cut_keep_pair Z hw wk reg tr ju pk h
  exact ⟨low,fun _ _ h' => (gh_cut_keep_pair Z hw wk reg tr ju bk h').2.2⟩

include hw wk reg tr ju in
theorem gh_cut_step (inputs : ∀ i v, Rd_entry_d i v F → M.mem v κ)
    (old : ∀ i v, Rd_entry_d i v G → M.mem v κ)
    (step : GhStepTape Z Y F G z) : M.mem z κ ∧ GhStepTape Z U F G z := by
  rcases step with ⟨b,a,read,pair⟩|⟨miss,zero⟩
  · have keep := read
    obtain ⟨_,i,_,_,_,ib,ia,_⟩ := keep
    obtain ⟨zk,h⟩ := gh_cut_pair Z hw wk reg tr ju (old i b ib)
      (inputs i a ia) (gh_pair_cert_ambient Z pair)
    exact ⟨zk,.inl ⟨b,a,read,h⟩⟩
  obtain ⟨l,empty,lw⟩ := hw.1.1
  have eq := Z.1.eq_of_same_members l z (fun i => iff_of_false (empty i) (zero i))
  exact ⟨reg.isCardinal.1.transitive w wk _ (eq ▸ lw),.inr ⟨miss,zero⟩⟩

#print axioms gh_cut_sub_ordinal
#print axioms gh_cut_keep_pair
#print axioms gh_cut_keep_nested
#print axioms gh_cut_step
end UltimateL.Intro.RankMarker
