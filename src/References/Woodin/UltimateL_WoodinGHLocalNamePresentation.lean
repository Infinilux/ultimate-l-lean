import UltimateL_WoodinGHLocalNameCover

/-! A truthful bounded finite-name presentation of the whole native
lower Jensen level. Existence is conditional on the taller level's
actual readiness certificate and the seed chart it already contains. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_local_named_jensen {w f g R S C γ FS β X : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β X)
    (sX : M.mem S X) (ready : GhReadyAt (M:=M) S X sX)
    (rX : M.mem R X) (cX : M.mem C X) (γX : M.mem γ X) (pos : ∃ v, M.mem v γ)
    (lev : Ja_d S γ C) (fsX : M.mem FS X) (fs : M.IsSetFunctionFromTo J FS R S)
    (onto : M.IsSetSurjectiveOnto J FS R S) :
    ∃ P L Chart, M.mem P X ∧ Fseq_space_d J w γ P ∧
      M.mem L X ∧ M.IsSetCodedWellOrder J L P ∧
      (∀ a b, Rd_entry_d a b L ↔ M.mem a P ∧ M.mem b P ∧ GhMSLengthLex w γ a b) ∧
      M.mem Chart X ∧
      (∀ z, M.mem z C → ∃ p, M.mem p P ∧ ∃ r, M.mem r R ∧ GhLocalNameVal Chart p r z) ∧
      (∀ p r z z', GhLocalNameVal Chart p r z → GhLocalNameVal Chart p r z' → z = z') ∧
      ∀ p r z, GhLocalNameVal Chart p r z → M.mem p P ∧ M.mem r R ∧ M.mem z C := by
  obtain ⟨D,G,_,gX,cl,gens,levelRead⟩ := gh_local_flat_generators Z lim trS up sX ready γX pos lev
  obtain ⟨P,A,Chart,pX,words,_,space,cx,read⟩ := gh_local_name_chart Z lim trS up real idx rX cX γX fsX gX
  obtain ⟨_,_,wx,_⟩ := gh_rud_closed_real_core Z real (plain_jensen_limit_rud Z lim up) rX
  obtain ⟨L,lx,well,lr⟩ := gh_local_name_order Z lim trS up real.1 wx γX lev.1 pX words
  have single i a b (ha : Rd_entry_d i a G) (hb : Rd_entry_d i b G) : a = b :=
    ja_value_unique_l S (ZF.models_kpi_l Z) ((levelRead i a).mp ha).2 ((levelRead i b).mp hb).2
  refine ⟨P,L,Chart,pX,words,lx,well,lr,cx,?_,?_,?_⟩
  · intro z zc
    obtain ⟨p,pp,r,rr,good⟩ := gh_ln_cover Z real idx space words pos cl gens onto zc
    exact ⟨p,pp,r,rr,(read p r z).mpr ⟨pp,rr,good⟩⟩
  · intro p r a b ha hb
    exact gh_ln_read_unique Z real idx fs.1.2 single ((read p r a).mp ha).2.2 ((read p r b).mp hb).2.2
  · intro p r z h
    obtain ⟨pp,rr,good⟩ := (read p r z).mp h
    exact ⟨pp,rr,gh_ln_read_bound good⟩

#print axioms gh_local_named_jensen
end UltimateL.Intro.RankMarker
