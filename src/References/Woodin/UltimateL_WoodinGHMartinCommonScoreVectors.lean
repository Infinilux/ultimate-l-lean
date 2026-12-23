import UltimateL_WoodinGHMartinCommonPayoffRank

/-! The actual norm vector in the homogeneity game. All coordinates
read ranks in the common payoff carrier, not in separate normalized
quotients. A stem can be extended to any real without changing its
selected coordinate. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal
open UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhMSCommonCoordinate / ghMSCommonCoordinate_m (w R I e N X F σ i a) in M using Z, Z.1 :=
  ⟪∃ u ∈ I, ∃ d ∈ w, ∃ s ∈ R, ∃ V, ∃ P ∈ X,
    rd_entry0_sat_l(u,i,e) ∧ Fn0_d(d,w,u) ∧ u ⊆ s ∧ rd_entry0_sat_l(d,V,N) ∧
    (∀ x b, rd_entry0_sat_l(x,b,P) ↔ x ∈ R ∧ GhMSValue(w,R,d,s,e,σ,V,x,b)) ∧ rd_entry0_sat_l(P,a,F)⟫

private set_predicate GhMSCommonVector / ghMSCommonVector_m (w R I e N X F σ h) in M using Z, Z.1 :=
  ⟪∀ i a, rd_entry0_sat_l(i,a,h) ↔ i ∈ w ∧ GhMSCommonCoordinate(w,R,I,e,N,X,F,σ,i,a)⟫

private theorem gh_ms_value_same_stem {w R d s t e σ V x a : M.Domain}
    (same : GhAgree (M := M) d s t) :
    GhMSValue Z w R d s e σ V x a ↔ GhMSValue Z w R d t e σ V x a := by
  constructor
  · rintro ⟨p,pr,y,yr,px,eval,ya⟩
    exact ⟨p,pr,y,yr,(gh_ms_paste_same_stem Z same).mp px,eval,ya⟩
  · rintro ⟨p,pr,y,yr,px,eval,ya⟩
    exact ⟨p,pr,y,yr,(gh_ms_paste_same_stem Z same).mpr px,eval,ya⟩

/- Form an actual vector in η^ω for every good strategy code. The
ordinal η comes from `gh_ms_common_payoff_rank`; only the common
lookup map, not a family of private ranks, is used. -/
set_option maxHeartbeats 2100000 in
theorem gh_ms_common_score_vectors {w R I e N U X G δ η F B S : M.Domain}
    (real : Baire_d J w R) (idx : Fseq_space_d J w w I) (enum : M.IsSetBijectionFromTo J e I w)
    (source : M.IsSetFunctionFromTo J N w S)
    (chart : GhMSCommonPayoffChart Z w R e B N δ U X G) (rank : M.IsSetFunctionFromTo J F X η) :
    ∃ W Y, M.IsFunctionSpace J W w η ∧ Fn0_d B W Y ∧
      ∀ σ h i a, Rd_entry_d σ h Y → (Rd_entry_d i a h ↔ M.mem i w ∧ GhMSCommonCoordinate Z w R I e N X F σ i a) := by
  have hw := real.1
  obtain ⟨z,_,zw⟩ := hw.1.1
  obtain ⟨W,space⟩ := ZF.exists_functionSpace Z J w η
  have total σ (σB : M.mem σ B) i (iw : M.mem i w) : ∃ a, M.mem a η ∧ GhMSCommonCoordinate Z w R I e N X F σ i a := by
    obtain ⟨u,uI,ui⟩ := enum.2 i iw
    obtain ⟨d,dw,uf⟩ := (idx u).mp uI
    obtain ⟨s,sf,cut,_⟩ := ds_extend_l J Z hw dw uf zw
    have sr := (real.2 s).mpr sf
    obtain ⟨V,_,dV⟩ := source.2.2 d dw
    obtain ⟨P,px,pread⟩ := chart.actual d d s σ V dw dw sr σB dV
    obtain ⟨a,aη,pa⟩ := rank.2.2 P px
    exact ⟨a,aη,u,uI,d,dw,s,sr,V,P,px,ui,fn0_of_function_l K uf,
      (ds_restrict_iff_l J uf sf.1).mp cut,dV,pread,pa⟩
  have unique {σ i a b} (left : GhMSCommonCoordinate Z w R I e N X F σ i a)
      (right : GhMSCommonCoordinate Z w R I e N X F σ i b) : a = b := by
    obtain ⟨u,_,d,dw,s,sr,V,P,px,ui,uf,us,dV,pr,pa⟩ := left
    obtain ⟨u',_,d',_,s',s'r,V',P',p'x,u'i,u'f,u's',d'V',pr',p'b⟩ := right
    obtain rfl := enum.1.2 _ _ _ ui u'i
    obtain rfl := uf.domain_eq_l Z.1 u'f
    obtain rfl := source.1.2 _ _ _ dV d'V'
    have uf' := fn0_function_l K uf
    have leftCut := (ds_restrict_iff_l J uf' ((real.2 s).mp sr).1).mpr us
    have rightCut := (ds_restrict_iff_l J uf' ((real.2 s').mp s'r).1).mpr u's'
    have same : GhAgree (M := M) d s s' := fun k kd v =>
      ((leftCut.2 k v).trans (and_iff_right kd)).symm.trans ((rightCut.2 k v).trans (and_iff_right kd))
    obtain rfl : P=P' := (chart.values P px).1.1.eq_of_pairMember_iff Z.1 (chart.values P' p'x).1.1
      (fun x t => (pr x t).trans ((and_congr_right (fun _ => gh_ms_value_same_stem Z same)).trans (pr' x t).symm))
    exact rank.1.2 _ _ _ pa p'b
  obtainₛ Y,yf,read := ⟪σ ∈ B ↦ h ∈ W | h ∈ W ∧ GhMSCommonVector(w,R,I,e,N,X,F,σ,h)⟫ using J
  case total =>
    intro σ σB
    obtainₛ (point) h,hf,hr := ⟪i ∈ w ↦ a ∈ η | GhMSCommonCoordinate(w,R,I,e,N,X,F,σ,i,a)⟫ using J
    case value =>
      intro i iw
      obtain ⟨a,aη,c⟩ := total σ σB i iw
      exact ⟨a,aη,c,fun _ q => unique c q⟩
    exact ⟨h,(space h).mpr hf,hr⟩
  case unique =>
    rintro σ _ h h' ⟨hW,r⟩ ⟨h'W,r'⟩
    exact ((space h).mp hW).1.1.eq_of_pairMember_iff Z.1 ((space h').mp h'W).1.1
      (fun i a => (r i a).trans (r' i a).symm)
  exact ⟨W,Y,space,fn0_of_function_l K yf,fun σ h i a σh => ((read σ h).mp σh).2.2 i a⟩

#print axioms gh_ms_common_score_vectors
end UltimateL.Intro.RankMarker
