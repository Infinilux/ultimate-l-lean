import UltimateL_WoodinGHNormStageTagSupport
import UltimateL_WoodinGHNormFamilyStageBound

/-! The same ordinal tag denotes exactly the same family throughout
all actual reals at one strictly earlier, positive native Jensen stage
over the identical seed. Only one positive cell is needed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
set_option maxHeartbeats 3400000

include Z in
theorem gh_norm_same_tag_earlier_stage {S β U w R t : M.Domain} (lim : M.IsLimitOrdinal β)
    (ss : M.TransitiveSet S) (ju : Ja_d S β U) (hw : M.IsOmega w)
    (wu : M.mem w U) (tu : M.mem t U) (rS : M.mem R S)
    (pos : ∃ r z, M.mem r R ∧ M.mem z R ∧ St_d U ghNormODRealRead_m (fun i=>[z,r,t].get i)) :
    ∃ α V F, M.mem α β ∧ Ja_d S α V ∧ M.mem t V ∧ M.mem F V ∧ GhFixedHit (M:=M) V t F ∧
      M.mem R V ∧ Rd_closed_d V ∧ ∀ r z, M.mem r R → M.mem z R →
        (St_d V ghNormODRealRead_m (fun i=>[z,r,t].get i) ↔ St_d U ghNormODRealRead_m (fun i=>[z,r,t].get i)) := by
  have ru := ja_seed_l S P₀ ju.2 R rS
  have tr := ja_transitive_l S P₀ ss ju.2
  obtain ⟨r,z,rr,zr,hit⟩ := pos
  obtain ⟨F,b,L,bb,jl,_,tl,fl,_,carry⟩ := gh_norm_stage_tag_support Z lim ss ju hw wu tu
    (tr R ru r rr) (tr R ru z zr) hit
  obtain ⟨a,succ⟩ := KP.exists_successor K b
  have aβ := Pmax.Prep.succ_mem_limit_l Z lim bb succ
  obtain ⟨V,jv⟩ := ja_value_exists_l S P₀ a
  have ord := lim.1.mem aβ
  have lv := ja_mono_l S P₀ (fun u hu => (succ u).mpr (Or.inl hu)) jl.2 jv
  have vu := ja_mono_l S P₀ (lim.1.transitive a aβ) jv ju.2
  have vt := ja_transitive_l S P₀ ss jv
  have rud := (jh_step_spec_l P₀ (ja_successor_l S P₀ jl.1 succ jl.2 jv)).1
  obtain ⟨fixed,read⟩ := carry V lv vu vt rud
  have rV := ja_seed_l S P₀ jv R rS
  exact ⟨a,V,F,aβ,⟨ord,jv⟩,lv t tl,lv F fl,fixed,rV,rud,fun i k ir kr => read i k (vt R rV i ir) (vt R rV k kr)⟩

theorem gh_packed_family_earlier_same_tag {b : Basis M} {R x f g H B P S β U t D : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (ad : AD_d J)
    (xr : M.mem x R) (pack : GhPackedRead R x f g D ghNormFinalValid ghNormFinalEval)
    (sel : GhNormCanonicalFrame Z (b:=b) R
      (GhNormActualRaw Z (ghNormExternalEval ghNormActualWindowRead) b.w R b.T x f g)
      H B P S β U t) (lim : M.IsLimitOrdinal β) (ne : ∃ c, M.mem c D) :
    ∃ α V F, M.mem α β ∧ Ja_d S α V ∧ M.mem t V ∧ M.mem F V ∧ GhFixedHit (M:=M) V t F ∧
      M.mem R V ∧ Rd_closed_d V ∧ ∀ r z c, M.mem r R → M.mem z R → GhCodePair b.w f g r z c →
        (M.mem c D ↔ St_d V ghNormODRealRead_m (fun i => [z,r,t].get i)) := by
  let ev := ghNormExternalEval ghNormActualWindowRead
  have selected : GhNormSelected Z (b:=b) R x f g H := ⟨B,P,S,β,U,t,sel⟩
  obtain ⟨A,Q,O,C,lanes,vc⟩ := gh_norm_final_valid_exists Z bs dc idx ad xr selected
  have val := pack.2 C vc
  have ss := sel.genuine.seed
  have rS : M.mem R S := by
    obtain ⟨p,pv,ts,ps,_⟩ := ss
    exact ts p ps R ((pv R).mpr (.inr rfl))
  have level := sel.genuine.level
  have ru := ja_seed_l S P₀ level.2 R rS
  have tr := ja_transitive_l S P₀ ss.transitive level.2
  have rud := plain_jensen_limit_rud Z lim level
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z bs.reals rud ru
  have old r z c (rr : M.mem r R) (zr : M.mem z R) (cp : GhCodePair b.w f g r z c) :
      M.mem c D ↔ St_d U ghNormODRealRead_m (fun i=>[z,r,t].get i) := by
    have cr := (bs.reals.2 c).mpr (fn0_function_l K cp.1)
    exact (val c).trans ((and_iff_right cr).trans
      ((gh_norm_packed_eval_exact Z bs.reals idx xr cr lanes ev).trans
      (gh_norm_selected_stage_read Z bs idx xr sel rr zr cp)))
  obtain ⟨c,cd⟩ := ne
  obtain ⟨r,rr,z,zr,cp⟩ := gh_ready_pair_onto Z bs.reals idx ((val c).mp cd).1
  obtain ⟨a,V,F,aβ,ja,tv,fv,fixed,rv,closed,all⟩ := gh_norm_same_tag_earlier_stage Z lim ss.transitive
    level bs.reals.1 wu sel.genuine.tagInLevel rS ⟨r,z,rr,zr,(old r z c rr zr cp).mp cd⟩
  exact ⟨a,V,F,aβ,ja,tv,fv,fixed,rv,closed,fun i j u ir jr p => (old i j u ir jr p).trans (all i j ir jr).symm⟩

#print axioms gh_norm_same_tag_earlier_stage
#print axioms gh_packed_family_earlier_same_tag
end UltimateL.Intro.RankMarker
