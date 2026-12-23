import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNaturalCode
import UltimateL_WoodinGHClubValues

/-! Internal finite words and their natural-number coding certificates in a
transitive rudimentarily closed sublevel, including all nonstandard lengths. -/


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

variable {R U V D E P G H f g : M.Domain}

include Z in
theorem gh_club_words (hw : M.IsOmega w) (lim : M.IsLimitOrdinal b)
    (tr : M.TransitiveSet S) (lev : Ja_d (M:=M) S b C)
    (wc : M.mem w C) (bc : M.mem B C) (rb : Rd_closed_d B) (wb : M.MemberSubset w B) :
    ∃ T, M.mem T C ∧ Fseq_space_d J w w T := by
  let ψ : Delta0UnarySchema 1 := {
    code := closedₛ Formula.existsMem (.bound 1) (fn0_m .newest (.bound 2) (.bound 1))
    delta0 := deltaₛ .existsMem _ (fn0_delta_l ..) }
  obtain ⟨T,tc,cut⟩ := plain_jensen_limit_separation Z lim tr lev bc ψ (ja_env_l w) (fun _ => wc)
  refine ⟨T,tc,fun t => ?_⟩
  have read : ψ.toUnarySchema.denote (ja_env_l w) t ↔ ∃ n, M.mem n w ∧ Fn0_d n w t := by
    simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,fn0_sat_l Z.1]
    rfl
  rw [cut,read]
  constructor
  · rintro ⟨_,n,nw,fn⟩
    exact ⟨n,nw,fn0_function_l K fn⟩
  · rintro ⟨n,nw,fn⟩
    exact ⟨rd_finite_seq_mem_l Z hw rb (wb n nw) nw (fn.mono_target_l J wb),
      n,nw,fn0_of_function_l K fn⟩

include Z in
theorem gh_club_product (rc : Rd_closed_d C) (xc : M.mem X C) (yc : M.mem Y C) :
    ∃ V, M.mem V C ∧ M.IsCartesianProduct J V X Y := by
  obtain ⟨V,vc,read⟩ := rc.exists_l K .prod xc yc xc
  exact ⟨V,vc,fun p => (read p).trans
    ⟨fun ⟨x,y,hx,hy,h⟩ => ⟨x,hx,y,hy,h⟩,fun ⟨x,hx,y,hy,h⟩ => ⟨x,y,hx,hy,h⟩⟩⟩

include Z in
theorem gh_club_word_witness {s n c : M.Domain} (hw : M.IsOmega w)
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (wb : M.MemberSubset w B)
    (nw : M.mem n w) (fn : M.IsSetFunctionFromTo J s n w) (code : Oc_seq_d J w s c) :
    ∃ t, M.mem t B ∧ ∃ X, M.mem X B ∧ ∃ η, M.mem η B ∧
      ∃ P, M.mem P B ∧ ∃ H, M.mem H B ∧ Oc_nat_seq_d t X η P H s c := by
  obtain ⟨t,X,η,P,H,tw,cert⟩ := code.finite_certificate_l Z hw fn nw
  obtain ⟨xb,eb,pb⟩ := rd_nat_square_mem_l Z hw tb rb wb tw cert.2.1
  have hb : M.mem H B := by
    obtain ⟨_,_,m,mt,_,_,hg,_⟩ := cert.2.2
    exact rd_finite_seq_mem_l Z hw rb (wb t tw) (hw.transitive K t tw m mt)
      ((fn0_function_l K hg).mono_target_l J (fun y yt => wb y (hw.transitive K t tw y yt)))
  exact ⟨t,wb t tw,X,xb,η,eb,P,pb,H,hb,cert⟩

#print axioms gh_club_words
#print axioms gh_club_product
#print axioms gh_club_word_witness
end UltimateL.Intro.RankMarker
