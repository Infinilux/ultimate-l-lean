import UltimateL_WoodinGHClubRecursion

/-! One simultaneous rudimentary expansion for arbitrary seeds. Bounded
separation uses an enclosing closed layer, so the input need not be transitive. -/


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

include Z in
theorem gh_club_rd_step (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
    (bc : M.mem B C) (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (xb : M.mem X B) :
    ∃ Y, M.mem Y C ∧ M.MemberSubset Y B ∧ Rd_step_d X Y := by
  let ψ : Delta0UnarySchema 1 := {
    code := closedₛ .disj (.mem .newest (.bound 1)) (rd_value_m (.bound 1) .newest)
    delta0 := deltaₛ .disj (.mem _ _) (rd_value_delta_l ..) }
  obtain ⟨Y,yc,f⟩ := rd_bounded_filter_l K rc tc bc tb ψ (ja_env_l X) (fun _ =>
    ⟨tc B bc X xb,tb X xb⟩)
  refine ⟨Y,yc,fun y h => ((f y).mp h).1,fun t => ?_⟩
  have read : ψ.toUnarySchema.denote (ja_env_l X) t ↔ M.mem t X ∨ Rd_value_d X t := by
    simp only [ψ,schema_eval,Formula.satisfies_disj_iff,Formula.satisfies_mem_iff,rd_value_sat_l K]
    rfl
  rw [f,read]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rcases h with hx | ⟨k,u,v,z,ux,vx,zx,out⟩
  · exact tb X xb t hx
  exact rb k u v z (tb X xb u ux) (tb X xb v vx) (tb X xb z zx) t out

include Z in
theorem gh_club_rd_operation (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
    (bc : M.mem B C) (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (xb : M.mem X B) (fb : M.mem F B) :
    ∃ Y, Si_cert_d C rd_iter_op_s (ja_env_l X) F Y := by
  obtain ⟨R,rb',hr⟩ := rb.exists_l K .range fb fb fb
  obtain ⟨V,vb,hv⟩ := rb.exists_l K .union rb' rb' rb'
  obtain ⟨H,hb,hh⟩ := rb.union_l K xb vb
  obtain ⟨Y,yc,sub,hy⟩ := gh_club_rd_step Z tc rc bc tb rb hb
  obtain ⟨W,wc,tw,bw,yw⟩ := rd_bounded_enclosed_l K rc bc tb yc sub
  refine ⟨Y,W,wc,tw,yw,?_⟩
  simp only [schema_read,rd_iter_op_s,Formula.satisfies_existsMem_iff,
    Formula.satisfies_conj_iff,rd_graph_sat_l K,join0_sat_l,rd_step_sat_l K]
  exact ⟨R,bw R rb',V,bw V vb,H,bw H hb,hr,hv,hh,hy⟩

variable (hw : M.IsOmega w) (wk : M.mem w κ) (reg : M.IsRegularCardinal J κ)
    (tr : M.TransitiveSet S)

include hw wk reg tr in
theorem gh_club_rd_spreads : GhClubSpreads rd_iter_op_s S κ := by
  intro b bk B jb
  obtain ⟨d,dk,bd,_,D,jd,td,rd,_⟩ := gh_club_larger Z hw wk reg tr bk bk
  obtain ⟨e,ek,de,_,E,je,te,re,_⟩ := gh_club_larger Z hw wk reg tr dk dk
  have sub := ja_mono_l S P₀ ((reg.isCardinal.1.mem dk).transitive b bd) jb jd
  exact ⟨e,ek,E,je,fun X xb F fb =>
    gh_club_rd_operation Z te re (ja_mem_l S P₀ de jd je) td rd (sub X xb) (sub F fb)⟩

#print axioms gh_club_rd_step
#print axioms gh_club_rd_operation
#print axioms gh_club_rd_spreads
end UltimateL.Intro.RankMarker
