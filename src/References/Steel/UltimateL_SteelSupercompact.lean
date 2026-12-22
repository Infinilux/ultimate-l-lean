import UltimateL_SteelSpaces
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u v t

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => pairs C

/-- At a supercompact cardinal, testing only spaces and maps in Vδ
already decides UB. The certificate is allowed to live anywhere.
No external well-foundedness of the model or its ultrapower is needed. -/
theorem ub_of_supercompact_tests {δ V w R A : M.Domain}
    (sc : SupercompactAt I δ) (vr : V_d I δ V)
    (lw : M.mem w V) (lr : M.mem R V) (la : M.mem A V)
    (test : RankUB (M := M) w R A V) :
    UniversalBaire (M := M) w R A := by
  intro X T f top cont
  obtainₛ p,hp := ⟪{X,T}⟫
  obtainₛ q,hq := ⟪{f,p}⟫
  obtain ⟨β,B,rB,qb⟩ := ZF.v_cover_l I Z q
  have tb := v_transitive_l I rB
  have pb := tb _ qb _ ((hq p).mpr (Or.inr rfl))
  have xb := tb _ pb _ ((hp X).mpr (Or.inl rfl))
  have ob := tb _ pb _ ((hp T).mpr (Or.inr rfl))
  have fb := tb _ qb _ ((hq f).mpr (Or.inl rfl))
  obtainₛ u,hu := ⟪{β,B}⟫
  obtainₛ z,hz := ⟪{V,u}⟫
  obtain ⟨θ,H,rH,lim,zh,_⟩ := ZF.lr_reflect_l I Z (openFamily_m (.bound 0) (.bound 0) :
    Formula 1 1) (openFamily_m_freeClosed _ _ rfl rfl) z
  have tr := v_transitive_l I rH
  have vh := tr _ zh _ ((hz V).mpr (Or.inl rfl))
  have uh := tr _ zh _ ((hz u).mpr (Or.inr rfl))
  have bh := tr _ uh _ ((hu β).mpr (Or.inl rfl))
  have bh' := tr _ uh _ ((hu B).mpr (Or.inr rfl))
  obtain ⟨N,CN,j,s,h⟩ := CaptureModel.supercompact_seed C sc H
  let ZN := ZFC.models_zf_l CN
  obtain ⟨W,π,σ,c,d⟩ := h.cut tr
  have el : Elementary j := fun φ cl ρ => (h.el φ cl ρ (image_env_l j ρ) (fun _ => rfl)).symm
  have tests := rankUB_elementary Z.1 ZN.1 el test
  have cb := d.rank Z ZN rH lim bh bh' rB
  have below := d.bound h sc rH bh (v_ordinal_l I rB)
  have cv := ZF.v_mem_l (pairs CN) ZN cb (CaptureModel.Elementary.rank h.el (ZF.modelsKP Z) (ZF.modelsKP ZN) vr) below
  have low {x} (hx : M.mem x B) : N.mem (c x) (j V) :=
    v_transitive_l (pairs CN) (CaptureModel.Elementary.rank h.el (ZF.modelsKP Z) (ZF.modelsKP ZN) vr) _ cv _
      ((d.at_mem bh' _).mpr ⟨x,hx,rfl⟩)
  have one := tests (c X) (low xb) (c T) (low ob) (c f) (low fb)
  rw [← d.fixed h sc vr vh lw,← d.fixed h sc vr vh lr,← d.fixed h sc vr vh la] at one
  let cut : RankCut Z := ⟨θ,H,rH,⟨⟨z,zh⟩⟩⟩
  let K := cut.model Z
  let incl : FullMap K M := ⟨Subtype.val,fun _ _ e => Subtype.ext e,rank_inclusion tr cut.ne⟩
  have full (a : K.Domain) (y : N.Domain) :
      N.mem y (c a.val) ↔ ∃ b : K.Domain, K.mem b a ∧ c b.val = y := by
    refine (d.at_mem a.property y).trans ⟨?_,?_⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨⟨b,tr _ a.property _ hb⟩,hb,rfl⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨b.val,hb,rfl⟩
  let e : FullMap K N := ⟨fun a => c a.val,
    fun a b eq => Subtype.ext (d.inj a.property b.property eq),full⟩
  have th := tr _ bh' _ ob
  refine compare_test e (RankMarker.rank_ext Z cut) ZN.1 incl Z.1
    ⟨w,tr _ vh _ lw⟩ ⟨R,tr _ vh _ lr⟩ ⟨A,tr _ vh _ la⟩
    ⟨X,tr _ bh' _ xb⟩ ⟨T,th⟩ ⟨f,tr _ bh' _ fb⟩ ?_ ?_ one top cont
  · intro S sub
    obtain ⟨a,ha,eq⟩ := d.subset_copy Z ZN rH th sub
    exact ⟨⟨a,ha⟩,eq⟩
  · intro F fn
    obtain ⟨a,ha,eq⟩ := d.function_copy Z ZN rH lim (tr _ vh _ lw) th
      (fn0_function_l (ZF.modelsKP ZN) fn)
    exact ⟨⟨a,ha⟩,eq⟩

#print axioms ub_of_supercompact_tests
end UltimateL.Sealing
