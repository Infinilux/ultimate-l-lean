import UltimateL_WoodinSteelSharpTraceElementary
/-! Pointwise transparency of real sets for the actual inner-function
ultrapower. This treats arbitrary C, not just OD choices of C. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal
variable {M : Structure.{0}} (Z : M.Models ZF) {κ R : M.Domain} {U : M.Domain → Prop}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable (hU : Nu_filter_d κ U)
local_alias "N" => nu_pred_structure_l I hU Z

theorem trace_real_set_members
    (rows : ∀ P, ∃ i, M.mem i κ ∧ ∃ D, U D ∧ ∀ j, M.mem j D → GhRealSame (M:=M) R P i j)
    {A : M.Domain} (ar : M.MemberSubset A R)
    {a : (N).Domain} (im : Nu_pred_image_d I hU A a) (z : (N).Domain) :
    (N).mem z a ↔ ∃ x, M.mem x A ∧ Nu_pred_image_d I hU x z := by
  constructor
  · obtain ⟨g,c,rfl⟩ := im
    obtain ⟨f,rfl⟩ := Quotient.exists_rep z
    rintro ⟨s,su,yes⟩
    obtain ⟨i,_,D,du,same⟩ := rows f.graph
    obtain ⟨E,eu,es,ed⟩ := hU.directed s D su du
    obtain ⟨k,ke⟩ := hU.proper E eu
    obtain ⟨x,b,kx,kb,xb⟩ := yes k (es k ke)
    obtain rfl := g.function.2 k b A kb (c k (hU.bounds E eu k ke))
    have xr := ar x xb
    have ix := ((same k (ed k ke) x xr)).mpr kx
    obtain ⟨f₀,fx⟩ := nu_const_exists_l I Z (κ:=κ) x
    refine ⟨x,xb,f₀,fx,(nu_pred_class_eq_l I hU f₀ f).mpr ⟨E,eu,fun t te => ?_⟩⟩
    exact ⟨x,x,fx t (hU.bounds E eu t te),(same t (ed t te) x xr).mp ix,rfl⟩
  · rintro ⟨x,xa,ix⟩
    exact (nu_pred_image_member_l I hU ix im).mpr xa

theorem trace_critical_seed
    (np : ∀ i D, (∀ x, M.mem x D ↔ x=i) → ¬ U D) {k : (N).Domain}
    (im : Nu_pred_image_d I hU κ k) :
    ∃ a : (N).Domain, (N).mem a k ∧ ∀ i, M.mem i κ → ¬ Nu_pred_image_d I hU i a := by
  obtainₛ F,fn,ident := ⟪i ∈ κ ↦ b ∈ κ | i=b⟫ using I
  let f : Nu_rep_m I κ := ⟨F,fn.1,fn.2.1⟩
  obtain ⟨g,c,rfl⟩ := im
  refine ⟨nu_pred_class_l I hU f,⟨κ,hU.top,fun i ik => ⟨i,κ,(ident i i).mpr ⟨ik,rfl⟩,c i ik,ik⟩⟩,?_⟩
  rintro b _ ⟨s,cs,eq⟩
  obtain ⟨D,du,agree⟩ := (nu_pred_class_eq_l I hU s f).mp eq
  have all i (id : M.mem i D) : i=b := by
    obtain ⟨x,_,ix,hx,rfl⟩ := agree i id
    exact ((ident i x).mp hx).2.trans (s.function.2 i x b ix (cs i (hU.bounds D du i id)))
  obtain ⟨i,hi⟩ := hU.proper D du
  exact np b D (fun j => ⟨all j,fun h => ((all i hi).trans h.symm) ▸ hi⟩) du

end UltimateL.Intro.RankMarker.SteelCaseTwo
