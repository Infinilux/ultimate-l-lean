import UBScaleLeastExists

namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

set_predicate PrefixAgreement / prefixAgreement_m (n Λ f g) in M :=
  ⟪∀ i ∈ n, ∀ a ∈ Λ, rd_entry0_sat_l(i,a,f) → rd_entry0_sat_l(i,a,g)⟫

set_predicate LexPrefixLE / lexPrefixLE_m (n Λ f g) in M :=
  ⟪PrefixAgreement(n,Λ,f,g) ∨ ∃ i ∈ n, PrefixAgreement(i,Λ,f,g) ∧
    ∃ a ∈ Λ, ∃ b ∈ Λ, rd_entry0_sat_l(i,a,f) ∧ rd_entry0_sat_l(i,b,g) ∧ a ∈ b⟫

theorem prefixAgreement_delta {d} (n Λ f g : Term d) : (prefixAgreement_m n Λ f g).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))

theorem lexPrefixLE_delta {d} (n Λ f g : Term d) : (lexPrefixLE_m n Λ f g).IsDelta0 :=
  .disj (prefixAgreement_delta ..) (.existsMem _ (.conj (prefixAgreement_delta ..)
    (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem _ _)))))))

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate ScaleComparison / scaleComparison_m (w Λ Y F T n x y) in M using Z, Z.1, I :=
  ⟪n ∈ w ∧ ∃ b c f g, GhChartLeftmost(w,Y,F,T,x,b) ∧ GhChartLeftmost(w,Y,F,T,y,c) ∧
    Formula.satisfies_isRightFunctionProjection_iff(f,b,w,Λ) ∧
    Formula.satisfies_isRightFunctionProjection_iff(g,c,w,Λ) ∧ LexPrefixLE(n,Λ,f,g)⟫

include Z in
theorem least_spec {w Y F T x b : M.Domain} :
    GhChartLeftmost Z w Y F T x b ↔ LeastBranch Z w Y F T x b := Iff.rfl

include Z in
theorem right_projection_unique {b f g w Λ : M.Domain}
    (rf : M.IsRightFunctionProjection I f b w Λ)
    (rg : M.IsRightFunctionProjection I g b w Λ) : f=g :=
  rf.1.1.1.eq_of_pairMember_iff Z.1 rg.1.1.1 (fun i a => (rf.2 i a).trans (rg.2 i a).symm)

variable {N : Structure.{u}} (W : N.Models ZF) (e : CheckedMap M N)
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include Z W in
theorem lex_prefix_checked {n Λ f g : M.Domain} :
    LexPrefixLE n Λ f g ↔ LexPrefixLE (e.map n) (e.map Λ) (e.map f) (e.map g) := by
  let ρ : Env M 4 := ⟨fun i => [n,Λ,f,g].get i,fun _ => n⟩
  exact (lexPrefixLE_sat_l Z.1 ρ ..).symm.trans
    ((delta0_image_l e.map e.inj e.full (lexPrefixLE_delta (.bound (0:Fin 4)) (.bound 1) (.bound 2) (.bound 3)) ρ).trans
    (lexPrefixLE_sat_l W.1 (image_env_l e.map ρ) ..))

include Z W in
theorem right_projection_checked {w Y Λ b f : M.Domain}
    (prod : M.IsCartesianProduct I Y w Λ) (bf : M.IsSetFunctionFromTo I b w Y)
    (rf : M.IsRightFunctionProjection I f b w Λ) :
    N.IsRightFunctionProjection J (e.map f) (e.map b) (e.map w) (e.map Λ) := by
  refine ⟨checked_function Z W e rf.1,?_⟩
  intro i a
  constructor
  · intro row
    obtain ⟨i,iw,rfl⟩ := (e.full w i).mp ((checked_function Z W e rf.1).input_mem_of_pairMember row)
    obtain ⟨a,aΛ,rfl⟩ := (e.full Λ a).mp ((checked_function Z W e rf.1).output_mem_of_pairMember row)
    obtain ⟨p,x,ip,px⟩ := (rf.2 i a).mp ((checked_rd_iff Z W e i a f).mpr row)
    exact ⟨e.map p,e.map x,(checked_rd_iff Z W e i p b).mp ip,image_kpair_l e.map e.full px⟩
  · rintro ⟨p,x,ip,px⟩
    obtain ⟨i,iw,rfl⟩ := (e.full w i).mp ((checked_function Z W e bf).input_mem_of_pairMember ip)
    obtain ⟨p,pY,rfl⟩ := (e.full Y p).mp ((checked_function Z W e bf).output_mem_of_pairMember ip)
    obtain ⟨x',_,a',_,pr⟩ := (prod p).mp pY
    obtain ⟨rfl,rfl⟩ := kpair_injective_l N px (image_kpair_l e.map e.full pr)
    exact (checked_rd_iff Z W e i a' f).mp ((rf.2 i a').mpr
      ⟨p,x',(checked_rd_iff Z W e i p b).mpr ip,pr⟩)

include W in
theorem scale_comparison_checked_absolute (C : M.Models ZFC)
    {w Y Λ F T n x y : M.Domain}
    (hw : M.IsOmega w) (hw' : N.IsOmega (e.map w))
    (oΛ : M.IsOrdinal Λ)
    (prod : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Y w Λ)
    (fs : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) w Y F) (tree : Tree_d F T)
    (fx : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) x w w) (fy : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) y w w) :
    ScaleComparison (ZFC.models_zf_l C) w Λ Y F T n x y ↔
      ScaleComparison W (e.map w) (e.map Λ) (e.map Y) (e.map F) (e.map T) (e.map n) (e.map x) (e.map y) := by
  have prodN := image_product_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) e.map e.inj e.full prod
  have ordN := (checked_ordinal (ZFC.models_zf_l C) W e Λ).mp oΛ
  constructor
  · rintro ⟨nw,b,c,f,g,lb,lc,rf,rg,lex⟩
    have lb' := least_branch_checked_absolute C W e hw hw' prod fs tree ((least_spec (ZFC.models_zf_l C)).mp lb)
    have lc' := least_branch_checked_absolute C W e hw hw' prod fs tree ((least_spec (ZFC.models_zf_l C)).mp lc)
    exact ⟨e.mem.mpr nw,e.map b,e.map c,e.map f,e.map g,
      (least_spec W).mpr lb',(least_spec W).mpr lc',
      right_projection_checked (ZFC.models_zf_l C) W e prod lb.1.1 rf,right_projection_checked (ZFC.models_zf_l C) W e prod lc.1.1 rg,
      (lex_prefix_checked (ZFC.models_zf_l C) W e).mp lex⟩
  · rintro ⟨nw,b,c,f,g,lb,lc,rf,rg,lex⟩
    have hitX := tp_projection_reflect_l (ZFC.models_zf_l C) W e.map e.inj e.full hw hw'
      (ZFC.dc_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C hw) prod fs tree fx ⟨b,lb.1⟩
    have hitY := tp_projection_reflect_l (ZFC.models_zf_l C) W e.map e.inj e.full hw hw'
      (ZFC.dc_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C hw) prod fs tree fy ⟨c,lc.1⟩
    obtain ⟨b₀,lb₀⟩ := gh_chart_leftmost_exists (ZFC.models_zf_l C) hw oΛ prod fs hitX
    obtain ⟨c₀,lc₀⟩ := gh_chart_leftmost_exists (ZFC.models_zf_l C) hw oΛ prod fs hitY
    have lb' := least_branch_checked_absolute C W e hw hw' prod fs tree ((least_spec (ZFC.models_zf_l C)).mp lb₀)
    have lc' := least_branch_checked_absolute C W e hw hw' prod fs tree ((least_spec (ZFC.models_zf_l C)).mp lc₀)
    obtain rfl := gh_chart_leftmost_unique W hw' ordN prodN lb ((least_spec W).mpr lb')
    obtain rfl := gh_chart_leftmost_unique W hw' ordN prodN lc ((least_spec W).mpr lc')
    obtain ⟨f₀,rf₀⟩ := tp_right_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) prod lb₀.1.1
    obtain ⟨g₀,rg₀⟩ := tp_right_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) prod lc₀.1.1
    obtain rfl := right_projection_unique W rf (right_projection_checked (ZFC.models_zf_l C) W e prod lb₀.1.1 rf₀)
    obtain rfl := right_projection_unique W rg (right_projection_checked (ZFC.models_zf_l C) W e prod lc₀.1.1 rg₀)
    exact ⟨e.mem.mp nw,b₀,c₀,f₀,g₀,lb₀,lc₀,rf₀,rg₀,(lex_prefix_checked (ZFC.models_zf_l C) W e).mpr lex⟩

#print axioms prefixAgreement_delta
#print axioms lexPrefixLE_delta
#print axioms least_spec
#print axioms right_projection_checked
#print axioms scale_comparison_checked_absolute
end UltimateL.HODSeat.UBScaleSource

