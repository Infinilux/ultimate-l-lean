import UBDerivedHomStageReals
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteCol
open UltimateL.Intro.WeakCollapse UltimateL.Intro.WeakCollapse.OrdinaryMeasures
variable {M W X:Structure.{0}} (ZM:M.Models ZF)(CW:W.Models ZFC)(ZX:X.Models ZF)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZM)
variable {w lam K P R:W.Domain} {f:X.Domain}
variable (j:FullMap W X)
local notation "G" => (fun p=>X.mem (j.map p) f)
local_alias "E" => extension_l W Z P R P (fun p=>X.mem (j.map p) f)
variable (e:FullMap W E)
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=lam) CW e
set_option maxHeartbeats 7000000

include ZM CW ZX in
/-- Every original ordinal-tree pair is literally born in a single bounded stage of the same
    collapse, using only the already verified ordinal-subset carrying theorem. -/
theorem vp_native_old_pair_birth (a:FullMap M X)
    (hw:W.IsOmega w)(ol:W.IsOrdinal lam)
    (high:Levy Z w lam K P R)(gen:Generic_d W P R P G)
    (eg:∀a,Gval_d W P R P G a (e.map a))
    (r:FullMap E X)(rg:∀a y,Gval_d W P R P G a y→r.map y=j.map a)
    (ords:∀α,X.IsOrdinal α→∃β,W.IsOrdinal β∧j.map β=α)
    (carry:∀ C β,M.IsOrdinal β→M.MemberSubset C β→VpNativeBoundedValue Z j w lam f (a.map C))
    {ω Ω Y F T S:M.Domain}(hω:M.IsOmega ω)(oΩ:M.IsOrdinal Ω)
    (pair:M.IsCartesianProduct J Y ω Ω)(space:Fseq_space_d J ω Y F)
    (pos:Tree_d F T)(neg:Tree_d F S):
    ∃ s:Stage,∃ κ Y₀ F₀:W.Domain,
      W.IsOrdinal κ∧W.IsCartesianProduct I Y₀ w κ∧Fseq_space_d I w Y₀ F₀∧
      ∃ T₀ S₀:s.model.Domain,Tree_d (s.j.map F₀) T₀∧Tree_d (s.j.map F₀) S₀∧
        r.map (s.i.map (s.j.map w))=a.map ω∧
        r.map (s.i.map (s.j.map κ))=a.map Ω∧
        r.map (s.i.map (s.j.map Y₀))=a.map Y∧r.map (s.i.map (s.j.map F₀))=a.map F∧
        r.map (s.i.map T₀)=a.map T∧r.map (s.i.map S₀)=a.map S:=by
  let ZE:=preserves_zf_l (Levy.poset Z high) Z gen
  have wEq:j.map w=a.map ω:=(image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP ZX) hw).eq_l ZX.1
    (image_omega_kp_l a.map a.inj a.full ZM (ZF.modelsKP ZX) hω)
  obtain ⟨C,cOrd,cp⟩:=vp_hom_tree_code ZM hω oΩ pair space pos.1
  obtain ⟨D,dOrd,dp⟩:=vp_hom_tree_code ZM hω oΩ pair space neg.1
  obtain ⟨A,pa⟩:=KP.exists_pair (ZF.modelsKP ZM) C D
  obtain ⟨β,oβ,bd⟩:=KPi.ordinal_bound_l (ZF.models_kpi_l ZM) A
  have cβ:M.MemberSubset C β:=fun x hx=>bd C ((pa C).mpr (Or.inl rfl)) x hx (cOrd x hx)
  have dβ:M.MemberSubset D β:=fun x hx=>bd D ((pa D).mpr (Or.inr rfl)) x hx (dOrd x hx)
  obtain ⟨γ,oγ,gEq⟩:=ords (a.map β) ((KP.kp_ord_image_l (ZF.modelsKP ZM) (ZF.modelsKP ZX) a.map a.inj a.full).mp oβ)
  have csub:X.MemberSubset (a.map C) (j.map γ):=gEq.symm ▸ (image_subset_iff_l a.map a.inj a.full).mpr cβ
  have dsub:X.MemberSubset (a.map D) (j.map γ):=gEq.symm ▸ (image_subset_iff_l a.map a.inj a.full).mpr dβ
  obtain ⟨s,C₀,cr,cs⟩:=vp_native_bound_stage_of_subset CW ZX j e hw ol high gen eg r rg csub (carry C β oβ cβ)
  obtain ⟨t,D₀,dr,ds⟩:=vp_native_bound_stage_of_subset CW ZX j e hw ol high gen eg r rg dsub (carry D β oβ dβ)
  obtain ⟨v,sv,tv,C₁,D₁,cvs,dvs,cv,dv⟩:=vp_native_stage_pair_merge CW j e ZE hw ol s t cs ds
  let ZV:=ZFC.models_zf_l v.zfc
  let JV:=kp_pair_l (ZF.modelsKP ZV)
  obtain ⟨q,align⟩:=vp_full_compose ZX v.i r
  obtain ⟨κ,oκ,kEq⟩:=ords (a.map Ω) ((KP.kp_ord_image_l (ZF.modelsKP ZM) (ZF.modelsKP ZX) a.map a.inj a.full).mp oΩ)
  obtain ⟨Y₀,p₀⟩:=ZF.exists_cartesianProduct Z I w κ
  obtain ⟨F₀,f₀⟩:=ZF.fseq_space_exists_l I Z hw Y₀
  have hwV:=image_omega_kp_l v.j.map v.j.inj v.j.full Z (ZF.modelsKP ZV) hw
  have oκV: v.model.IsOrdinal (v.j.map κ):=(KP.kp_ord_image_l (ZF.modelsKP Z) (ZF.modelsKP ZV) v.j.map v.j.inj v.j.full).mp oκ
  have pV:=image_product_l (hEN:=ZV.1) (hPN:=KP.exists_pair (ZF.modelsKP ZV)) v.j.map v.j.inj v.j.full p₀
  have fV:=image_fseq_l Z ZV v.j.map v.j.inj v.j.full hw hwV f₀
  have vcheck a:q.map (v.j.map a)=j.map a:=(align _).trans ((congrArg r.map (v.square a)).trans (rg _ _ (eg a)))
  have wV:a.map ω=q.map (v.j.map w):=wEq.symm.trans (vcheck w).symm
  have kV:a.map Ω=q.map (v.j.map κ):=kEq.symm.trans (vcheck κ).symm
  have cV:a.map C=q.map C₁:=((align C₁).trans ((congrArg r.map cv).trans cr)).symm
  have dV:a.map D=q.map D₁:=((align D₁).trans ((congrArg r.map dv).trans dr)).symm
  obtain ⟨T₀,te,tp,ye,fe⟩:=vp_hom_tree_decode ZM ZV ZX a q hω hwV oΩ oκV pair pV space fV wV kV cV pos cp
  obtain ⟨S₀,se,sp,_,_⟩:=vp_hom_tree_decode ZM ZV ZX a q hω hwV oΩ oκV pair pV space fV wV kV dV neg dp
  exact ⟨v,κ,Y₀,F₀,oκ,p₀,f₀,T₀,S₀,tp,sp,(align _).symm.trans wV.symm,(align _).symm.trans kV.symm,
    (align _).symm.trans ye,(align _).symm.trans fe,(align _).symm.trans te,(align _).symm.trans se⟩
#print axioms vp_native_old_pair_birth
end UltimateL.HODSeat.RelativeDegree.Vopenka
