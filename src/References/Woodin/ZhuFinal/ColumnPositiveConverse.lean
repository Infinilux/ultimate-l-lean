import ColumnSourceFlat
import PrincipalActualADPlus
import UltimateL_WoodinGHNativeRudClosure
import ColumnMartin
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K


theorem genuine_positive_of_fixed_scs {w R θ x f g E : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (dc : Dc_d I w)
    (idx : Kc_index_d I w f g) (th : Theta I R θ)
    (pass : GhFixedGoal (M:=M) x f g E R) (two : GhTwoSuslin Z w R E) :
    ∃ H B α, M.mem α θ ∧ GhMarkedCapsule (M:=M) H R x f g ∧
      FlatCapsuleCode (M:=M) w R f g H B ∧ GhOrdinaryProjection Z w α B := by
  obtain ⟨S,seed⟩ := seed_exists Z E R
  obtain ⟨_,_,_,_,nat⟩ := gh_presented_relative_jensen_zero Z real ad dc th idx two.1 seed
    (gh_martin_two_suslin Z real ad dc th two).1
  obtain ⟨T,rc,B,P,F,pres,wf,rd,ed,_⟩ := gh_native_rud_closure Z real ad dc th idx nat
  obtain ⟨p,hp,tc⟩ := seed
  obtain ⟨cl,inc,_⟩ := rd_closure_spec_l (ZF.models_kpi_l Z) rc
  have et := inc E (tc.1 p tc.2.1 E ((hp E).mpr (.inl rfl)))
  have rt := inc R (tc.1 p tc.2.1 R ((hp R).mpr (.inr rfl)))
  obtain ⟨C,ct,cm⟩ := cl.exists_l K .diff rt et rt
  obtain ⟨H,ht,hm⟩ := cl.exists_l K .pair et ct et
  have comp : Cm_d R E C := cm
  have hpair : ∀ y, M.mem y H ↔ y=E ∨ y=C := hm
  have br := (gh_two_suslin_of_presented Z real ad dc th pres).1
  obtain ⟨α,Q,_,G,U,_,_,low,_,pq,fs,tr,_,_,_,read⟩ := gh_denormalize Z real ad dc th pres
  refine ⟨H,B,α,low,⟨E,(hpair E).mpr (.inl rfl),C,(hpair C).mpr (.inr rfl),two.1,
      fun y yc => ((comp y).mp yc).1,fun y yr=>(comp y).trans (and_iff_right yr),pass⟩,
    ⟨T,P,F,ht,wf,ed,br,fun a b ar br'=>(rd a b).trans ((and_iff_right ar).trans (and_iff_right br'))⟩,
    Q,G,U,pq,fs,tr,read⟩
#print axioms genuine_positive_of_fixed_scs
end UltimateL.RouteCol
