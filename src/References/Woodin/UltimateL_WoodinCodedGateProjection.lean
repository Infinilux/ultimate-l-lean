import UltimateL_WoodinCodedGateSelection
import UltimateL_WoodinMeasuredStageCapture

/-! A single ordinal-coded branch passes through the generated lower
tree at every finite level, without assuming a pushed tower is coherent. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.LevySolovay
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate RunGate / runGate_m (w c B₀ L N x n B) in M using I, Z.1 satisfies runGate_sat_l :=
  ⟪∃ ν s H, rd_entry0_sat_l(n,ν,N) ∧ B ∈ ν ∧ Fn0_d(n,w,s) ∧ s ⊆ x ∧
    rd_entry0_sat_l(s,H,L) ∧ H ∈ B₀ ∧ ∀ p ∈ B, ∃ q ∈ H, Fseq_recode_d(c,p,q)⟫

theorem project_through_generators {w H Ω Y Q F T V c W B₀ L S x : M.Domain}
    (hw : M.IsOmega w) (pair : M.IsCartesianProduct I Q w Ω) (space : Fseq_space_d I w Q F)
    (words : Fseq_space_d I w w W) (code : M.IsSetInjectionFromTo I c H Ω)
    (gen : GeneratedSubtree (M := M) w Ω Q F W B₀ L S)
    (gates : ∀ s ν n X A, M.mem ν V → MeasureGate (M := M) w H Y T s ν n X A →
      ∃ h, M.mem h B₀ ∧ Rd_entry_d s h L ∧ LargeImage C c ν h)
    (fx : Fn0_d w w x) (pos : Td_measured_projection_d w H Y T V x) :
    Tp_projection_d I w w Q F S x := by
  obtain ⟨N,fn,sections,_,threaded⟩ := pos
  let θ : Env M 6 := ⟨fun i => [w,c,B₀,L,N,x].get i,fun _ => w⟩
  let φ : BinarySchema 6 := {code := closedₛ (runGate_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest)}
  have sat n B : φ.denote θ n B ↔ RunGate C w c B₀ L N x n B := readₛ runGate_sat_l C ..
  obtain ⟨A,D,sel,rows⟩ := ZFC.collect_choice_l I C φ θ w (fun n hn => by
    obtain ⟨E,ν,X,s,nν,eν,ws,fs,sx,sec⟩ := sections n hn
    obtain ⟨h,hB,sh,K,kν,lift⟩ := gates s ν n X E (fn.bound_l nν).2 ⟨hn,fs,ws,sec,eν⟩
    exact ⟨K,(sat n K).mpr ⟨ν,s,h,nν,kν,fs,sx,sh,hB,lift⟩⟩)
  have law n B (nB : Rd_entry_d n B D) := (sat n B).mp (rows n B nB)
  obtain ⟨b,fb,thread⟩ := threaded A D (fn0_of_function_l (ZF.modelsKP Z) sel) (fun n B nB => by
    obtain ⟨ν,_,_,nν,bν,_⟩ := law n B nB
    exact ⟨ν,nν,bν⟩)
  obtain ⟨h,coded,rh⟩ := ZF.fseq_compose_l I Z code.1 (fn0_function_l (ZF.modelsKP Z) fb)
  have fh := fn0_of_function_l (ZF.modelsKP Z) coded
  obtain ⟨u,fu,zu⟩ := td_zip_exists_l Z pair fx fh
  have uq := fn0_function_l (ZF.modelsKP Z) fu
  refine ⟨u,uq,(tree_branch_l I Z hw space uq).mpr ?_,⟨fn0_function_l (ZF.modelsKP Z) fx,fun i z => ?_⟩⟩
  · intro n hn
    obtain ⟨K,_,nK⟩ := sel.2.2 n hn
    obtain ⟨_,s,H₀,_,_,fs,sx,sH,hB,lift⟩ := law n K nK
    obtain ⟨p,pK,fp,pb⟩ := thread n K nK
    obtain ⟨q,qH,rq⟩ := lift p pK
    have fq := fn0_of_function_l (ZF.modelsKP Z) (rq.function_l I Z code.1 (fn0_function_l (ZF.modelsKP Z) fp))
    obtain ⟨u₀,fu₀,zu₀⟩ := td_zip_exists_l Z pair fs fq
    have f₀ := fn0_function_l (ZF.modelsKP Z) fu₀
    have u₀F := (space u₀).mpr ⟨n,hn,f₀⟩
    have sub := (Td_zip_d.subset_l Z fs fq fu₀ zu₀ zu).mpr ⟨sx,rq.mono_l I rh pb⟩
    have est := (gen u₀).mpr ⟨u₀F,u₀,u₀F,fun _ h => h,n,hn,fu₀,s,
      (words s).mpr ⟨n,hn,fn0_function_l (ZF.modelsKP Z) fs⟩,fs,H₀,hB,sH,q,qH,fq,zu₀⟩
    exact ⟨u₀,est,(ds_restrict_iff_l I f₀ uq.1).mpr sub⟩
  · constructor
    · intro iz
      obtain ⟨y,_,iy⟩ := fh.2.1 i (fx.bound_l iz).1
      obtain ⟨p,tag⟩ := I.total z y
      exact ⟨p,y,(zu i p).mpr ⟨z,y,iz,iy,tag⟩,tag⟩
    · rintro ⟨p,y,ip,tag⟩
      obtain ⟨z',_,iz',_,tag'⟩ := (zu i p).mp ip
      exact (kpair_injective_l M tag' tag).1 ▸ iz'

end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
