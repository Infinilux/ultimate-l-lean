import YesMetaZFC.SetTheory.Stationary.CountableSharpWoodin
import UltimateL_WoodinGHSteelDenseQueryTransport

/-! Steel 6.4: preserve one literal high Woodin sequence and its first
block across the two actual small ground extensions.  In the native
small Woodin proof accessibility of the Woodin is used only to
obtain standard natural numbers; use the supplied standard ω instead,
so no external well-foundedness of the higher ordinal is required. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem gh_steel_small_woodin_standard {ω δ X Q T z b}
    (hw : M.IsOmega ω) (wd : Woodin_d I δ) (rank : V_d I δ X) (stdω : Acc M.mem ω)
    (qX : M.mem Q X) (tX : M.mem T X) (zX : M.mem z X) (O : Cond_order_d M Q T z)
    {G} (g : Generic_d M Q T z G) (gb : G b)
    (e : M.Domain → (extension_l M Z Q T z G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z Q T z G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ec : ∀ a t, Check_d M b a t → Qval_d M Q T z G t (e a)) :
    Woodin_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))) (e δ) := by
  classical
  let E := extension_l M Z Q T z G
  let ZE := preserves_zf_l O Z g
  let J := kp_pair_l (ZF.modelsKP ZE)
  have ⟨w,_,hw',wδ,reg,strong,_,_⟩ := wd
  have eq : w = ω := hw'.eq_l Z.1 hw
  subst w
  obtain_dep ⟨θ,V₀,θδ,r₀,h₀⟩ := ZF.v_list_bound_l I Z rank reg.isLimitOrdinal [Q,T,z]
    (fun x hx => by
      rcases (by simpa using hx : x = Q ∨ x = T ∨ x = z) with rfl | rfl | rfl
      · exact qX
      · exact tX
      · exact zX)
  obtain_dep ⟨μ,μδ,size⟩ := ZFC.inaccessible_member_small_l CM hw wδ reg strong rank qX
  obtain_dep ⟨regE,strongE⟩ := small_inaccessible_l CM hw wδ size μδ reg strong O g gb e ei ef ec
  have ωE := image_omega_kp_l e ei ef Z (ZF.modelsKP ZE) hw
  have em {a b : M.Domain} : E.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  have std : Omega_std_d (e ω) := by
    intro y hy
    obtain ⟨x,xω,rfl⟩ := (ef ω y).mp hy
    obtain_dep ⟨n,hn⟩ := std_of_acc_l (ZF.modelsKP Z) hw (stdω.inv xω) xω
    exact ⟨n,image_num_l e ei ef Z.1 ZE.1 hn⟩
  obtain_dep ⟨X',rX⟩ := ZF.v_exists_l J ZE regE.isCardinal.1
  refine_pack ⟨e ω,X',ωE,em.mpr wδ,regE,strongE,rX,fun A sa => ?_⟩
  obtain_dep ⟨D,κ,_,_,κδ,windows⟩ :=
    cr_woodin_target_l CM hw wd rank θδ r₀ (h₀ Q (by simp)) (h₀ T (by simp))
      (h₀ z (by simp)) O g gb e ei ef ec (A := A)
  refine ⟨e κ,em.mpr κδ,fun ν hν => ?_⟩
  obtain ⟨ν,νδ,rfl⟩ := (ef δ ν).mp hν
  obtain_dep ⟨L,V,R,N,S,B,i,k,_,_,νL,_,_,_,strong,W,Y,U,F,rW,tr,win,high,ord,pred,agree,_,X'',j,rX',hj,crit,_,lift⟩ :=
    windows ν νδ
  cases ZF.v_unique_l J ZE rX' rX
  obtain_dep ⟨H,rH⟩ := ZF.v_exists_l J ZE (regE.isCardinal.1.mem hν)
  have hwY : Nonempty {y // E.mem y Y} := ⟨e ω,ord _ (em.mpr wδ)⟩
  have hwX : Nonempty {x // E.mem x X'} := ⟨e ω,ZF.v_ordinal_mem_l J ZE rX (em.mpr wδ)⟩
  obtain_dep ⟨f,_,graph,el⟩ := lift hwX hwY
  have sp := pf_spred_l J ZE ωE std sa (fun y hy => ((pred y).mp hy).1) hwX hwY hj f graph el
  have hHW := ZF.v_mono_l J ZE rH rW ((v_ordinal_l J rW).transitive.memberSubset (em.mpr νL))
  exact_pack ⟨Y,U,j,H,e k,tr,high X' rX,ord,rH,fun x hx => win x (hHW x hx),sp,crit,
    em.mpr (strong.above ν νL),fun x hx => agree x (hHW x hx)⟩


set_option maxHeartbeats 7000000 in
theorem gh_steel_checked_high_tail {ω A W P T z b : M.Domain}
    (hw : M.IsOmega ω) (stdω : Acc M.mem ω)
    (seq : Wd_sequence_d I ω A) (fn : M.IsSetFunctionFromTo I A ω W)
    (bound : ∀ i δ, M.PairMember I i δ A →
      ∃ X, V_d I δ X ∧ M.mem P X ∧ M.mem T X ∧ M.mem z X)
    (O : Cond_order_d M P T z) {G} (g : Generic_d M P T z G) (gb : G b)
    (e : M.Domain → (extension_l M Z P T z G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z P T z G).mem y (e a) ↔ ∃ c, M.mem c a ∧ e c = y)
    (ec : ∀ a t, Check_d M b a t → Qval_d M P T z G t (e a)) :
    Wd_sequence_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))) (e ω) (e A) := by
  let E := extension_l M Z P T z G
  let ZE := preserves_zf_l O Z g
  let IE := kp_pair_l (ZF.modelsKP ZE)
  have newFn : E.IsSetFunctionFromTo IE (e A) (e ω) (e W) :=
    image_function_l e ei ef fn
  have oldPair {i δ : E.Domain} (hit : E.PairMember IE i δ (e A)) :
      ∃ j α, M.PairMember I j α A ∧ e j = i ∧ e α = δ := by
    change Entry_d E i δ (e A) at hit
    exact image_entry_pull_l (ZF.modelsKP Z) ZE.1 e ei ef hit
  refine ⟨newFn.1,newFn.2.1,?_,?_⟩
  · intro i δ hit
    obtain ⟨j,α,hj,rfl,rfl⟩ := oldPair hit
    obtain ⟨X,rX,hP,hT,hz⟩ := bound j α hj
    exact gh_steel_small_woodin_standard CM hw (seq.woodin j α hj) rX stdω
      hP hT hz O g gb e ei ef ec
  · intro i j δ ε ij id je
    obtain ⟨i₀,δ₀,hit₀,rfl,rfl⟩ := oldPair id
    obtain ⟨j₀,ε₀,hit₁,rfl,rfl⟩ := oldPair je
    exact (image_member_l e ei ef).mpr
      (seq.increasing i₀ j₀ δ₀ ε₀ ((image_member_l e ei ef).mp ij) hit₀ hit₁)

#print axioms gh_steel_small_woodin_standard
#print axioms gh_steel_checked_high_tail
end UltimateL.Intro.RankMarker
