import UltimateL_InternalTruthLift

/-! # Small forcing preserves Woodin cardinals for arbitrary ZFC grounds

Adapted from YesMetaZFC's `cr_small_woodin_l`. Apply the ground theorem to
the expanded predicate before selecting the common critical point. Then
decode a single predicate at each target using the internal truth induction.
-/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem small_woodin {w δ X P O z b : M.Domain}
    (hw : M.IsOmega w) (wd : Woodin_d I δ) (rank : V_d I δ X)
    (px : M.mem P X) (ox : M.mem O X) (zx : M.mem z X) (ord : Cond_order_d M P O z)
    {G} (g : Generic_d M P O z G) (gb : G b)
    (e : M.Domain → (extension_l M Z P O z G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z P O z G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ec : ∀ a t, Check_d M b a t → Qval_d M P O z G t (e a)) :
    Woodin_d (kp_pair_l (ZF.modelsKP (preserves_zf_l ord Z g))) (e δ) := by
  let D := extension_l M Z P O z G
  let L := preserves_zf_l ord Z g
  let J := kp_pair_l (ZF.modelsKP L)
  have ⟨w₀,_,hw₀,lt,reg,strong,_,_⟩ := wd
  have eq := hw₀.eq_l Z.1 hw
  subst w₀
  have wx := ZF.v_ordinal_mem_l I Z rank lt
  obtain ⟨θ,V₀,θδ,r₀,h₀⟩ := ZF.v_list_bound_l I Z rank reg.isLimitOrdinal [P,O,z,w]
    (fun x hx => by
      rcases (by simpa using hx : x = P ∨ x = O ∨ x = z ∨ x = w) with rfl | rfl | rfl | rfl
      · exact px
      · exact ox
      · exact zx
      · exact wx)
  have wt := ZF.v_ordinal_height_l Z r₀ (hw.isOrdinal (ZF.modelsKP Z)) (h₀ w (by simp))
  obtain ⟨μ,μδ,size⟩ := ZFC.inaccessible_member_small_l C hw lt reg strong rank px
  obtain ⟨regD,strongD⟩ := small_inaccessible_l C hw lt size μδ reg strong ord g gb e ei ef ec
  have hwD := image_omega_kp_l e ei ef Z (ZF.modelsKP L) hw
  have em {a b : M.Domain} : D.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  obtain ⟨X',rX⟩ := ZF.v_exists_l J L regD.isCardinal.1
  refine ⟨e w,X',hwD,em.mpr lt,regD,strongD,rX,fun A sa => ?_⟩
  obtain ⟨_,_,_,T,table⟩ := InternalRows.make_table L hwD (em.mpr lt) regD rX sa
  obtain ⟨_,κ,_,tk,κδ,windows⟩ := cr_woodin_target_l C hw wd rank θδ r₀ (h₀ P (by simp))
    (h₀ O (by simp)) (h₀ z (by simp)) ord g gb e ei ef ec (A := T)
  refine ⟨e κ,em.mpr κδ,fun ν hν => ?_⟩
  obtain ⟨ν,νδ,rfl⟩ := (ef δ ν).mp hν
  obtain ⟨ℓ₀,_,_,_,_,_,_,k,_,κℓ,νℓ,regℓ,_,_,str,W,Y,U,_,rW,tr,win,high,allOrd,pred,
    agree,_,X'',j,rX',hj,crit,_,lift⟩ := windows ν νδ
  cases ZF.v_unique_l J L rX' rX
  obtain ⟨H,rH⟩ := ZF.v_exists_l J L (regD.isCardinal.1.mem hν)
  have ny : Nonempty {y // D.mem y Y} := ⟨e w,allOrd _ (em.mpr lt)⟩
  have nx : Nonempty {x // D.mem x X'} := ⟨e w,ZF.v_ordinal_mem_l J L rX (em.mpr lt)⟩
  obtain ⟨f,_,graph,el⟩ := lift nx ny
  have wk := str.critical.ordinal.transitive _ tk _ wt
  have wl := regℓ.isCardinal.1.transitive _ κℓ _ wk
  have lim := (image_limit_kp_iff_l (N := D) e ei ef (ZF.modelsKP Z)
    (ZF.modelsKP L)).mp regℓ.isLimitOrdinal
  obtain ⟨B,sp,same⟩ := table.decode L hwD (v_transitive_l J rX) tr
    (fun y hy => ((pred y).mp hy).1) hj (crit.fixed _ (em.mpr wk))
    (fun i hi => crit.fixed i (crit.ordinal.transitive _ (em.mpr wk) _ hi)) lim rW (em.mpr wl)
    (fun x hx => high X' rX x (win x hx)) win agree nx ny f graph el
  have sub := ZF.v_mono_l J L rH rW ((v_ordinal_l J rW).transitive.memberSubset (em.mpr νℓ))
  exact ⟨Y,B,j,H,e k,tr,high X' rX,allOrd,rH,fun x hx => win x (sub x hx),sp,crit,
    em.mpr (str.above ν νℓ),fun x hx => same x (sub x hx)⟩

end UltimateL.Sealing
