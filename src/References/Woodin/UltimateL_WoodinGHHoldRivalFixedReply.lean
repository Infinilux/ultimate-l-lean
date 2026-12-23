import UltimateL_WoodinGHHoldRivalUniform
import UltimateL_WoodinGHHoldLiveChild

/-! Fixed-source rival arrows fix all old values. This forbids using them
for the specific displaced upper update at a live exit, but supplies an
honest *literal* response at a fixed parent's earlier old write. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Relative Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {H w B C Y T q x y U D V E Sy W P Sx m F A n z r b c : M.Domain}

theorem gh_rival_offer_old_slot (hw : M.IsOmega w) (ty : M.TransitiveSet Y)
    (nc : M.mem n C) (zc : M.mem z C) (nz : Rd_entry_d n z b)
    (off : GhHoldRivalOffer Z H w C Y q y A b c) : Rd_entry_d n z c := by
  obtain ⟨N,_,h,_,tn,_,_,_,⟨_,_,_,_,my,mn,map⟩,_,_,_,_,keep,bc⟩ := off
  exact (map.entry_l Z hw ty tn my mn (keep n nc) (keep z zc) bc).mp nz

theorem gh_rival_offer_fixed_row {p t a : M.Domain} (ac : M.mem a C)
    (off : GhHoldRivalOffer Z H w C Y q y A p t) :
    GhHoldRivalOffer Z H w C Y q y A a a := by
  obtain ⟨N,nh,h,hh,tn,yn,an,oq,el,hq,hy,hw',hC,fix,_⟩ := off
  exact ⟨N,nh,h,hh,tn,yn,an,oq,el,hq,hy,hw',hC,fix,fix a ac⟩

set_option maxHeartbeats 3500000 in
theorem gh_rival_same_value_update {u u₀ b₀ i v : M.Domain} (hw : M.IsOmega w)
    (ty : M.TransitiveSet Y) (tc : M.TransitiveSet C) (wc : M.mem w C) (vc : M.mem V C)
    (fu : M.IsSetFunctionFromTo J u w V) (fb : M.IsSetFunctionFromTo J b w W)
    (fb₀ : M.IsSetFunctionFromTo J b₀ w W)
    (up : Senv_update_d J u i v b) (up₀ : Senv_update_d J u₀ i v b₀)
    (offer : GhHoldRivalOffer Z H w C Y q y A b b₀) : b = b₀ := by
  apply Fn0_d.ext_l Z.1 (fn0_of_function_l K fb) (fn0_of_function_l K fb₀)
  intro n nw
  by_cases ni : n = i
  · exact ⟨v,(up.2 n v).mpr (.inl ⟨ni,rfl⟩),(up₀.2 n v).mpr (.inl ⟨ni,rfl⟩)⟩
  obtain ⟨z,zv,nz⟩ := fu.2.2 n nw
  have nb := (up.2 n z).mpr (.inr ⟨ni,nz⟩)
  exact ⟨z,nb,gh_rival_offer_old_slot Z hw ty (tc w wc n nw) (tc V vc z zv) nb offer⟩

set_option maxHeartbeats 4500000 in
theorem gh_live_lower_pair_not_rival {α e u v : M.Domain} (hw : M.IsOmega w)
    (tc : M.TransitiveSet C) (tt : M.TransitiveSet T)
    (first : GhCutFrame Z C w q x α V E) (top : GhCutFrame Z T w q x α W P)
    (live : GhHoldLive Z e w q x α V U W E D P r u v b) :
    ∃ m F k g inst i j S u₀ b₀, GhExitTape Z w q x α V m F k g ∧
      Rd_entry_d r inst F ∧ Sop_d J 3 inst i j ∧ M.mem j r ∧
      Rd_entry_d u u₀ e ∧ Senv_update_d J u i v b ∧ Senv_update_d J u₀ i v b₀ ∧
      Ssat_d J W S P F m j b ∧ ¬Ssat_d J W S P F m j b₀ ∧
      ∀ H Y y A, M.TransitiveSet Y → ¬GhHoldRivalOffer Z H w C Y q y A b b₀ := by
  obtain ⟨m,F,k,g,_,_,_,_,_,S,_,_,_,tape,_,_,_,_,_,_,_,ue,_,
    inst,i,j,u₀,b₀,rd,op,_,jr,eu,_,_,_,bp,b₀p,up,up₀,_,pos,neg⟩ := live
  obtain ⟨wc,_,vc,_,sc⟩ := gh_hold_domain Z first
  obtain ⟨_,_,_,_,st⟩ := gh_hold_domain Z top
  have fu := (sc.2 u (tc E sc.1 u ue)).mp ue
  have fb := (st.2 b (tt P st.1 b bp)).mp bp
  have fb₀ := (st.2 b₀ (tt P st.1 b₀ b₀p)).mp b₀p
  refine ⟨m,F,k,g,inst,i,j,S,u₀,b₀,tape,rd,op,jr,eu,up,up₀,pos,neg,?_⟩
  intro H Y y A ty off
  exact neg ((gh_rival_same_value_update Z hw ty tc wc vc fu fb fb₀ up up₀ off) ▸ pos)

#print axioms gh_rival_offer_old_slot
#print axioms gh_live_lower_pair_not_rival
end UltimateL.Intro.RankMarker

