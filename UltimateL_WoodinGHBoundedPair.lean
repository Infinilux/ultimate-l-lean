import UltimateL_WoodinGHBoundedTrace

/-! The selected piece is a genuine bounded cut for BOTH coordinates of
the original Kc pair. No ordinal comparison map is required inside U. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 2200000 in
theorem gh_omitted_bounded_pair {w R f g A S U B T F ζ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (seed : Seed (M:=M) A R S) (tr : M.TransitiveSet U) (su : M.mem S U)
    (ready : GhReadyAt (M:=M) S U su) (bu : M.mem B U)
    (ts : M.MemberSubset T R) (miss : ¬ M.mem T U)
    (cf : M.IsCofinality J w ζ) (rank : M.IsSetFunctionFromTo J F R ζ)
    (Y : M.Domain) :
    ∃ α, M.mem α ζ ∧ ∃ h, Map (M:=M) w R h ∧ ∀ y, M.mem y R → ∀ x, M.mem x R →
      Rd_entry_d y x h → M.mem y Y →
      (M.mem x T ↔ ¬ M.mem y B) ∧
      ∃ u v p q, M.mem u R ∧ M.mem v R ∧ GhCodePair w f g u v x ∧
        Rd_entry_d u p F ∧ Rd_entry_d v q F ∧ M.mem p α ∧ M.mem q α := by
  obtain ⟨b,co⟩ := cf.2.1
  have oz := co.1.1
  have dom := co.2.1.1.1
  obtainₛ L,lu := ⟪w ∪ R⟫
  obtainₛ X,_rel,rd := ⟪i,x ∈ L | ∃ α ∈ ζ, rd_entry0_sat_l(i,α,b) ∧
    ∃ u ∈ R, ∃ v ∈ R, ∃ p ∈ α, ∃ q ∈ α, GhCodePair(w,f,g,u,v,x) ∧
      rd_entry0_sat_l(u,p,F) ∧ rd_entry0_sat_l(v,q,F)⟫ using J
  have cover x (xr : M.mem x R) :
      ∃ k, M.mem k w ∧ ∀ i, M.mem i w → M.mem k i → Rd_entry_d i x X := by
    have fx := fn0_of_function_l K ((real.2 x).mp xr)
    obtain ⟨u,cu⟩ := cp0_exists_l K fx idx.fst
    obtain ⟨v,cv⟩ := cp0_exists_l K fx idx.snd
    have ux := (real.2 u).mpr (fn0_function_l K cu.1)
    have vx := (real.2 v).mpr (fn0_function_l K cv.1)
    have pack : GhCodePair w f g u v x := ⟨fx,fun _ _ _ _ _ _ _ _ iu iv ix =>
      ⟨(cu.value_l fx idx.fst ix).mp iu,(cv.value_l fx idx.snd ix).mp iv⟩⟩
    obtain ⟨p,pz,up⟩ := rank.2.2 u ux
    obtain ⟨q,qz,vq⟩ := rank.2.2 v vx
    obtain ⟨a,az,le,le'⟩ : ∃ a, M.mem a ζ ∧ (a=p ∨ M.mem p a) ∧ (a=q ∨ M.mem q a) := by
      rcases KP.ordinal_trichotomy_l K (oz.mem pz) (oz.mem qz) with eq|pq|qp
      · exact ⟨q,qz,.inl eq.symm,.inl rfl⟩
      · exact ⟨q,qz,.inr pq,.inl rfl⟩
      · exact ⟨p,pz,.inl rfl,.inr qp⟩
    obtain ⟨V,vr,uv⟩ := co.2.2.1.2.2
    obtain ⟨c,cc,ac⟩ := (uv a).mp az
    obtain ⟨k,kc⟩ := (vr c).mp cc
    have kw := (dom.2.2 k).mpr ⟨c,kc⟩
    refine ⟨k,kw,?_⟩
    intro i iw ki
    obtain ⟨α,iα⟩ := (dom.2.2 i).mp iw
    have αz := co.2.2.2 i iw α iα
    have cα := co.2.1.2 k kw i iw ki c α kc iα
    have lt := (oz.mem αz).transitive
    have aα := lt c cα a ac
    have pα := le.elim (fun eq => eq ▸ aα) (fun pa => lt a aα p pa)
    have qα := le'.elim (fun eq => eq ▸ aα) (fun qa => lt a aα q qa)
    exact (rd i x).mpr ⟨(lu i).mpr (.inl iw),(lu x).mpr (.inr xr),α,αz,iα,
      u,ux,v,vx,p,pα,q,qα,pack,up,vq⟩
  obtain ⟨i,iw,h,mh,hit⟩ :=
    gh_omitted_bounded_trace Z real ad dc idx seed tr su ready bu ts miss cover Y
  obtain ⟨α,iα⟩ := (dom.2.2 i).mp iw
  refine ⟨α,co.2.2.2 i iw α iα,h,mh,?_⟩
  intro y yr x xr yx yy
  obtain ⟨ix,law⟩ := hit y yr x xr yx yy
  obtain ⟨_,_,a,_,ia,u,ur,v,vr,p,pa,q,qa,pack,up,vq⟩ := (rd i x).mp ix
  obtain rfl := dom.2.1.2 i α a iα ia
  exact ⟨law,u,v,p,q,ur,vr,pack,up,vq,pa,qa⟩

#print axioms gh_omitted_bounded_pair
end UltimateL.Intro.RankMarker

