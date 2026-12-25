import UltimateL_WoodinGHBoundedCuts

/-! A minimal obstruction is never a cut of internal cofinality omega.
Interpolants at smaller cuts suffice on the limit domain itself even
though they need not converge on the rest of Baire space. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.Remark44.Bounded

set_predicate GhCanInterpolate / ghCanInterpolate_m (w R f g F T α) in M using Z, Z.1, K, J :=
  ⟪∃ κ Q H S, Formula.satisfies_isOrdinal_iff(κ) ∧ Formula.satisfies_isCartesianProduct_iff(Q,w,κ) ∧
    fseq_space_sat_l(w,Q,H) ∧ Tree_d(H,S) ∧
    ∀ u v c p q, u ∈ R → v ∈ R → GhCodePair(w,f,g,u,v,c) →
      rd_entry0_sat_l(u,p,F) → rd_entry0_sat_l(v,q,F) → p ∈ α → q ∈ α →
      (tp_projection_sat_l(w,w,Q,H,S,c) ↔ c ∈ T)⟫

set_option maxHeartbeats 1900000 in
theorem gh_pair_cut_limit {w R f g F T ζ : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (cf : M.IsCofinality J w ζ)
    (loc : ∀ α, M.mem α ζ → GhPairCutTree Z w R f g F T α) :
    GhPairCutTree Z w R f g F T ζ := by
  obtain ⟨b,co⟩ := cf.2.1
  have oz := co.1.1
  have dom := co.2.1.1.1
  obtainₛ L,lu := ⟪w ∪ R⟫
  obtainₛ X,_rel,rd := ⟪i,x ∈ L | ∃ α ∈ ζ, rd_entry0_sat_l(i,α,b) ∧
    ∃ u ∈ R, ∃ v ∈ R, ∃ p ∈ α, ∃ q ∈ α, GhCodePair(w,f,g,u,v,x) ∧
      rd_entry0_sat_l(u,p,F) ∧ rd_entry0_sat_l(v,q,F)⟫ using J
  have avail i (iw : M.mem i w) : ∃ κ, GhBoundedInterpolation Z w X T i κ := by
    obtain ⟨α,iα⟩ := (dom.2.2 i).mp iw
    obtain ⟨κ,Q,H,S,ok,pQ,fs,st,law⟩ := loc α (co.2.2.2 i iw α iα)
    refine ⟨κ,ok,Q,H,S,pQ,fs,st,?_⟩
    intro c _ ic
    obtain ⟨_,_,a,_,ia,u,ur,v,vr,p,pa,q,qa,pack,up,vq⟩ := (rd i c).mp ic
    obtain rfl := dom.2.1.2 i α a iα ia
    exact law u v c p q ur vr pack up vq pa qa
  obtain ⟨η,Q,G,inf,pQ,fs,all⟩ := gh_bounded_interpolation_common Z real.1 avail
  obtainₛ P,pow := ⟪𝒫(G)⟫
  obtainₛ V0,un := ⟪w ∪ P⟫
  obtainₛ V,_vr,tab := ⟪i,S ∈ V0 | ∀ c, Fn0_d(w,w,c) → rd_entry0_sat_l(i,c,X) →
    (tp_projection_sat_l(w,w,Q,G,S,c) ↔ c ∈ T)⟫ using J
  obtain ⟨D,fn,pick⟩ := dc_uniformize_l Z real.1 dc (X:=P) (R:=V) (by
    intro i iw
    obtain ⟨S,st,law⟩ := all i iw
    have sp := (pow S).mpr st.1
    exact ⟨S,sp,(tab i S).mpr ⟨(un i).mpr (.inl iw),(un S).mpr (.inr sp),law⟩⟩)
  have df := fn0_function_l K fn
  obtain ⟨U,tr,lim⟩ := gh_ordinal_projection_liminf Z real.1 inf idx pQ fs df
  refine ⟨η,Q,G,U,inf.1.1,pQ,fs,tr,?_⟩
  intro u v x p q ux vx pack up vq pz qz
  have xr := (real.2 x).mpr (fn0_function_l K pack.1)
  obtain ⟨a,az,le,le'⟩ : ∃ a, M.mem a ζ ∧ (a=p ∨ M.mem p a) ∧ (a=q ∨ M.mem q a) := by
    rcases KP.ordinal_trichotomy_l K (oz.mem pz) (oz.mem qz) with eq|pq|qp
    · exact ⟨q,qz,.inl eq.symm,.inl rfl⟩
    · exact ⟨q,qz,.inr pq,.inl rfl⟩
    · exact ⟨p,pz,.inl rfl,.inr qp⟩
  obtain ⟨V,vr,uv⟩ := co.2.2.1.2.2
  obtain ⟨c,cc,ac⟩ := (uv a).mp az
  obtain ⟨k,kc⟩ := (vr c).mp cc
  have kw := (dom.2.2 k).mpr ⟨c,kc⟩
  have late i y (iy : Rd_entry_d i y D) (ki : M.mem k i) :
      Tp_projection_d J w w Q G y x ↔ M.mem x T := by
    have iw := df.input_mem_of_pairMember iy
    obtain ⟨α,iα⟩ := (dom.2.2 i).mp iw
    have αz := co.2.2.2 i iw α iα
    have cα := co.2.1.2 k kw i iw ki c α kc iα
    have lt := (oz.mem αz).transitive
    have aα := lt c cα a ac
    have pα := le.elim (fun eq => eq ▸ aα) (fun pa => lt a aα p pa)
    have qα := le'.elim (fun eq => eq ▸ aα) (fun qa => lt a aα q qa)
    have ix := (rd i x).mpr ⟨(lu i).mpr (.inl iw),(lu x).mpr (.inr xr),α,αz,iα,
      u,ux,v,vx,p,pα,q,qα,pack,up,vq⟩
    exact ((tab i y).mp (pick i y iy)).2.2 x pack.1 ix
  refine (lim x pack.1).trans ⟨?_,?_⟩
  · rintro ⟨j,jw,yes⟩
    have ow := real.1.isOrdinal K
    by_cases kj : M.mem k j
    · obtain ⟨y,_,jy⟩ := df.2.2 j jw
      exact (late j y jy kj).mp (yes j y jy (KP.mem_irrefl_d K j))
    obtain ⟨n,sc,nw⟩ := real.1.1.2 k kw
    obtain ⟨y,_,ny⟩ := df.2.2 n nw
    have nj : ¬ M.mem n j := fun h => kj ((ow.mem jw).transitive n h k sc.predecessor_mem)
    exact (late n y ny sc.predecessor_mem).mp (yes n y ny nj)
  · intro xt
    obtain ⟨n,sc,nw⟩ := real.1.1.2 k kw
    refine ⟨n,nw,?_⟩
    intro i y iy late'
    have ow := real.1.isOrdinal K
    have iw := df.input_mem_of_pairMember iy
    have ki : M.mem k i := by
      rcases KP.ordinal_trichotomy_l K (ow.mem kw) (ow.mem iw) with rfl|ki|ik
      · exact (late' sc.predecessor_mem).elim
      · exact ki
      · exact (late' ((sc i).mpr (.inl ik))).elim
    exact (late i y iy ki).mpr xt

theorem gh_least_bad_pair_cut {w R f g F T ζ : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (cf : M.IsCofinality J w ζ) (rank : M.IsSetFunctionFromTo J F R ζ)
    (no : ¬ GhPositiveTree Z w T) :
    ∃ α, M.mem α ζ ∧ ¬ GhPairCutTree Z w R f g F T α ∧
      (∀ β, M.mem β α → GhPairCutTree Z w R f g F T β) ∧ ¬ M.IsCofinality J w α := by
  obtainₛ B,rd := ⟪α ∈ ζ | ¬ GhCanInterpolate(w,R,f,g,F,T,α)⟫ using J
  have ne : ∃ α, M.mem α B := by
    apply Classical.byContradiction
    intro h
    exact no ((gh_positive_tree_iff_pair_cuts Z real dc idx cf rank).mpr
      (fun α az => Classical.byContradiction fun noα => h ⟨α,(rd α).mpr ⟨az,noα⟩⟩))
  obtain ⟨α,ab,least⟩ := KP.mem_minimal_exists_d K ne
  obtain ⟨az,fail⟩ := (rd α).mp ab
  obtain ⟨_,co⟩ := cf.2.1
  have before β (ba : M.mem β α) : GhPairCutTree Z w R f g F T β := by
    apply Classical.byContradiction
    intro fail'
    exact least β ((rd β).mpr ⟨co.1.1.transitive α az β ba,fail'⟩) ba
  exact ⟨α,az,fail,before,fun cf' => fail (gh_pair_cut_limit Z real dc idx cf' before)⟩

#print axioms gh_pair_cut_limit
#print axioms gh_least_bad_pair_cut
end UltimateL.Intro.RankMarker
