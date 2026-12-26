import UltimateL_WoodinGHSeedDescent
import UltimateL_WoodinGHHoldDerivation

/-! Local form of the rank and assignment measures, in the first-order language of set theory. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax


set_option maxHeartbeats 14200000 in
set_predicate GhSeedDescentLaw / ghSeedDescentLaw_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w C Y N T h, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isTransitive_iff(C) →
    rd_closed_sat_l(C) → w ∈ C → GhHullMap(w,N,C,Y,h) → rd_closed_sat_l(Y) →
    Formula.satisfies_isTransitive_iff(N) → rd_closed_sat_l(N) → N ⊆ T →
    ∀ U D V E W P m F c S H d R G a X Q,
      GhHoldData(Y,w,U,D,m,F,c,S,H) → GhHoldData(N,w,V,E,m,F,d,R,G) →
      GhHoldData(T,w,W,P,m,F,a,X,Q) → rd_entry0_sat_l(U,V,h) → V ⊆ W →
      (∀ v ∈ W, v ∈ N → v ∈ V) →
      ∀ r ∈ m, (∀ l ∈ r, ∀ b ∈ D, ∀ z ∈ P, rd_entry0_sat_l(b,z,h) →
        Ssat_d(W,X,P,F,m,l,z) → Ssat_d(U,S,D,F,m,l,b)) →
      ∀ b ∈ D, ¬ Ssat_d(U,S,D,F,m,r,b) → ∀ t i j z v u, rd_entry0_sat_l(r,t,F) →
        gh_ex_edge_read(t,i,j) → i ∈ w → j ∈ r → rd_entry0_sat_l(b,z,h) →
        v ∈ W → Senv_update_d(z,i,v,u) → Ssat_d(W,X,P,F,m,j,u) →
        ¬ v ∈ N ∨ GhSeedDescent(w,Y,h,U,D,v,V,W,R,X,E,P,F,m,r)⟫

noncomputable def ghSeedDescentSentence : Sentence :=
  Sentence.ofFormula ghSeedDescentLaw_m ghSeedDescentLaw_m_freeClosed

set_option maxHeartbeats 9200000 in
theorem gh_seed_descent_derivation : Derives ZF ghSeedDescentSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro M Z env
  apply (ghSeedDescentLaw_sat_l Z (⟨Fin.elim0,env⟩ : Env M 0)).mpr
  intro w C Y N T h hw tc rc wc lift ry tn rn nt U D V E W P m F c S H d R G a X Q
    src tab top uv vw reflect r rm cut b bd miss t i j z v u rd op iw jr bz vw' up pos
  by_cases vn : M.mem v N
  · have vv := reflect v vw' vn
    have ty := lift.1
    obtain ⟨wy,uy,ds,pr,_,ev⟩ := gh_hold_contents Z src
    obtain ⟨wn,ve,es,_,_,_⟩ := gh_hold_contents Z tab
    obtain ⟨_,_,ps,_,_,_⟩ := gh_hold_contents Z top
    have stable := gh_move_stable Z tn rn wn ve es
    have ep : M.MemberSubset E P := fun z ze => (ps.2 z (nt z (tn E es.1 z ze))).mpr
      ((stable z ze).1.mono_target_l J vw)
    have rows := gh_hold_transfer Z hw lift ry tn rn tc rc wc src tab uv
    have de := gh_seed_space Z hw lift tn (lift.2.2.2.1 w wc) uv ds es
    obtain ⟨l,y,lr,diff⟩ :=
      gh_seed_lower Z src top tab rows vw ep stable rm bd rd op iw jr miss bz vv up pos
    have out : ∀ e, M.mem e D → ¬Rd_entry_d e y h := by
      intro e ed ey
      exact diff.2.2.1 ((rows l diff.1 e ed y ey).2.mp
        (cut l lr e ed y (ep y diff.2.1) ey diff.2.2.2.1))
    obtain ⟨L,pt⟩ := gh_seed_certified Z hw lift ry tn tc wc de diff.2.1 out
    refine .inr ⟨gh_seed_certified Z hw lift ry tn tc wc uv vv ?_,l,y,L,lr,diff,pt⟩
    intro s su sv
    have old := gh_move_stable Z ty ry wy uy ds
    obtain ⟨b',write,_⟩ := senv_update_exists_l J Z (old b bd).1 iw su
    have b'd := (old b bd).2 i iw s su b' write
    have fn := (gh_echo_elem_inj Z (show GhEchoElem Z w Y N h from lift.2.2.2.2)).1
    obtain ⟨y',_,by'⟩ := fn.2.2 b' (ty D ds.1 b' b'd)
    have upd := (gh_hold_update Z hw lift ry tn rn bz (lift.2.2.2.1 i (tc w wc i iw)) sv by').mp write
    obtain rfl := senv_update_unique_l J Z.1 upd up
    have yp := ep y' (rows r rm b' b'd y' by').1
    exact miss ((ssat_exists_l J Z pr ev rd op bd).mpr ⟨s,b',su,write,cut j jr b' b'd y' yp by' pos⟩)
  exact .inl vn

#print axioms gh_seed_descent_derivation
end UltimateL.Intro.RankMarker
