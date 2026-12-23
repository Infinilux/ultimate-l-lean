import UltimateL_WoodinGHFixedEchoMinimum

/-! Actual fixed-code comparison squares, with the map out of the first
x-source exposed. The y evaluation is performed on the value of an
x-source assignment under that map, not on a claimed rival-source image. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w H B C T Y q x y α e V E m F k g R U D S A X r u v b : M.Domain}
variable {N K₁ f back L W P U' D' YK : M.Domain}

set_option maxHeartbeats 4900000 in
set_predicate GhNameArrow / ghNameArrow_m (w y C Y q N K₁ L) in M using J, Z, Z.1 :=
  ⟪Formula.satisfies_isTransitive_iff(K₁) ∧ Y ∈ K₁ ∧ N ∈ K₁ ∧ Formula.satisfies_isOrdinal_iff(q) ∧
    GhEchoElem(w,Y,K₁,L) ∧ rd_entry0_sat_l(q,q,L) ∧ rd_entry0_sat_l(y,y,L) ∧ rd_entry0_sat_l(w,w,L) ∧
    rd_entry0_sat_l(C,C,L) ∧ (∀ z ∈ C, rd_entry0_sat_l(z,z,L))⟫

theorem gh_name_arrow (step : GhEchoArrow Z true w y C Y q N K₁ q L) :
    GhNameArrow Z w y C Y q N K₁ L :=
  ⟨step.1,step.2.1,step.2.2.1,step.2.2.2.1,step.2.2.2.2.2⟩

set_option maxHeartbeats 6500000 in
set_predicate GhNamedSquare / ghNamedSquare_m
    (H w B C T Y q x y α e V E m F N K₁ f back L W P U' D' YK) in M using J, Z, Z.1, K :=
  ⟪N ∈ H ∧ K₁ ∈ H ∧ Y ∈ N ∧ GhHullMap(w,N,B,C,f) ∧ GhHullMap(w,T,Y,N,back) ∧
    (∀ z t out, rd_entry0_sat_l(z,t,f) → rd_entry0_sat_l(t,out,back) → rd_entry0_sat_l(z,out,e)) ∧
    GhNameArrow(w,y,C,Y,q,N,K₁,L) ∧ rd_closed_sat_l(N) ∧ rd_closed_sat_l(K₁) ∧
    ghHoldFrame_sat_l(N,w,q,x,α,W,P) ∧ ghHoldFrame_sat_l(K₁,w,q,y,α,U',D') ∧
    rd_entry0_sat_l(V,W,f) ∧ (∀ b ∈ E, ∀ b', rd_entry0_sat_l(b,b',f) → b' ∈ P) ∧
    W ⊆ U' ∧ P ⊆ D' ∧ (∃ c G, Smem_d(c,U',YK) ∧ Seval_d(U',YK,D',F,m,G))⟫

-- A tiny upper interface used for one fixed source name i ↦ b.
set_option maxHeartbeats 6400000 in
set_predicate GhNamedOffer / ghNamedOffer_m
    (H w B C T Y q x y α e V E m F a0 b N K₁ f W P U' D' YK b') in M using J, Z, Z.1, K :=
  ⟪a0 ∈ N ∧ rd_entry0_sat_l(b,b',f) ∧ ∃ back L,
    GhNamedSquare(H,w,B,C,T,Y,q,x,y,α,e,V,E,m,F,N,K₁,f,back,L,W,P,U',D',YK)⟫

set_option maxHeartbeats 6500000 in
set_predicate GhNamedYes / ghNamedYes_m (H w B C T Y q x y α e V E m F i b) in M using J, Z, Z.1, K :=
  ⟪∀ a0 ∈ H, ∃ N K₁ f W P U' D' YK b', GhNamedOffer(H,w,B,C,T,Y,q,x,y,α,e,V,E,m,F,a0,b,N,K₁,f,W,P,U',D',YK,b') ∧
    Ssat_d(U',YK,D',F,m,i,b')⟫

set_option maxHeartbeats 6500000 in
set_predicate GhNamedNo / ghNamedNo_m (H w B C T Y q x y α e V E m F i b) in M using J, Z, Z.1, K :=
  ⟪∀ a0 ∈ H, ∃ N K₁ f W P U' D' YK b', GhNamedOffer(H,w,B,C,T,Y,q,x,y,α,e,V,E,m,F,a0,b,N,K₁,f,W,P,U',D',YK,b') ∧
    ¬Ssat_d(U',YK,D',F,m,i,b')⟫

set_option maxHeartbeats 6500000 in
set_predicate GhNamedBad / ghNamedBad_m (H w B C T Y q x y α e V R E m F i b) in M using J, Z, Z.1, K :=
  ⟪b ∈ E ∧ ((Ssat_d(V,R,E,F,m,i,b) ∧ GhNamedNo(H,w,B,C,T,Y,q,x,y,α,e,V,E,m,F,i,b)) ∨
    (¬Ssat_d(V,R,E,F,m,i,b) ∧ GhNamedYes(H,w,B,C,T,Y,q,x,y,α,e,V,E,m,F,i,b)))⟫

set_option maxHeartbeats 7500000 in
theorem gh_named_root (φ : Formula 1 2) (hw : M.IsOmega w)
    (hc : ∀ j, M.mem j H ↔ Kh_counted_d w j)
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (rc : Rd_closed_d C)
    (base : GhCutFrame Z B w q x α X A) (first : GhCutFrame Z C w q x α V E)
    (yh : Kh_counted_d w Y) (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (cy : M.mem C Y) (second : GhCutFrame Z Y w q y α U D)
    (copies : GhHoldPivotCopies Z φ w B C T Y q x α V E U D r u v b e)
    (more : ∀ N, Kh_counted_d w N → ∃ K₁ s' L, Kh_counted_d w K₁ ∧ Kh_counted_d w L ∧
      GhEchoArrow Z true w y C Y q N K₁ s' L ∧ Rd_closed_d K₁ ∧
      GhFixedHit (M:=M) K₁ s' y ∧ GhMovePoint (M:=M) φ K₁ s' y)
    (atV : GhTruthAt Z w q x α V U E D m F k g R S r u v b) :
    GhNamedBad Z H w B C T Y q x y α e V R E m F k g := by
  obtain ⟨km,ge,sg,_⟩ := atV.2.2.1
  refine ⟨ge,.inl ⟨sg.1,?_⟩⟩
  intro goal gh
  obtain ⟨N,f,back,W,P,nh,an,yn,src,up,comm,rn,frame,_,_⟩ := copies goal ((hc goal).mp gh)
  obtain ⟨K₁,s',L,kh,_,arrow,rk,hit,_⟩ := more N nh
  have eq : s' = q := arrow.2.2.2.2.1
  subst s'
  have wk := arrow.1 N arrow.2.2.1 w (gh_hold_domain Z frame).1
  obtain ⟨β,U',D',next⟩ := (gh_cut_frames Z arrow.1 rk hw wk).mp hit
  obtain rfl := gh_move_height Z frame next
  obtain ⟨c₂,S',H',c₃,YK,H₃,yTab,kTab,_,_,_,sameY⟩ :=
    gh_truth_echo_rows Z hw src.1 rc yh ty ry cy arrow rk first second next atV.1
  obtain ⟨_,_,_,_,sV,sY,_,_⟩ := atV.2.1
  obtain ⟨_,_,_,_,sY',_⟩ := gh_hold_contents Z yTab
  obtain ⟨rfl,rfl⟩ := smem_unique_l J Z.1 sY sY'
  obtain ⟨_,_,_,_,mK,evK⟩ := gh_hold_contents Z kTab
  obtain ⟨wu,pd,_,_⟩ := gh_hold_nested Z up.1 rn arrow.1 (arrow.1 N arrow.2.2.1) frame next
  have img := gh_hold_levels Z hw src rc up.1 rn base first frame
  obtain ⟨_,_,_,es⟩ := gh_hold_domain Z first
  obtain ⟨_,_,_,ps⟩ := gh_hold_domain Z frame
  obtain ⟨c₀,S₀,H₀,srcTab⟩ := gh_hold_table Z hw src.1 rc first atV.1
  obtain ⟨c₁,S₁,H₁,xTab⟩ := gh_hold_table Z hw up.1 rn frame atV.1
  have rows := gh_hold_transfer Z hw src rc up.1 rn tb rb (gh_hold_domain Z base).1 srcTab xTab img
  have fg := src.2.2.2.1 g (gh_hold_tape_start Z hw tb rb base atV.1).1
  refine ⟨N,K₁,f,W,P,U',D',YK,g,⟨an,fg,back,L,(hc N).mpr nh,(hc K₁).mpr kh,yn,src,up,comm,
    gh_name_arrow Z arrow,rn,rk,(gh_hold_frame Z hw rn up.1).mpr frame,
    (gh_hold_frame Z hw rk arrow.1).mpr next,img,(fun a ae a' im => (rows k km a ae a' im).1),
    wu,pd,c₃,H₃,mK,evK⟩,fun acc => sg.2 ((sameY k km g ge).mpr acc)⟩

#print axioms gh_named_root
end UltimateL.Intro.RankMarker
