import UltimateL_WoodinGHConeHulls

/-! A game on two reals. A real above the code of the
opponent's continuous response generates the entire play. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax
variable {ω R N P o a X G : M.Domain} (real : Baire_d J ω R)
    (np : Npair_d J ω N) (zero : ∀ z, ¬ M.mem z o) (ow : M.mem o ω)
    (resp : GhResponses (M := M) ω R P)

set_predicate GhPlayHull / ghPlayHull_m (ω R N P o A x y) in M using Z :=
  ⟪∃ X, x ∈ X ∧ y ∈ X ∧ GhClosedReals(ω,R,N,P,o,X) ∧ X ∈ A ∧
    ∀ Y, x ∈ Y → y ∈ Y → GhClosedReals(ω,R,N,P,o,Y) → X ⊆ Y⟫

include real in
theorem gh_hull_game (ad : AD_d J) (N P o A : M.Domain) :
    (∃ f, Map (M := M) ω R f ∧ ∀ p, M.mem p R → ∀ q, M.mem q R → Rd_entry_d q p f →
      ¬ GhPlayHull Z ω R N P o A p q) ∨
    (∃ f, Map (M := M) ω R f ∧ ∀ p, M.mem p R → ∀ q, M.mem q R → Rd_entry_d p q f →
      GhPlayHull Z ω R N P o A p q) := by
  obtain ⟨T,finite⟩ := ZF.fseq_space_exists_l J Z real.1 ω
  obtain ⟨L,H,clock⟩ := gh_clock_exists Z real.1
  let t := clock.turns
  obtainₛ B,pay := ⟪r ∈ R | ∃ x ∈ R, ∃ y ∈ R,
    Re_d(L,r,x) ∧ Re_d(H,r,y) ∧ ¬ GhPlayHull(ω,R,N,P,o,A,x,y)⟫ using J
  rcases (ad_iff_l J Z.1 real finite).mp ad B (fun r hr => ((pay r).mp hr).1) with
    ⟨σ,fn,win⟩|⟨σ,fn,win⟩
  · obtain ⟨f,map,_,read⟩ := gh_first_response_one_delay Z real finite clock fn
    refine .inl ⟨f,map,fun x _ y _ yx => ?_⟩
    obtain ⟨r,hr,ry,rx,follow⟩ := read y x yx
    obtain ⟨_,x',_,y',_,rx',ry',law⟩ := (pay r).mp (win r hr follow)
    obtain rfl := re_unique_l J Z.1 rx' rx
    obtain rfl := re_unique_l J Z.1 ry' ry

    exact law
  · have cover (j : M.Domain) (jw : M.mem j ω) (turn : Gm_turn_d J true ω j) :
        ∃ i, Rd_entry_d (M:=M) i j L := by
      obtain ⟨i,_,ij|ij⟩ := t.cover j jw
      · exact ⟨i,ij⟩
      · exact (t.odd i j ij turn).elim
    have start (x : M.Domain) (xr : M.mem x R) : ∃ r, M.IsSetFunctionFromTo J r ω ω ∧ Re_d J L r x := by
      obtain ⟨r,fr,rx,_⟩ := t.join ((real.2 x).mp xr) ((real.2 x).mp xr)
      exact ⟨r,fr,rx⟩
    obtain ⟨f,map,read⟩ := winning_response_map Z false real finite t.left.1 t.right.1 t.lowL t.even cover fn start
    refine .inr ⟨f,map,fun x xr y yr xy => ?_⟩
    obtain ⟨r,hr,rx,ry,follow⟩ := ((read x y).mp xy).2.2

    exact Classical.byContradiction fun h =>
      win r hr follow ((pay r).mpr ⟨hr,x,xr,y,yr,rx,ry,h⟩)




include resp ow in
theorem gh_response_base {f} (mf : Map (M := M) ω R f) :
    ∃ c, M.mem c R ∧ ∀ X, GhClosedReals Z ω R N P o X → M.mem c X →
      ∀ p, M.mem p X → ∀ q, M.mem q R → Rd_entry_d p q f → M.mem q X := by
  obtain ⟨c,cr,code⟩ := resp f mf
  refine ⟨c,cr,fun S cl cs p ps q qr pq => ?_⟩
  have pr := cl.1 p ps
  apply cl.2 o ow c cs p ps q qr
  refine .inl ⟨rfl,(code p q pr qr).mpr pq,fun b br cb => ?_⟩
  exact (fn0_function_l K mf.1).1.2 p b q ((code p b pr br).mp cb) pq

include real ow resp in
theorem gh_hull_dichotomy (ad : AD_d J) (N A : M.Domain) :
    ∃ c, M.mem c R ∧ ∃ b : Prop, ∀ x X, GhGenerates Z ω R N P o x X →
      M.mem c X → (M.mem X A ↔ b) := by
  rcases gh_hull_game Z real ad N P o A with ⟨f,mf,win⟩|⟨f,mf,win⟩
  · obtain ⟨c,cr,base⟩ := gh_response_base Z (N := N) ow resp mf
    refine ⟨c,cr,False,fun x S h cs => iff_false_intro ?_⟩
    intro sa
    have xr := h.2.1.1 x h.1
    obtain ⟨y,yr,xy⟩ := mf.1.2.1 x xr
    exact win y yr x xr xy ⟨S,base S h.2.1 cs x h.1 y yr xy,h.1,h.2.1,sa,
      fun Y _ => h.2.2 Y⟩
  · obtain ⟨c,cr,base⟩ := gh_response_base Z (N := N) ow resp mf
    refine ⟨c,cr,True,fun x S h cs => iff_true_intro ?_⟩
    have xr := h.2.1.1 x h.1
    obtain ⟨y,yr,xy⟩ := mf.1.2.1 x xr
    obtain ⟨Y,xY,_,cy,ya,min⟩ := win x xr y yr xy
    have eq := Z.1.eq_of_same_members Y S fun z =>
      ⟨min S h.1 (base S h.2.1 cs x h.1 y yr xy) h.2.1 z,h.2.2 Y xY cy z⟩
    exact eq ▸ ya

#print axioms gh_hull_game
#print axioms gh_response_base
#print axioms gh_hull_dichotomy
end UltimateL.Intro.RankMarker
