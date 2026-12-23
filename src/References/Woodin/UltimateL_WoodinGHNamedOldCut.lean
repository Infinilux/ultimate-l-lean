import UltimateL_WoodinGHNamedSwallow
import UltimateL_WoodinGHHoldRivalNewMember

/-! Countability makes a cofinal hit of the true original x range into a
single source name. Ask for the HC value itself in the true supporting
hull to pin its preimage when building the comparison square. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {H w B C T Y q x y α X A e V R E U S D W₀ R₀ P₀ m F k g r b a : M.Domain}

set_option maxHeartbeats 4500000 in
set_predicate GhOldNameHit / ghOldNameHit_m (H w C Y q y e W₀ R₀ P₀ m F goal r b a) in M using J, Z, Z.1, K :=
  ⟪∃ z ∈ P₀, rd_entry0_sat_l(a,z,e) ∧ GhHoldRivalOffer(H,w,C,Y,q,y,goal,b,z) ∧ Ssat_d(W₀,R₀,P₀,F,m,r,z)⟫

local_alias "Hit" => GhOldNameHit Z H w C Y q y e W₀ R₀ P₀ m F
local_alias "Bad" => GhNamedBad Z H w B C T Y q x y α e V R E m F

set_option maxHeartbeats 6100000 in
theorem gh_old_name_cover (hw : M.IsOmega w) (dc : Dc_d J w)
    (hc : ∀ a, M.mem a H ↔ Kh_counted_d w a) (es : M.CardinalLessOrEqual J E w) :
    (∃ a, M.mem a E ∧ ∀ goal, M.mem goal H → Hit goal r b a) ∨
      (∃ stop, M.mem stop H ∧ ∀ a, M.mem a E → ¬Hit stop r b a) := by
  classical
  by_cases stop : ∃ t, M.mem t H ∧ ∀ a, M.mem a E → ¬Hit t r b a
  · exact .inr stop
  left
  have all t (th : M.mem t H) : ∃ a, M.mem a E ∧ Hit t r b a :=
    Classical.byContradiction fun no => stop ⟨t,th,fun a ae hit => no ⟨a,ae,hit⟩⟩
  obtainₛ P,cup := ⟪E ∪ H⟫
  obtainₛ L,_rel,read := ⟪a,t ∈ P | a ∈ E ∧ t ∈ H ∧ Formula.satisfies_isTransitive_iff(t) ∧
    GhOldNameHit(H,w,C,Y,q,y,e,W₀,R₀,P₀,m,F,t,r,b,a)⟫ using J
  obtain ⟨a,ae,cof⟩ := gh_cofinal_hc_label Z hw dc hc es (L:=L)
    (fun a t h => ((read a t).mp h).2.2.2.2.1) (by
      intro goal gh
      obtain ⟨o,to,so,go,_⟩ := gh_hull_support Z hw ((hc goal).mp gh) ((hc goal).mp gh)
      have oh := (hc o).mpr (gh_counted_subset Z hw to so (fun _ => id))
      obtain ⟨a,ae,hit⟩ := all o oh
      exact ⟨a,o,ae,(read a o).mpr ⟨(cup a).mpr (.inl ae),(cup o).mpr (.inr oh),ae,oh,to,hit⟩,go⟩)
  refine ⟨a,ae,fun goal gh => ?_⟩
  obtain ⟨o,hp,go⟩ := cof goal gh
  obtain ⟨_,_,_,_,_,z,zp,az,⟨N,nh,f,fh,tn,yn,on,rest⟩,yes⟩ := (read a o).mp hp
  exact ⟨z,zp,az,⟨N,nh,f,fh,tn,yn,tn o on goal go,rest⟩,yes⟩

set_option maxHeartbeats 5100000 in
private theorem pin_copy {goal z : M.Domain} (hw : M.IsOmega w) (dc : Dc_d J w)
    (tt : M.TransitiveSet T) (rt : Rd_closed_d T) (inside : ∀ t, Kh_counted_d w t → M.mem t T)
    (orig : GhHullMap Z w T B C e) (bc : M.mem B C) (rc : Rd_closed_d C)
    (first : GhCutFrame Z C w q x α V E) (top : GhCutFrame Z T w q x α W₀ P₀)
    (yh : Kh_counted_d w Y) (ty : M.TransitiveSet Y) (cy : M.mem C Y)
    (gh : Kh_counted_d w goal) (zh : Kh_counted_d w z) :
    ∃ N f back W P, Kh_counted_d w N ∧ M.mem goal N ∧ M.mem Y N ∧ GhHullMap Z w N B C f ∧
      GhHullMap Z w T Y N back ∧ (∀ t n v, Rd_entry_d t n f → Rd_entry_d n v back → Rd_entry_d t v e) ∧
      Rd_entry_d z z back ∧ Rd_closed_d N ∧ GhCutFrame Z N w q x α W P := by
  obtain ⟨p,tp,sp,gp,zp⟩ := gh_hull_support Z hw gh zh
  obtain ⟨Q,tq,sq,yq,pq⟩ := gh_hull_support Z hw yh (gh_counted_subset Z hw tp sp (fun _ => id))
  have qt := inside Q (gh_counted_subset Z hw tq sq (fun _ => id))
  obtain ⟨N,back,f,fresh,el,cof⟩ := gh_echo_growth Z hw dc tt tq ⟨Y,yq⟩ (tt Q qt) sq orig
  have yinc := tq Y yq
  have cinc : M.MemberSubset C Q := fun h hc => yinc h (ty C cy h hc)
  have binc : M.MemberSubset B Q := fun h hb => cinc h (orig.1 B bc h hb)
  have fwd : GhHullMap Z w N B C f := ⟨orig.1,orig.2.1,orig.2.2.1,
    fun h hb => gh_echo_fix Z orig fresh el cof hb (binc h hb),el⟩
  have lift : GhHullMap Z w T Y N back := ⟨fresh.1,fresh.2.1,
    fun h hy => fresh.2.2.1 h (yinc h hy),fun h hy => fresh.2.2.2.1 h (yinc h hy),fresh.2.2.2.2⟩
  have wc := (gh_hold_domain Z first).1
  have root := (gh_cut_frames Z orig.1 rc hw wc).mpr ⟨α,V,E,first⟩
  have rootT := (gh_cut_frames Z tt rt hw (gh_hold_domain Z top).1).mpr ⟨α,W₀,P₀,top⟩
  have qq := cinc q root.choose
  have xx := cinc x root.choose_spec.choose
  let fm : Formula 1 2 := .conj ghMoveRud decode
  have cl : fm.FreeClosed := ⟨gh_move_rud_closed,decode_closed⟩
  have nroot := (gh_move_with_rud Z decode fresh.1).mp
    (gh_move_read Z hw fm cl fresh xx (fresh.2.2.1 q qq) (fresh.2.2.2.1 q qq)
      ((gh_move_with_rud Z decode tt).mpr ⟨rt,rootT⟩))
  obtain ⟨δ,W,P,nf⟩ := (gh_cut_frames Z fresh.1 nroot.1 hw (fresh.2.2.1 w (cinc w wc))).mp nroot.2
  obtain rfl := gh_move_height Z first nf
  exact ⟨N,f,back,W,P,gh_counted_subset Z hw fresh.1 fresh.2.1 (fun _ => id),
    fresh.2.2.1 goal (tq p pq goal gp),fresh.2.2.1 Y yq,fwd,lift,cof,
    fresh.2.2.2.1 z (tq p pq z zp),nroot.1,nf⟩

set_option maxHeartbeats 7600000 in
theorem gh_old_hit_named (hw : M.IsOmega w) (dc : Dc_d J w) (hc : ∀ a, M.mem a H ↔ Kh_counted_d w a)
    (tt : M.TransitiveSet T) (rt : Rd_closed_d T) (inside : ∀ t, Kh_counted_d w t → M.mem t T)
    (orig : GhHullMap Z w T B C e) (bc : M.mem B C) (rc : Rd_closed_d C)
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (base : GhCutFrame Z B w q x α X A) (first : GhCutFrame Z C w q x α V E)
    (top : GhCutFrame Z T w q x α W₀ P₀) (yh : Kh_counted_d w Y)
    (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y) (cyY : M.mem C Y) (rival : GhCutFrame Z Y w q y α U D)
    {cx G cy G' ct Gₜ : M.Domain} (src : GhHoldTable Z C w V E m F cx R G)
    (ytab : GhHoldTable Z Y w U D m F cy S G') (dst : GhHoldTable Z T w W₀ P₀ m F ct R₀ Gₜ)
    (tape : GhExitTape Z w q x α V m F k g) (rm : M.mem r m) (ae : M.mem a E) (bd : M.mem b D)
    (no : ¬Ssat_d J U S D F m r b) (cof : ∀ goal, M.mem goal H → Hit goal r b a) : Bad r a := by
  obtain ⟨z,zp,az,off,yes⟩ := cof w ((hc w).mpr (gh_counted_omega_reals Z hw).1)
  have zh := gh_rival_offer_counted Z hc off
  have wb := (gh_hold_domain Z base).1
  have rows := gh_hold_transfer Z hw orig rc tt rt tb rb wb src dst (gh_hold_levels Z hw orig rc tt rt base first top)
  refine ⟨ae,.inl ⟨(rows r rm a ae z az).2.mpr yes,?_⟩⟩
  intro goal gh
  obtain ⟨N,f,back,W,P,nh,gn,yn,map,up,comm,zz,rn,frame⟩ :=
    pin_copy Z hw dc tt rt inside orig bc rc first top yh ty cyY ((hc goal).mp gh) zh
  obtain ⟨z',_,az',offer,_⟩ := cof N ((hc N).mpr nh)
  have ie := gh_echo_elem_inj Z (show GhEchoElem Z w C T e from orig.2.2.2.2)
  obtain rfl := ie.1.1.2 a z z' az az'
  obtain ⟨K₁,kh,L,_,tk,yk,nk,oq,el,rq,yy,ww,cc,fix,bz⟩ := offer
  have arrow : GhEchoArrow Z true w y C Y q N K₁ q L := ⟨tk,yk,nk,oq,rfl,el,rq,yy,ww,cc,fix⟩
  let fm : Formula 1 2 := .conj ghMoveRud decode
  have cl : fm.FreeClosed := ⟨gh_move_rud_closed,decode_closed⟩
  have wy := (gh_hold_domain Z rival).1
  have seed := (gh_cut_frames Z ty ry hw wy).mpr ⟨α,U,D,rival⟩
  obtain ⟨rk,hit⟩ := (gh_move_with_rud Z decode tk).mp
    (gh_echo_image Z hw fm cl true yh ty cyY arrow ((gh_move_with_rud Z decode ty).mpr ⟨ry,seed⟩))
  obtain ⟨β,U',D',next⟩ := (gh_cut_frames Z tk rk hw (tk Y yk w wy)).mp hit
  obtain rfl := gh_move_height Z frame next
  obtain ⟨cK,YK,GK,kTab⟩ := gh_hold_table Z hw tk rk next tape
  obtain ⟨_,_,_,_,mk,evK⟩ := gh_hold_contents Z kTab
  obtain ⟨_,Sx,_,xTab⟩ := gh_hold_table Z hw up.1 rn frame tape
  have vw := gh_hold_levels Z hw map rc up.1 rn base first frame
  have xrows := gh_hold_transfer Z hw map rc up.1 rn tb rb wb src xTab vw
  have ymap : GhHullMap Z w K₁ C Y L := ⟨ty,gh_thin_small Z hw yh,ty C cyY,fix,el⟩
  have yrows := gh_hold_transfer Z hw ymap ry tk rk orig.1 rc (gh_hold_domain Z first).1 ytab kTab
    (gh_hold_levels Z hw ymap ry tk rk first rival next)
  obtain ⟨wu,pd,_,_⟩ := gh_hold_nested Z up.1 rn tk (tk N nk) frame next
  obtain ⟨_,_,es,_⟩ := gh_hold_contents Z src
  obtain ⟨a',_,fa⟩ := (gh_echo_elem_inj Z (show GhEchoElem Z w C N f from map.2.2.2.2)).1.2.2 a (orig.1 E es.1 a ae)
  have iu := gh_echo_elem_inj Z (show GhEchoElem Z w N T back from up.2.2.2.2)
  obtain ⟨upper,_,atop⟩ := iu.1.2.2 a' ((gh_echo_elem_inj Z
    (show GhEchoElem Z w C N f from map.2.2.2.2)).1.output_mem_of_pairMember fa)
  have eqTop := ie.1.1.2 a upper z (comm a a' upper fa atop) az
  have apin := iu.2 a' z z (eqTop ▸ atop) zz
  exact ⟨N,K₁,f,W,P,U',D',YK,z,⟨gn,apin ▸ fa,back,L,(hc N).mpr nh,kh,yn,map,up,comm,gh_name_arrow Z arrow,
    rn,rk,(gh_hold_frame Z hw rn up.1).mpr frame,(gh_hold_frame Z hw rk tk).mpr next,vw,
    fun h he v im => (xrows r rm h he v im).1,wu,pd,cK,GK,mk,evK⟩,fun ok => no ((yrows r rm b bd z bz).2.mpr ok)⟩

theorem gh_named_child_below_old {s j : M.Domain} (pr : Sfm_d J w m F) (sm : M.mem s m) (rm : M.mem r m)
    (low : ∀ l b, M.mem l s → ¬Bad l b) (oldSeed : Bad r a) (js : M.mem j s) : M.mem j r := by
  rcases KP.ordinal_trichotomy_l K (pr.2.1.1.mem sm) (pr.2.1.1.mem rm) with eq|sr|rs
  · exact eq ▸ js
  · exact (pr.2.1.1.mem rm).transitive s sr j js
  exact (low r a rs oldSeed).elim

#print axioms gh_old_name_cover
#print axioms gh_old_hit_named
#print axioms gh_named_child_below_old
end UltimateL.Intro.RankMarker
