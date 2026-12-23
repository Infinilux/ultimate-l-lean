import UltimateL_WoodinGHNamedYWitness

/-! When the ambient value of the named parent lies in the old rival
support, the two formerly separate recurrence predicates really do meet.
The old rival child is genuinely bad for the ambient x table. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {H w B C T Y q x y α e V R E m F k g s a U S D A X Ab W₀ P₀ Y₀ : M.Domain}
variable {N K₁ f back L W P U' D' YK cy G inst i j b : M.Domain}
local_alias "Sq" => GhNamedSquare Z H w B C T Y q x y α e V E m F
local_alias "Bi" => GhBiImage Z H w B C T Y q x y α e V E m F A

theorem gh_named_parent_pinned {a' tA : M.Domain} (orig : GhHullMap Z w T B C e) (sq : Sq N K₁ f back L W P U' D' YK)
    (im : Rd_entry_d a a' f) (top : Rd_entry_d a tA e) (ty : M.mem tA Y) : a' = tA := by
  obtain ⟨_,_,_,one,up,comm,_⟩ := sq
  have iu := gh_echo_elem_inj Z (show GhEchoElem Z w N T back from up.2.2.2.2)
  have ie := gh_echo_elem_inj Z (show GhEchoElem Z w C N f from one.2.2.2.2)
  obtain ⟨t,_,ax⟩ := iu.1.2.2 a' (ie.1.output_mem_of_pairMember im)
  have it := gh_echo_elem_inj Z (show GhEchoElem Z w C T e from orig.2.2.2.2)
  obtain rfl := it.1.1.2 a t tA (comm a a' t im ax) top
  exact iu.2 a' t _ ax (up.2.2.2.1 t ty)

set_option maxHeartbeats 7100000 in
theorem gh_named_y_old_bad (hw : M.IsOmega w) (hc : ∀ t, M.mem t H ↔ Kh_counted_d w t)
    (orig : GhHullMap Z w T B C e) (tt : M.TransitiveSet T) (rt : Rd_closed_d T)
    (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (rc : Rd_closed_d C) (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (yh : Kh_counted_d w Y) (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y) (cyY : M.mem C Y)
    (base : GhCutFrame Z B w q x α X Ab) (first : GhCutFrame Z C w q x α V E)
    (second : GhCutFrame Z Y w q y α U D) (top : GhCutFrame Z T w q x α W₀ P₀)
    {cx G₀ ct Gₜ tA : M.Domain} (xTab : GhHoldTable Z C w V E m F cx R G₀)
    (src : GhHoldTable Z Y w U D m F cy S G) (dst : GhHoldTable Z T w W₀ P₀ m F ct Y₀ Gₜ)
    (tape : GhExitTape Z w q x α V m F k g)
    (sm : M.mem s m) (ae : M.mem a E) (bd : M.mem b D)
    (rd : Rd_entry_d s inst F) (op : Sop_d J 3 inst i j) (iw : M.mem i w) (js : M.mem j s)
    (no : ¬Ssat_d J V R E F m s a) (imgA : Rd_entry_d a tA e) (pinned : M.mem tA Y)
    (uniform : GhNamedUniform Z H w B C T Y q x y α e V R E m F s A)
    (origin : ∀ goal, M.mem goal H → Bi goal s a b) :
    ∃ z h, M.mem z U ∧ Senv_update_d J b i z h ∧ Ssat_d J U S D F m j h ∧
      GhHoldRivalBad Z H w C Y q y U D S W₀ P₀ Y₀ m F j h := by
  have wb := (gh_hold_domain Z base).1
  obtain ⟨z,h,zu,put,accept,all⟩ :=
    gh_named_y_witness Z hw hc orig.1 rc tb wb yh ty ry cyY first second xTab src tape
      sm ae bd rd op iw js no uniform origin
  have rows := gh_hold_transfer Z hw orig rc tt rt tb rb wb xTab dst
    (gh_hold_levels Z hw orig rc tt rt base first top)
  obtain ⟨ap,glob⟩ := rows s sm a ae tA imgA
  obtain ⟨wt,wc,ps,pr,_,ev⟩ := gh_hold_contents Z dst
  obtain ⟨_,_,_,_,_,evY⟩ := gh_hold_contents Z src
  have jm := pr.2.1.1.transitive s sm j js
  refine ⟨z,h,zu,put,accept,⟨gh_hold_sat_mem Z pr evY jm accept,.inl ⟨accept,?_⟩⟩⟩
  intro goal gh
  obtain ⟨N,K₁,f,back,L,W,P,U',D',YK,a',z',h',gn,_,sq,fa,_,_,lh,upd,_,zu',_,_⟩ := all goal ((hc goal).mp gh)
  obtain rfl := gh_named_parent_pinned Z (orig:=orig) sq fa imgA pinned
  obtain ⟨_,kh,_,_,up,_,arrow,_,rk,_,fK,_⟩ := sq
  obtain ⟨tk,yk,nk,oq,el,rq,yy,ww,cc,fix⟩ := arrow
  have frame := (gh_hold_frame Z hw rk tk).mp fK
  have kt := inside K₁ ((hc K₁).mp kh)
  have wu := (gh_hold_nested Z tk rk tt (tt K₁ kt) frame top).1
  have hP := (gh_move_stable Z tt rt wt wc ps a' ap).2 i iw z' (wu z' zu') h' upd
  have lhHC := gh_echo_graph Z hw tk (gh_thin_small Z hw ((hc K₁).mp kh)) (tk Y yk)
    (gh_echo_elem_inj Z el).1
  refine ⟨h',hP,⟨K₁,kh,L,(hc L).mpr lhHC,tk,yk,tk N nk goal gn,oq,el,rq,yy,ww,cc,fix,lh⟩,?_⟩
  exact fun yes => no (glob.mpr ((ssat_exists_l J Z pr ev rd op ap).mpr ⟨z',h',wu z' zu',upd,yes⟩))

#print axioms gh_named_parent_pinned
#print axioms gh_named_y_old_bad
end UltimateL.Intro.RankMarker
