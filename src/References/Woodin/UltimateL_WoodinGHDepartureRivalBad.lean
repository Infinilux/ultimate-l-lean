import UltimateL_WoodinGHFixedEchoChallenge
import UltimateL_WoodinGHHoldRivalRecurrence

/-! Which first-departure rows really belong to the *original* recurring
bad relation?  On support fixed by every rival arrow it is exactly literal
truth disagreement.  The negative departing branch therefore supplies a
genuine old bad child; the positive moving branch need not do so. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {H w B C T q x y α X A V E U D W P r u v b e m F k g R S Y Sx : M.Domain}
variable {s a c p l t h cx Hx : M.Domain}

theorem gh_rival_offer_fixed_value {chall z out : M.Domain}
    (zc : M.mem z C) (off : GhHoldRivalOffer Z H w C Y q y chall z out) : out = z := by
  obtain ⟨_,_,_,_,_,_,_,_,el,_,_,_,_,keep,img⟩ := off
  exact (gh_echo_elem_inj Z el).1.1.2 z out z img (keep z zc)

theorem gh_rival_offer_counted {chall z out : M.Domain}
    (hc : ∀ j, M.mem j H ↔ Kh_counted_d w j)
    (off : GhHoldRivalOffer Z H w C Y q y chall z out) : Kh_counted_d w out := by
  obtain ⟨N,nh,_,_,_,_,_,_,el,_,_,_,_,_,img⟩ := off
  exact gh_hc_trans N ((hc N).mp nh) out ((gh_echo_elem_inj Z el).1.output_mem_of_pairMember img)

set_option maxHeartbeats 3800000 in
theorem gh_rival_bad_fixed_iff {n z : M.Domain} (hw : M.IsOmega w)
    (hc : ∀ j, M.mem j H ↔ Kh_counted_d w j) (more : GhEchoMore Z true w y C Y q)
    (zc : M.mem z C) (zd : M.mem z D) (zp : M.mem z P) :
    GhHoldRivalBad Z H w C Y q y U D S W P Sx m F n z ↔
      ¬(Ssat_d J U S D F m n z ↔ Ssat_d J W Sx P F m n z) := by
  have offer a (ah : M.mem a H) : GhHoldRivalOffer Z H w C Y q y a z z := by
    obtain ⟨N,s',h',nh,hh,tn,yn,an,os,eq,el,rq,yy,ww,cc,fix⟩ := more a ((hc a).mp ah)
    change s' = q at eq
    subst s'
    exact ⟨N,(hc N).mpr nh,h',(hc h').mpr hh,tn,yn,an,os,el,rq,yy,ww,cc,fix,fix z zc⟩
  have wh := (hc w).mpr (gh_counted_omega_reals Z hw).1
  constructor
  · rintro ⟨_,⟨yes,all⟩|⟨no,all⟩⟩ eq
    · obtain ⟨_,_,off,no⟩ := all w wh
      obtain rfl := gh_rival_offer_fixed_value Z zc off
      exact no (eq.mp yes)
    obtain ⟨_,_,off,yes⟩ := all w wh
    obtain rfl := gh_rival_offer_fixed_value Z zc off
    exact no (eq.mpr yes)
  intro dif
  refine ⟨zd,?_⟩
  by_cases yes : Ssat_d J U S D F m n z
  · have no := fun acc => dif (iff_of_true yes acc)
    exact .inl ⟨yes,fun a ah => ⟨z,zp,offer a ah,no⟩⟩
  have acc := Classical.byContradiction fun no => dif (iff_of_false yes no)
  exact .inr ⟨yes,fun a ah => ⟨z,zp,offer a ah,acc⟩⟩

set_option maxHeartbeats 5900000 in
theorem gh_departure_rival_bad (hw : M.IsOmega w)
    (hc : ∀ j, M.mem j H ↔ Kh_counted_d w j) (more : GhEchoMore Z true w y C Y q)
    (orig : GhHullMap Z w T B C e) (tt : M.TransitiveSet T) (rt : Rd_closed_d T)
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (rc : Rd_closed_d C) (ct : M.MemberSubset C T)
    (ty : M.TransitiveSet Y) (cy : M.mem C Y)
    (base : GhCutFrame Z B w q x α X A) (first : GhCutFrame Z C w q x α V E)
    (rival : GhCutFrame Z Y w q y α U D) (top : GhCutFrame Z T w q x α W P)
    (dst : GhHoldTable Z T w W P m F cx Sx Hx)
    (atV : GhTruthAt Z w q x α V U E D m F k g R S r u v b)
    (dep : GhTruthDepartureAt Z w V R E U S D F m k g B X A r u s a c p l t h) :
    GhHoldRivalBad Z H w C Y q y U D S W P Sx m F s a ∧
    (Ssat_d J U S D F m l h → GhHoldRivalBad Z H w C Y q y U D S W P Sx m F l h) ∧
    M.mem l s ∧ ¬M.mem l r := by
  obtain ⟨sm,_,rl,aa,tv,_,_,_,rd,op,_,ls,upd,_,pre,edge,_⟩ := dep
  obtain ⟨tape,⟨_,_,_,_,smR,_,_,evU⟩,_⟩ := atV
  obtain ⟨c₁,R',G,src⟩ := gh_hold_table Z hw orig.1 rc first tape
  obtain ⟨_,_,es,pr,smR',_⟩ := gh_hold_contents Z src
  obtain ⟨rfl,rfl⟩ := smem_unique_l J Z.1 smR smR'
  obtain ⟨_,_,_,_,_,evW⟩ := gh_hold_contents Z dst
  obtain ⟨vu,ed,_,_⟩ := gh_hold_nested Z orig.1 rc ty (ty C cy) first rival
  obtain ⟨vw,ep,_,_⟩ := gh_hold_nested Z orig.1 rc tt ct first top
  have wb := (gh_hold_domain Z base).1
  have fixed := orig.2.2.2.1 a (tb A (gh_hold_domain Z base).2.2.2.2.1 a aa)
  have img := gh_hold_levels Z hw orig rc tt rt base first top
  have rows := gh_hold_transfer Z hw orig rc tt rt tb rb wb src dst img
  have ae := edge.2.1
  have he := edge.2.2.2.2.1
  have ad := ed a ae
  have ap := ep a ae
  have same := (rows s sm a ae a fixed).2
  have signs := pre.2.2.2.2.2.1
  have parent := (gh_rival_bad_fixed_iff Z hw hc more (orig.1 E es.1 a ae) ad ap).mpr
    (fun eq => signs.elim (fun sg => sg.2 (eq.mpr (same.mp sg.1))) (fun sg => sg.2 (same.mpr (eq.mp sg.1))))
  refine ⟨parent,?_,ls,?_⟩
  · intro hit
    have yup := (ssat_exists_l J Z pr evU rd op ad).mpr ⟨t,h,vu t tv,upd,hit⟩
    have gn := (signs.resolve_left (fun sg => sg.2 yup)).2
    have wno := fun yes => gn (same.mpr ((ssat_exists_l J Z pr evW rd op ap).mpr ⟨t,h,vw t tv,upd,yes⟩))
    exact (gh_rival_bad_fixed_iff Z hw hc more (orig.1 E es.1 h he) (ed h he) (ep h he)).mpr
      (fun eq => wno (eq.mp hit))
  intro lr
  have ll : M.mem l l := rl.elim (fun rl => (pr.2.1.1.mem edge.2.2.1).transitive r rl l lr) (fun eq => eq ▸ lr)
  exact KP.mem_irrefl_d K l ll

#print axioms gh_rival_offer_counted
#print axioms gh_rival_bad_fixed_iff
#print axioms gh_departure_rival_bad
end UltimateL.Intro.RankMarker
