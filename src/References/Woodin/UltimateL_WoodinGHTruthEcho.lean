import UltimateL_WoodinGHTruthAnchor
import UltimateL_WoodinGHEchoArrow

/-! Only the y-carrier is echoed, over the fixed old support B. Old
assignments are literally fixed. The new value and its updated assignment
instead travel together under the given map. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w U R D V S E m F k g r u l h v b c a G H : M.Domain}

variable {B C T q x y α W Y P f z : M.Domain}

variable (hw : M.IsOmega w) (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
  (ch : Kh_counted_d w C) (tc : M.TransitiveSet C) (rc : Rd_closed_d C) (bc : M.mem B C)
  (arrow : GhEchoArrow Z true w y B C q z T q f) (rt : Rd_closed_d T)
  (first : GhCutFrame Z B w q x α U D) (second : GhCutFrame Z C w q y α V E)
  (third : GhCutFrame Z T w q y α W P)

include hw tb rb ch tc rc bc arrow rt first second third in
set_option maxHeartbeats 3700000 in
/-- The two actual y-tables agree at every old assignment on the x-tape.
The map has source C and target T. Its fixed support contains all of D. -/
theorem gh_truth_echo_rows (tape : GhExitTape Z w q x α U m F k g) :
    ∃ c S H t Y L, GhHoldTable Z C w V E m F c S H ∧ GhHoldTable Z T w W P m F t Y L ∧
      GhHullMap Z w T B C f ∧ Rd_entry_d V W f ∧ GhHoldTransfer Z f m F V S E W Y P ∧
      GhTruthRows Z D V S E W Y P F m := by
  obtain ⟨tt,_,_,_,_,elem,_,_,_,_,keep⟩ := arrow
  have map : GhHullMap Z w T B C f := ⟨tc,gh_thin_small Z hw ch,tc B bc,keep,elem⟩
  obtain ⟨c,S,H,src⟩ := gh_hold_table Z hw tc rc second tape
  obtain ⟨t,Y,L,dst⟩ := gh_hold_table Z hw tt rt third tape
  have vw := gh_hold_levels Z hw map rc tt rt first second third
  obtain ⟨wb,_,_,_,ds⟩ := gh_hold_domain Z first
  have de := (gh_hold_nested Z tb rb tc (tc B bc) first second).2.1
  have rows := gh_hold_transfer Z hw map rc tt rt tb rb wb src dst vw
  exact ⟨c,S,H,t,Y,L,src,dst,map,vw,rows,fun i im h hd =>
    (rows i im h (de h hd) h (keep h (tb D ds.1 h hd))).2⟩

include hw tb rb ch tc rc bc arrow rt first second third in
set_option maxHeartbeats 4900000 in
/-- Echo the entire anchored disagreement, with the same root and terminal
old state. Neither the value v nor the updated assignment b is assumed fixed. -/
theorem gh_truth_echo (atV : GhTruthAt Z w q x α U V D E m F k g R S r u v b) :
    ∃ Y v' b', Rd_entry_d V W f ∧ Rd_entry_d v v' f ∧ Rd_entry_d b b' f ∧ ¬ M.mem v' B ∧
      GhTruthRows Z D V S E W Y P F m ∧
      GhTruthAt Z w q x α U W D P m F k g R Y r u v' b' ∧
      GhHoldAt Z w q x α U W D P r u v' b' := by
  obtain ⟨tape,⟨a,c,G,H,sm,sn,ev,_⟩,reach,neg,d,i,j,rd,op,iw,jr,vv,vu,up,hit,absent⟩ := atV
  obtain ⟨c₀,S₀,H₀,t,Y,L,src,dst,map,vw,rows,old⟩ :=
    gh_truth_echo_rows Z hw tb rb ch tc rc bc arrow rt first second third tape
  obtain ⟨_,_,_,pr,s₀,_⟩ := gh_hold_contents Z src
  obtain ⟨rfl,rfl⟩ := smem_unique_l J Z.1 sn s₀
  obtain ⟨_,_,_,_,s₁,ev'⟩ := gh_hold_contents Z dst
  obtain ⟨wb,_,ub,_,ds⟩ := gh_hold_domain Z first
  obtain ⟨_,_,stable,out⟩ := gh_hold_nested Z tb rb tc (tc B bc) first second
  have rm := reach.2.2.2.1
  have ud := reach.2.2.2.2.1
  have jm := pr.2.1.1.transitive r rm j jr
  have keep := map.2.2.2.1
  obtain ⟨v',b',fv,fb,vw',upd,sat⟩ :=
    gh_hold_witness Z hw map rc arrow.1 rt src rows vw jm
      (keep i (tb w wb i iw)) (keep u (tb D ds.1 u ud)) vv up hit
  have outside : ¬ M.mem v' B := by
    intro inside
    have eq := (gh_echo_elem_inj Z (show GhEchoElem Z w C T f from map.2.2.2.2)).2
      v v' v' fv (keep v' inside)
    exact out v vv vu (eq.symm ▸ inside)
  have atW : GhTruthAt Z w q x α U W D P m F k g R Y r u v' b' := by
    refine ⟨tape,⟨a,t,G,L,sm,s₁,ev,ev'⟩,(gh_truth_reach_iff Z old).mp reach,
      ⟨(old r rm u ud).mp neg.1,neg.2⟩,d,i,j,rd,op,iw,jr,vw',
      fun h => outside (tb U ub v' h),upd,sat,?_⟩
    intro s su h put yes
    exact absent s su h put ((old j jm h ((stable u ud).2 i iw s su h put)).mpr yes)
  exact ⟨Y,v',b',vw,fv,fb,outside,old,atW,gh_truth_hold Z atW⟩

end UltimateL.Intro.RankMarker
