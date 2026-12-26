import UltimateL_WoodinGHHoldNested

/-! Transport the same signed exit, including the new witness and updated
assignment. Both the root failure and all old-domain exclusions are retained. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

include hw map rc tt rt in
set_option maxHeartbeats 4500000 in
theorem gh_hold_persistence (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (first : GhCutFrame Z B w q x α U D) (second : GhCutFrame Z C w q y α V E)
    (third : GhCutFrame Z T w q z α W E') (atV : GhHoldAt Z w q x α U V D E r u v b) :
    ∃ v' b', Rd_entry_d v v' f ∧ Rd_entry_d b b' f ∧ ¬ M.mem v' B ∧
      GhHoldAt Z w q x α U W D E' r u v' b' := by
  obtain ⟨m,F,k,g,a,c,R,S,G,H,tape,sm,sn,ev,_,yes,no,rm,ud,reach,
    d,i,j,rd,op,iw,jr,vv,vu,up,hit,absent⟩ := atV
  obtain ⟨c₀,S₀,H₀,src⟩ := gh_hold_table Z hw map.1 rc second tape
  obtain ⟨c',S',H',dst⟩ := gh_hold_table Z hw tt rt third tape
  obtain ⟨_,_,_,pr,s₀,_⟩ := gh_hold_contents Z src
  obtain ⟨rfl,rfl⟩ := smem_unique_l J Z.1 sn s₀
  obtain ⟨_,_,_,_,s₁,ev'⟩ := gh_hold_contents Z dst
  obtain ⟨wb,_,ub,_,ds⟩ := gh_hold_domain Z first
  obtain ⟨_,de,stable,out⟩ := gh_hold_nested Z tb rb map.1 map.2.2.1 first second
  have vw := gh_hold_levels Z hw map rc tt rt first second third
  have rows := gh_hold_transfer Z hw map rc tt rt tb rb wb src dst vw
  have fix {l} (ld : M.mem l D) := map.2.2.2.1 l (tb D ds.1 l ld)
  have old {l n} (nm : M.mem n m) (ld : M.mem l D) :=
    (rows n nm l (de l ld) l (fix ld)).2
  have jm := pr.2.1.1.transitive r rm j jr
  obtain ⟨v',b',fv,fb,vw',upd,sat⟩ := gh_hold_witness Z hw map rc tt rt src rows vw jm
    (map.2.2.2.1 i (tb w wb i iw)) (fix ud) vv up hit
  have out' : ¬ M.mem v' B := by
    intro h
    have eq := (gh_echo_elem_inj Z (show GhEchoElem Z w C T f from map.2.2.2.2)).2
      v v' v' fv (map.2.2.2.1 v' h)
    exact out v vv vu (eq.symm ▸ h)
  have saved := tape
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,program⟩ := tape
  have gd := gh_hold_sat_mem Z pr ev program.2.2 yes
  refine ⟨v',b',fv,fb,out',m,F,k,g,a,c',R,S',G,H',saved,sm,s₁,ev,ev',yes,
    fun h => no ((old program.2.2 gd).mpr h),rm,ud,reach,d,i,j,rd,op,iw,jr,vw',
    fun h => out' (tb U ub v' h),upd,sat,?_⟩
  intro t tu h upd' yes'
  exact absent t tu h upd' ((old jm ((stable u ud).2 i iw t tu h upd')).mpr yes')

#print axioms gh_hold_persistence
end UltimateL.Intro.RankMarker
