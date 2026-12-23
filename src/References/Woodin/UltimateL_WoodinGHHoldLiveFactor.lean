import UltimateL_WoodinGHHoldLiveCompetition

/-! Reflect the same-child semantic discrepancy from one genuine full carrier
through a commuting pair of elementary maps. The old literal rival assignment
and witness are fixed by the *new uncollapse*, not assumed fixed by the
old source map. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w B C N T Y q x y α X A V E U D W P W₀ P₀ r u v b k h e : M.Domain}

set_option maxHeartbeats 5200000 in
theorem gh_hold_live_factor (hw : M.IsOmega w)
    (src : GhHullMap Z w N B C k) (back : GhHullMap Z w T B N h)
    (orig : GhHullMap Z w T B C e)
    (comm : ∀ a d z, Rd_entry_d a d k → Rd_entry_d d z h → Rd_entry_d a z e)
    (rb : Rd_closed_d B) (tb : M.TransitiveSet B) (rc : Rd_closed_d C)
    (rn : Rd_closed_d N) (rt : Rd_closed_d T) (tt : M.TransitiveSet T)
    (base : GhCutFrame Z B w q x α X A) (first : GhCutFrame Z C w q x α V E)
    (localFrame : GhCutFrame Z N w q x α W P) (globalFrame : GhCutFrame Z T w q x α W₀ P₀)
    (small : M.MemberSubset U W) (smallEnv : M.MemberSubset D P)
    (fixv : Rd_entry_d v v h) (fixb : Rd_entry_d b b h)
    (live : GhHoldLive Z e w q x α V U W₀ E D P₀ r u v b) :
    GhHoldLive Z k w q x α V U W E D P r u v b := by
  obtain ⟨m,F,l,g,c,a,t,S,R,S₀,H,G,H₀,tape,sm,sn,s₀,ev,ev',ev₀,rm,ue,reach,
    d,i,j,u₀,b₀,rd,op,iw,jr,eu,vu,nv,bd,_,_,up,up₀,yes,pos,neg⟩ := live
  obtain ⟨t',S',H',tab⟩ := gh_hold_table Z hw back.1 rn localFrame tape
  obtain ⟨t₁,S₁,H₁,top⟩ := gh_hold_table Z hw tt rt globalFrame tape
  obtain ⟨_,_,_,_,s₁,_⟩ := gh_hold_contents Z top
  obtain ⟨rfl,rfl⟩ := smem_unique_l J Z.1 s₀ s₁
  obtain ⟨wn,vn,space,pr,s',evN⟩ := gh_hold_contents Z tab
  obtain ⟨tC,SC,HC,old⟩ := gh_hold_table Z hw src.1 rc first tape
  obtain ⟨_,_,ss,_,_,_⟩ := gh_hold_contents Z old
  have wb := (gh_hold_domain Z base).1
  have kV := gh_hold_levels Z hw src rc back.1 rn base first localFrame
  have hW := gh_hold_levels Z hw back rn tt rt base localFrame globalFrame
  have rowC := gh_hold_transfer Z hw src rc back.1 rn tb rb wb old tab kV
  have row := gh_hold_transfer Z hw back rn tt rt tb rb wb tab top hW
  have fk := (gh_echo_elem_inj Z (show GhEchoElem Z w C N k from src.2.2.2.2)).1
  have fh := (gh_echo_elem_inj Z (show GhEchoElem Z w N T h from back.2.2.2.2)).1
  have fe := (gh_echo_elem_inj Z (show GhEchoElem Z w C T e from orig.2.2.2.2)).1
  obtain ⟨un,unc,ku⟩ := fk.2.2 u (src.1 E ss.1 u ue)
  obtain ⟨z,_,hz⟩ := fh.2.2 un unc
  have hz₀ : z = u₀ := fe.1.2 u z u₀ (comm u un z ku hz) eu
  subst z
  have unP := (rowC r rm u ue un ku).1
  have stable := gh_move_stable Z back.1 rn wn vn space
  obtain ⟨bn,upn,_⟩ := senv_update_exists_l J Z (stable un unP).1 iw (small v vu)
  have bnP := (stable un unP).2 i iw v (small v vu) bn upn
  obtain ⟨z,_,bz⟩ := fh.2.2 bn (back.1 P space.1 bn bnP)
  have ii := back.2.2.2.1 i (tb w wb i iw)
  have topup := (gh_hold_update Z hw back rn tt rt hz ii fixv bz).mp upn
  obtain rfl := senv_update_unique_l J Z.1 topup up₀
  have jm := pr.2.1.1.transitive r rm j jr
  exact ⟨m,F,l,g,c,a,t',S,R,S',H,G,H',tape,sm,sn,s',ev,ev',evN,rm,ue,reach,
    d,i,j,un,bn,rd,op,iw,jr,ku,vu,nv,bd,smallEnv b bd,bnP,up,upn,yes,
    (row j jm b (smallEnv b bd) b fixb).2.mpr pos,
    fun bad => neg ((row j jm bn bnP _ bz).2.mp bad)⟩

#print axioms gh_hold_live_factor
end UltimateL.Intro.RankMarker
