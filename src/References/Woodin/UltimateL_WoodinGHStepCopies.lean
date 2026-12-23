import UltimateL_WoodinGHStepSelectionLaw
import UltimateL_WoodinGHHoldPivotCompetition

/-! Refine the coherent copies to include a fixed trace H and a preimage of the fixed seed.
The new hull contains H as an element, and its map fixes H. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w B C T Y q x y α X A V E U D W₀ P₀ r u v b e : M.Domain}
variable (φ : Formula 1 2)

def GhStepCopies (w B C T Y q x α V E U D r u v b e : M.Domain) : Prop :=
  ∃ i n z p s H, M.mem s T ∧ Kh_counted_d w H ∧
    GhStepSelection Z w C T e V u v b i n z p s H ∧
    ∀ a, Kh_counted_d w a → ∃ N k h W P t,
    Kh_counted_d w N ∧ M.mem a N ∧ M.mem Y N ∧ M.mem H N ∧ Rd_entry_d H H h ∧
    GhHullMap Z w N B C k ∧ GhHullMap Z w T Y N h ∧
    (∀ z z' z₀, Rd_entry_d z z' k → Rd_entry_d z' z₀ h → Rd_entry_d z z₀ e) ∧
    Rd_closed_d N ∧ GhCutFrame Z N w q x α W P ∧ GhMovePoint (M:=M) φ N q x ∧
    GhHoldLive Z k w q x α V U W E D P r u v b ∧
    Rd_entry_d t s h ∧ GhStepSelection Z w C N k V u v b i n z p t H

set_option maxHeartbeats 5200000 in
theorem gh_step_copies (hw : M.IsOmega w) (dc : Dc_d J w) (cl : φ.FreeClosed)
    (tt : M.TransitiveSet T) (rt : Rd_closed_d T) (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (root : GhFixedHit (M:=M) T q x) (test : GhMovePoint (M:=M) φ T q x)
    (orig : GhHullMap Z w T B C e) (bc : M.mem B C) (rc : Rd_closed_d C)
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (base : GhCutFrame Z B w q x α X A) (first : GhCutFrame Z C w q x α V E)
    (globalFrame : GhCutFrame Z T w q x α W₀ P₀)
    (yh : Kh_counted_d w Y) (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (cy : M.mem C Y) (second : GhCutFrame Z Y w q y α U D)
    (live : GhHoldLive Z e w q x α V U W₀ E D P₀ r u v b) :
    GhStepCopies Z φ w B C T Y q x α V E U D r u v b e := by
  obtain ⟨i,n,z,p,s,H,st,sel⟩ := gh_step_selection Z hw orig tt tb (gh_hold_domain Z base).1
    first globalFrame live
  have tmp := sel
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,read⟩ := tmp
  have small := gh_counted_subset Z hw orig.1 orig.2.1
    (show M.MemberSubset H C from fun A ha => ((read A).mp ha).1)
  refine ⟨i,n,z,p,s,H,st,small,sel,?_⟩
  intro a ah
  obtain ⟨O,to',so,ho,ao⟩ := gh_hull_support Z hw small ah
  have oh := gh_counted_subset Z hw to' so (show M.MemberSubset O O from fun _ => id)
  obtain ⟨K₀,tk,sk,yk,ok⟩ := gh_hull_support Z hw yh oh
  have ak := tk O ok a ao
  have hk := tk O ok H ho
  have kt := inside K₀ (gh_counted_subset Z hw tk sk (fun _ => id))
  obtain ⟨N,h,k,t,ts,fresh,elem,comm⟩ := gh_step_seed_growth Z hw dc tt tk st (tt K₀ kt) sk orig
  have yk' : M.MemberSubset Y K₀ := tk Y yk
  have ck : M.MemberSubset C K₀ := fun z zc => yk' z (ty C cy z zc)
  have bk : M.MemberSubset B K₀ := fun z zb => ck z (orig.1 B bc z zb)
  have shrink {S : M.Domain} (sub : M.MemberSubset S K₀) : GhHullMap Z w T S N h :=
    ⟨fresh.1,fresh.2.1,fun z zs => fresh.2.2.1 z (sub z zs),
     fun z zs => fresh.2.2.2.1 z (sub z zs),fresh.2.2.2.2⟩
  have src : GhHullMap Z w N B C k :=
    ⟨orig.1,orig.2.1,orig.2.2.1,fun z zb => gh_echo_fix Z orig fresh elem comm zb (bk z zb),elem⟩
  have wc := (gh_hold_domain Z first).1
  have oldRoot := (gh_cut_frames Z orig.1 rc hw wc).mpr ⟨α,V,E,first⟩
  have qk := ck q oldRoot.choose
  have xk := ck x oldRoot.choose_spec.choose
  have nroot := (gh_move_with_rud Z (.conj decode φ) fresh.1).mp
    (gh_move_read Z hw (ghRichOriginal φ) ⟨gh_move_rud_closed,decode_closed,cl⟩ fresh xk
      (fresh.2.2.1 q qk) (fresh.2.2.2.1 q qk)
      ((gh_move_with_rud Z (.conj decode φ) tt).mpr ⟨rt,(gh_move_pair_read φ).mpr ⟨root,test⟩⟩))
  obtain ⟨nrd,both⟩ := nroot
  obtain ⟨nhit,npass⟩ := (gh_move_pair_read φ).mp both
  obtain ⟨δ,W,P,nf⟩ := (gh_cut_frames Z fresh.1 nrd hw (fresh.2.2.1 w (ck w wc))).mp nhit
  obtain rfl := gh_move_height Z base nf
  have yn := fresh.2.2.1 Y yk
  obtain ⟨uw,dp,_,_⟩ := gh_hold_nested Z ty ry fresh.1 (fresh.1 Y yn) second nf
  have lv := live
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,vu,_,bd,_⟩ := lv
  obtain ⟨_,_,uy,_,ds⟩ := gh_hold_domain Z second
  have hv := fresh.2.2.2.1 v (yk' v (ty U uy v vu))
  have hb := fresh.2.2.2.1 b (yk' b (ty D ds.1 b bd))
  exact ⟨N,k,h,W,P,t,gh_counted_subset Z hw fresh.1 fresh.2.1 (fun _ => id),
    fresh.2.2.1 a ak,yn,fresh.2.2.1 H hk,fresh.2.2.2.1 H hk,src,shrink yk',comm,nrd,nf,npass,
    gh_hold_live_factor Z hw src (shrink bk) orig comm rb tb rc nrd rt tt base first nf globalFrame
      uw dp hv hb live,ts,
    gh_step_selection_factor Z hw orig src (shrink yk') (ty C cy) comm ts sel⟩

#print axioms gh_step_copies
end UltimateL.Intro.RankMarker
