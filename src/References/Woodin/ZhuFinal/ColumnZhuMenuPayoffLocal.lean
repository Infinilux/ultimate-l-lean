import ColumnZhuMenuGuard
import ColumnVpMenuPayoff
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Sealing UltimateL.RouteOrdGame InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 4000000

include Z in
theorem vp_menu_shift_move {w η o one a i δ f q g n v : M.Domain}
    (hw : M.IsOmega w) (empty : ∀ x,¬ M.mem x o) (ow : M.mem o w) (so : M.SuccessorOf one o)
    (gf : Fn0_d w η g) (cq : Cons_d J o i f q) (cg : Cons_d J o a q g)
    (nw : M.mem n w) (nv : Rd_entry_d n v f) :
    VpMenuMoveOK w δ g n ↔ M.mem v δ := by
  obtain ⟨m,mw,h⟩ := vp_shift2_exists hw nw
  obtain ⟨k,sk,sm⟩ := h
  have mv := ((vp_menu_two_cons_read Z hw empty ow so cq cg).2.2 n k m nw sk sm v).mpr nv
  exact vp_menu_move_plain Z (fn0_function_l K gf) mw ⟨k,sk,sm⟩ mv

include Z in
theorem vp_menu_payoff_local {w η o one a i δ R Y I F V C B L z E T : M.Domain}
    (hw : M.IsOmega w) (empty : ∀ x,¬ M.mem x o) (ow : M.mem o w)
    (so : M.SuccessorOf one o)
    (ff : M.IsSetFunctionFromTo J F I V) (ii : M.mem i I)
    (pack : VpMenuPacket F i δ C B L z E T) :
    MenuLocalPay Z η w o a i δ R Y C B L z E T (VpMenuPlayGood Z w R Y I F one) := by
  refine ⟨?_,?_⟩
  · intro b f q g fn qf gf cq cg bad
    have os := (vp_menu_two_cons_read Z hw empty ow so cq cg).2.1
    have selected := vp_menu_play_selected Z (R:=R) (Y:=Y) (fn0_function_l K gf) ff os ii pack
    obtain ⟨n,nw,turn,⟨v,nv,vd⟩,earlier⟩ := bad
    have no : ¬ VpMenuMoveOK w δ g n := fun h=>
      vd ((vp_menu_shift_move Z hw empty ow so gf cq cg nw nv).mp h)
    have prev j (jn : M.mem j n) : VpMenuMoveOK w δ g j := by
      have jw := (hw.isOrdinal K).transitive n nw j jn
      obtain ⟨v',_,jv⟩ := (fn0_function_l K fn).2.2 j jw
      exact (vp_menu_shift_move Z hw empty ow so gf cq cg jw jv).mpr (earlier j jn v' jv)
    cases b
    · exact selected.mpr (.inl ⟨n,nw,prev,no,turn⟩)
    · intro good
      rcases selected.mp good with ⟨j,jw,jprev,jno,jodd⟩|⟨tail,ht,_⟩
      · rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem jw) ((hw.isOrdinal K).mem nw)
          with eq|lt|gt
        · exact jodd (eq.symm ▸ turn)
        · exact jno (prev j lt)
        · exact no (jprev n gt)
      · exact no (vp_menu_tail_legal hw ht n nw)
  · intro f q g fn qf gf cq cg
    have os := (vp_menu_two_cons_read Z hw empty ow so cq cg).2.1
    have selected := vp_menu_play_selected Z (R:=R) (Y:=Y) (fn0_function_l K gf) ff os ii pack
    have ht : VpMenuTail w δ g f := ⟨fn,fun n nw k kw sh v vd=>by
      obtain ⟨m,sm,sk⟩ := sh
      exact ((vp_menu_two_cons_read Z hw empty ow so cq cg).2.2 n m k nw sm sk v).symm⟩
    refine selected.trans ⟨?_,fun good=>.inr ⟨f,ht,good⟩⟩
    intro h
    rcases h with ⟨n,nw,_,no,_⟩|⟨tail,htail,good⟩
    · exact (no (vp_menu_tail_legal hw ht n nw)).elim
    · have eq : tail=f := by
        have tf := fn0_function_l K htail.1
        have ff' := fn0_function_l K fn
        apply tf.1.1.eq_of_pairMember_iff Z.1 ff'.1.1
        intro n v
        constructor
        · intro nv
          have nw := tf.input_mem_of_pairMember nv
          have vd := tf.output_mem_of_pairMember nv
          obtain ⟨k,kw,sh⟩ := vp_shift2_exists hw nw
          exact (ht.2 n nw k kw sh v vd).mpr ((htail.2 n nw k kw sh v vd).mp nv)
        · intro nv
          have nw := ff'.input_mem_of_pairMember nv
          have vd := ff'.output_mem_of_pairMember nv
          obtain ⟨k,kw,sh⟩ := vp_shift2_exists hw nw
          exact (htail.2 n nw k kw sh v vd).mpr ((ht.2 n nw k kw sh v vd).mp nv)
      exact eq ▸ good

#print axioms vp_menu_payoff_local
end UltimateL.RouteCol

