import UltimateL_WoodinGHNormCopiedRoot
import UltimateL_WoodinGHNormDecoderTear
import UltimateL_WoodinGHNormSelectedPowerObstruction

/-! Starting from the original selected packet, actually produce a
strictly earlier successor, a successful *original* root tape on its
specified true microstep, and an actual obstruction to extending it.
Nothing here assumes a positive copy, a powerset-preserving collapse,
or an additional theorem about scales. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2300000
attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead
local_alias "ev" => ghNormExternalEval ghNormActualWindowRead

structure GhNormPassingMicro (w R S γ V W k T P q L r E : M.Domain) : Prop where
  predecessor : Ja_d S γ V
  successor : Jh_step_d V W
  micro : ∃ D P₀ G, GhNormMicroTower Z w V W D P₀ G ∧ Rd_entry_d k T G
  power_in : M.mem P T
  power_base : ∀y,M.mem y P ↔ M.mem y V ∧ M.MemberSubset y R
  power_micro : ∀y,M.mem y P ↔ M.mem y T ∧ M.MemberSubset y R
  ordinal : M.IsOrdinal q
  function : M.IsSetFunction J L
  positive : GhRootTape Z T w q L
  row : ∀z,M.mem z R → (M.mem z E ↔ ∃ Y,Rd_entry_d r Y L ∧ M.mem z Y)

theorem gh_norm_actual_root_tear {b : Basis M} {R x f g H B P S β U t : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t) :
    ∃ r E γ V δ W i T P' q L,
      M.mem r R ∧ M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R ∧
      (∀Y,M.MemberSubset Y R → GhFixedGoal (M:=M) x f g Y R → GhSignedReducible Z R b.T E Y) ∧
      M.SuccessorOf δ γ ∧ M.mem δ β ∧ Ja_d S δ W ∧
      GhNormPassingMicro Z b.w R S γ V W i T P' q L r E ∧
      (∀ s z,M.mem s R → M.mem z R → (St_d U ghNormODRealRead_m (fun j=>[z,s,t].get j) ↔
        ∃ Y,Rd_entry_d s Y L ∧ M.mem z Y)) ∧
      (∀ v,M.IsOrdinal v → ¬ GhFixedHit (M:=M) W v L) ∧
      (∃ D, M.mem D W ∧ (∀ Y, M.MemberSubset T Y → (∀ z,M.mem z Y → M.MemberSubset z D → M.mem z T) →
         GhRootTape Z Y b.w q L) ∧ ∃ z,M.mem z W ∧ M.MemberSubset z D ∧ ¬ M.mem z T) ∧
      ∃ a X C F J₀,M.mem X T ∧ M.mem C T ∧ M.mem F T ∧ (∀ y,M.mem y T → Vc_d a X C F y) ∧
        GhRelativeAssignments Z T b.w X J₀ ∧
        ((∃ j Y u,GhNormRankTear Z T W a F j Y u) ∨
           (∀y,M.mem y W → Vc_d a X C F y) ∧ ∃ g,GhNormAssignmentTear Z T W b.w a X g) := by
  obtain ⟨_,_,i,_,_,_,r,E,_,_,_,_,_,γ,V,W,T,L,q,δ,P',_,_,m,_,old,ll,qq,_,oq,_,fn,succ,db,stage,rr,er,goal,
      least,all,read,no,_,_,_,pt,_,_,pT,pV,_⟩ := gh_norm_earlier_power_row Z bs dc idx xr sel ghNormTraceQueries
  have tape := m.move_root Z bs.reals.1 (fun q h=>List.mem_append_right _ (List.mem_append_right _ h)) qq ll old
  have micro := m.micro
  obtain ⟨_,_,_,tower,edge⟩ := micro
  have tr := (tower.inside i T edge).2
  have wt := (tower.inside i T edge).1
  have wtr := ja_transitive_l S K₁ sel.genuine.seed.transitive stage.2
  have tw := wtr T wt
  have pw := gh_norm_selected_earlier_power_obstruction Z bs dc idx xr sel db stage ⟨γ,succ.predecessor_mem⟩
    tr tw tape oq fn rr er goal least read
  have rud := (jh_step_spec_l K₁ m.successor).1
  have miss : ¬GhRootTape Z W b.w q L := by
    intro h
    have wt' := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
    exact no q oq ((gh_root_tape_read Z wtr rud bs.reals.1 wt').mpr h)
  exact ⟨r,E,γ,V,δ,W,i,T,P',q,L,rr,er,goal,least,succ,db,stage,
    ⟨m.stage,m.successor,m.micro,pt,pV,pT,oq,fn,tape,read⟩,all,no,pw,gh_norm_decoder_tear Z bs.reals.1 tr wtr tw rud tape miss⟩

#print axioms gh_norm_actual_root_tear
end UltimateL.Intro.RankMarker
