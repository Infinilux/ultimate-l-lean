import UltimateL_WoodinGHNormHighPassing
import UltimateL_WoodinGHNormSelectedPassing

/-! Preserve the very same successful set, as an element of the true
Jensen predecessor, not merely as the trace of a row in a finite microstep. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2100000
attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead
local_alias "ev" => ghNormExternalEval ghNormActualWindowRead

theorem GhNormPassingMicro.descend_high_anchored {b : Basis M} {R x f g H B P S β U t : M.Domain}
    (bs : b.Valid Z R) (idx : Kc_index_d J b.w f g)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t)
    {γ V W i T C q L r E : M.Domain}
    (m : GhNormPassingMicro Z b.w R S γ V W i T C q L r E) (rr : M.mem r R) (high : GhNormHighIndex (M:=M) γ)
    (er : M.MemberSubset E R) (ev₀ : M.mem E V)
    (power : ∀y,M.mem y C ↔ M.mem y W ∧ M.MemberSubset y R) :
    ∃ γ' V' W' T' C' q' L', M.mem γ' γ ∧ GhNormHighIndex (M:=M) γ' ∧ M.mem E V' ∧
       GhNormPassingMicro Z b.w R S γ' V' W' i T' C' q' L' r E ∧
       ∀ s z, M.mem s R → M.mem z R →
        ((∃ Y,Rd_entry_d s Y L ∧ M.mem z Y) ↔ ∃ Y,Rd_entry_d s Y L' ∧ M.mem z Y) := by
  let seed := sel.genuine.seed
  have ss := sel.genuine.seed.transitive
  have rs : M.mem R S := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  have tv := ja_transitive_l S K₁ ss m.predecessor.2
  obtain ⟨δ,sd⟩ := KP.exists_successor K γ
  have od := KP.successor_isOrdinal K m.predecessor.1 sd
  obtain ⟨W₀,JW⟩ := ja_value_exists_l S K₁ δ
  have eq := jh_step_unique_l K₁ (ja_successor_l S K₁ m.predecessor.1 sd m.predecessor.2 JW) m.successor
  have JW' := eq ▸ JW
  have au := ja_ordinal_subset_l K₁ ss od JW' γ sd.predecessor_mem
  obtain ⟨e,empty⟩ := KP.exists_empty K
  obtain ⟨S₀,js⟩ := ja_value_exists_l S K₁ e
  rw [ja_zero_l S K₁ empty js] at js
  have su := ja_mem_l S K₁ (od.empty_mem_of_nonempty K ⟨γ,sd.predecessor_mem⟩ empty) js JW'
  obtain ⟨FS,fsw,fs⟩ := gh_norm_successor_signed_seed_names Z bs.reals idx bs.finite sel.genuine.generatorSubset
      sel.genuine.downset seed tv m.successor su
  obtain ⟨B₀,P₀,Q₀,tower,it⟩ := m.micro
  obtain ⟨tw,tr⟩ := tower.inside i T it
  have trw := ja_transitive_l S K₁ ss JW'
  have cw := trw T tw C m.power_in
  have nz : ∃j,M.mem j γ := by
    apply Classical.byContradiction
    intro no
    have old := ja_zero_l S K₁ (fun j h=>no ⟨j,h⟩) m.predecessor.2
    exact gh_norm_successor_no_full_powerset Z bs.reals idx tv m.successor
     (ja_seed_l S K₁ JW' R rs) fsw (old.symm ▸ fs) cw power
  have keep : M.mem q T ∧ M.mem L T := by
    obtain ⟨_,_,_,_,_,_,_,_,_,lt,_,_,_,_,_,p,_,_,_,_,_,_⟩ := m.positive
    exact ⟨p.2.2.1,lt⟩
  let Φ := ghNormRowQueries ++ (ghNormPowerQueries++(ghNormTraceQueries++ghNormHighQueries))
  obtain ⟨A,H₀,G,D,F,γ',V',W',T',d⟩ := gh_norm_native_micro_descent Z bs.reals idx ss m.predecessor m.successor
    nz rs su au fsw fs cw power tower it m.power_in [q,L,E]
    (by simp only [List.forall_mem_cons];exact ⟨trw T tw q keep.1,trw T tw L keep.2,(jh_step_spec_l K₁ m.successor).2.1 E ev₀,by simp⟩) Φ
  obtain ⟨q',_,qq⟩ := d.collapse.copy.function.2.1 q (d.fragment.keep q (by simp))
  obtain ⟨L',_,ll⟩ := d.collapse.copy.function.2.1 L (d.fragment.keep L (by simp))
  have tape := d.move_root Z bs.reals.1 (fun v h=>List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))) qq ll m.positive
  obtain ⟨_,_,_,twr,ip⟩ := d.micro
  have tr' := (twr.inside i T' ip).2
  obtain ⟨fn',oq',rows⟩ := gh_norm_copied_row Z d.fragment d.transitive d.collapse (fun _ h=>List.mem_append_left _ h)
    ss rs tr tr' keep.2 m.function m.ordinal d.micro_image ll qq
  obtain ⟨C',_,ct,_,exactC,pV⟩ := gh_norm_compressed_power Z d
    (fun v h=>List.mem_append_right _ (List.mem_append_left _ h)) ss rs trw m.power_in power
    (fun y h=>((m.power_base y).mp h).1)
  have pT (y : M.Domain) : M.mem y C' ↔ M.mem y T' ∧ M.MemberSubset y R :=
    ⟨fun h=>⟨tr' C' ct y h,((exactC y).mp h).2⟩,fun h=>(exactC y).mpr
      ⟨d.collapse.transit T' (d.collapse.copy.function.bound_l d.micro_image).2 y h.1,h.2⟩⟩
  have hi := d.high_index Z (fun _ h=>List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))) high
  have efix := d.collapse.subsets E (d.fragment.keep E (by simp)) (fun z ze=>ss R rs z (er z ze))
  exact ⟨γ',V',W',T',C',q',L',d.strictly_earlier,hi,(d.collapse.copy.member E V E V' efix d.level_image).mp ev₀,
   ⟨d.stage,d.successor,d.micro,ct,pV,pT,oq',fn',tape,fun z zr=>(m.row z zr).trans (rows r z rr zr)⟩,rows⟩

theorem gh_norm_anchored_passing_start {b : Basis M} {R x f g H B P S β U t : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t) :
    ∃ r E γ V δ W i T C q L,
      M.mem r R ∧ M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R ∧
      (∀Y,M.MemberSubset Y R → GhFixedGoal (M:=M) x f g Y R → GhSignedReducible Z R b.T E Y) ∧
      M.SuccessorOf δ γ ∧ M.mem δ β ∧ Ja_d S δ W ∧ GhNormHighIndex (M:=M) γ ∧ M.mem E V ∧
      GhNormPassingMicro Z b.w R S γ V W i T C q L r E := by
  obtain ⟨α,V₀,stage,succ,same⟩ := gh_norm_selected_no_new_real_sets Z bs dc idx xr sel
  have tv := ja_transitive_l S K₁ sel.genuine.seed.transitive stage.2
  have step := ja_successor_l S K₁ stage.1 succ stage.2 sel.genuine.level.2
  obtain ⟨tr,rud,ru,E₀,e₀u,e₀r,e₀yes⟩ := gh_norm_selected_passing_in_stage Z bs dc idx xr sel
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z bs.reals rud ru
  obtain ⟨C,cu,power⟩ := gh_norm_selected_native_powerset Z bs dc idx xr sel
  obtain ⟨_,_,_,_,_,_,frame,base,tags,_⟩ := gh_norm_selected_actual_chart Z sel
  obtain ⟨r,E,rr,er,yes,least,read⟩ := gh_norm_raw_passing_stage_row Z bs.reals idx xr frame.1 base tags sel.legal_core.1
  have eu := gh_norm_rud_signed_downward Z bs.reals idx bs.finite tr rud ru e₀u er e₀r (least E₀ e₀r e₀yes)
  have ev₀ := (same E er).mp eu
  obtain ⟨z,ze⟩ := gh_norm_fixed_goal_inhabited Z bs.reals dc idx xr er yes
  obtain ⟨L,hit,fn,_,_,_⟩ := (gh_norm_stage_cell_fixed Z tr rud wu sel.genuine.tagInLevel
    (tr R ru r rr) (tr R ru z (er z ze))).mp ((read z (er z ze)).mp ze)
  obtain ⟨A₀,P₀,Q₀,tower⟩ := gh_norm_jensen_micro_tower Z bs.reals.1 tv step
  obtain ⟨j,Y₀,jY,_,_,_,persist⟩ := gh_norm_micro_hit_support Z bs.reals.1 tower tr rud wu hit
  obtain ⟨i,X,ix,all⟩ := gh_norm_micro_at_finite Z bs.reals.1 tower [C,Y₀,t,L]
    (by simp only [List.forall_mem_cons];exact ⟨cu,(tower.inside j Y₀ jY).1,hit.1,hit.2.1,by simp⟩)
  obtain ⟨xu,tx⟩ := tower.inside i X ix
  have cx := all C (by simp)
  have tape := persist X (tx Y₀ (all Y₀ (by simp))) (tr X xu)
  have eread y (yr : M.mem y R) := (read y yr).trans
    (gh_norm_stage_same_tag Z tr rud bs.reals.1 wu hit fn r y (tr R ru r rr) (tr R ru y yr))
  have pV y : M.mem y C ↔ M.mem y V₀ ∧ M.MemberSubset y R :=
    (power y).trans ⟨fun ⟨yu,yr⟩=>⟨(same y yr).mp yu,yr⟩,fun ⟨yv,yr⟩=>⟨(same y yr).mpr yv,yr⟩⟩
  have pT y : M.mem y C ↔ M.mem y X ∧ M.MemberSubset y R :=
    ⟨fun yc=>⟨tx C cx y yc,((power y).mp yc).2⟩,fun ⟨yx,yr⟩=>(power y).mpr ⟨tr X xu y yx,yr⟩⟩
  have m : GhNormPassingMicro Z b.w R S α V₀ U i X C t L r E :=
    ⟨stage,step,⟨A₀,P₀,Q₀,tower,ix⟩,cx,pV,pT,sel.genuine.tagOrdinal,fn,tape,eread⟩
  obtain ⟨γ,V,W,T,C',q,L',strict,high,eV,m',_⟩ := m.descend_high_anchored Z bs idx sel rr
    (gh_norm_selected_high_index Z bs dc idx xr sel stage succ) er ev₀ power
  obtain ⟨δ,sd⟩ := KP.exists_successor K γ
  have od := KP.successor_isOrdinal K m'.predecessor.1 sd
  obtain ⟨W',jw⟩ := ja_value_exists_l S K₁ δ
  have eq := jh_step_unique_l K₁ (ja_successor_l S K₁ m'.predecessor.1 sd m'.predecessor.2 jw) m'.successor
  have dβ : M.mem δ β := by
    rcases KP.ordinal_trichotomy_l K od stage.1 with eq'|lt|gt
    · exact eq'.symm ▸ succ.predecessor_mem
    · exact (succ δ).mpr (.inl lt)
    · rcases (sd α).mp gt with less|same'
      · exact False.elim (KP.mem_irrefl_d K α (stage.1.transitive γ strict α less))
      · exact False.elim (KP.mem_irrefl_d K γ ((Z.1.eq_of_same_members _ _ same') ▸ strict))
  exact ⟨r,E,γ,V,δ,W,i,T,C',q,L',rr,er,yes,least,sd,dβ,⟨od,eq ▸ jw⟩,high,eV,m'⟩

#print axioms GhNormPassingMicro.descend_high_anchored
#print axioms gh_norm_anchored_passing_start
end UltimateL.Intro.RankMarker
