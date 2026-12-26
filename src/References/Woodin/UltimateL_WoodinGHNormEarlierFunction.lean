import UltimateL_WoodinGHNormRowTransfer
import UltimateL_WoodinGHNormMicroHitSupport
import UltimateL_WoodinGHNormChangedTag

/-! In the original selected packet obtain an actual *strictly older*
Jensen successor and a genuine function in its indicated microstep. On
all real pairs this function has exactly the original selected reading.
The passing real section is unchanged. No ordinal can define that
particular function by the native decoder over this entire earlier
successor, by the actual changed-tag competitor theorem. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1800000
attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead
local_alias "ev" => ghNormExternalEval ghNormActualWindowRead

theorem gh_norm_earlier_function {b : Basis M} {R x f g H B P S β U t : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t)
    (Φ : Lr_family) :
    ∃ α V i X W L r E A K₀ G C F γ V' U' X' L' t' δ,
      Ja_d S α V ∧ M.SuccessorOf β α ∧ GhNormProperMicro Z b.w R S α V U i X [t,L] (ghNormRowQueries++Φ) A K₀ G C F γ V' U' X' ∧
      M.mem W X ∧ (∀ Y,M.mem Y W ↔ M.mem Y U ∧ M.MemberSubset Y R) ∧
      GhFixedHit (M:=M) U t L ∧ M.IsSetFunction J L ∧ GhRootTape Z X b.w t L ∧
      Rd_entry_d L L' F ∧ Rd_entry_d t t' F ∧ M.mem L' X' ∧ M.mem t' X' ∧
      M.IsOrdinal t' ∧ M.IsSetFunction J L' ∧ M.SuccessorOf δ γ ∧ M.mem δ β ∧ Ja_d S δ U' ∧
      M.mem r R ∧ M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R ∧
      (∀ Y,M.MemberSubset Y R → GhFixedGoal (M:=M) x f g Y R → GhSignedReducible Z R b.T E Y) ∧
      (∀ s z,M.mem s R → M.mem z R → (St_d U ghNormODRealRead_m (fun j=>[z,s,t].get j) ↔
        ∃ Y,Rd_entry_d s Y L' ∧ M.mem z Y)) ∧
      (∀ z,M.mem z R → (M.mem z E ↔ ∃ Y,Rd_entry_d r Y L' ∧ M.mem z Y)) ∧
      ∀ q,M.IsOrdinal q → ¬ GhFixedHit (M:=M) U' q L' := by
  obtain ⟨α,V,stage,succ,nz,αu,_⟩ := gh_norm_selected_index_unnameable Z bs dc idx xr sel
  have seed := sel.genuine.seed
  have lev := sel.genuine.level
  have ss := seed.transitive
  have tv := ja_transitive_l S K₁ ss stage.2
  have step := ja_successor_l S K₁ stage.1 succ stage.2 lev.2
  have rud := (jh_step_spec_l K₁ step).1
  have tr := jh_step_transitive_l K₁ tv step
  have rs : M.mem R S := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  have ru := ja_seed_l S K₁ lev.2 R rs
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z bs.reals rud ru
  obtain ⟨e,ez,_⟩ := bs.reals.1.1.1
  obtain ⟨S',jz⟩ := ja_value_exists_l S K₁ e
  have zeq := ja_zero_l S K₁ ez jz
  rw [zeq] at jz
  have su : M.mem S U := ja_mem_l S K₁ (lev.1.empty_mem_of_nonempty K ⟨α,succ.predecessor_mem⟩ ez) jz lev.2
  obtain ⟨FS,fsu,fs⟩ := gh_norm_successor_signed_seed_names Z bs.reals idx bs.finite sel.genuine.generatorSubset
    sel.genuine.downset seed tv step su
  obtain ⟨W,wu',power⟩ := gh_norm_selected_native_powerset Z bs dc idx xr sel
  obtain ⟨_,_,_,_,_,_,frame,base,tags,_⟩ := gh_norm_selected_actual_chart Z sel
  obtain ⟨r,E,rr,er,yes,least,read⟩ := gh_norm_raw_passing_stage_row Z bs.reals idx xr frame.1 base tags sel.legal_core.1
  obtain ⟨z,ze⟩ := gh_norm_fixed_goal_inhabited Z bs.reals dc idx xr er yes
  obtain ⟨L,hit,fn,_,_,_⟩ := (gh_norm_stage_cell_fixed Z tr rud wu sel.genuine.tagInLevel
    (tr R ru r rr) (tr R ru z (er z ze))).mp ((read z (er z ze)).mp ze)
  obtain ⟨B₀,P₀,Q₀,tower⟩ := gh_norm_jensen_micro_tower Z bs.reals.1 tv step
  obtain ⟨j,Y₀,jY,_,_,_,persist⟩ := gh_norm_micro_hit_support Z bs.reals.1 tower tr rud wu hit
  have YU := (tower.inside j Y₀ jY).1
  obtain ⟨i,X,ix,all⟩ := gh_norm_micro_at_finite Z bs.reals.1 tower [W,Y₀,t,L] (by
    simp only [List.forall_mem_cons]
    exact ⟨wu',YU,hit.1,hit.2.1,by simp⟩)
  have tx := (tower.inside i X ix).2
  have xu := (tower.inside i X ix).1
  have lt := all L (by simp)
  have tt := all t (by simp)
  have wx := all W (by simp)
  have tape := persist X (tx Y₀ (all Y₀ (by simp))) (tr X xu)
  let Ψ := ghNormRowQueries++Φ
  obtain ⟨A,K₀,G,C,F,γ,V',U',X',m⟩ := gh_norm_native_micro_descent Z bs.reals idx ss stage step nz rs su αu fsu fs
    wu' power tower ix wx [t,L] (by simp only [List.forall_mem_cons];exact ⟨hit.1,hit.2.1,by simp⟩) Ψ
  obtain ⟨L',_,ll⟩ := m.collapse.copy.function.2.1 L (m.fragment.keep L (by simp))
  obtain ⟨t',_,tt'⟩ := m.collapse.copy.function.2.1 t (m.fragment.keep t (by simp))
  obtain ⟨_,_,_,tower',edge⟩ := m.micro
  obtain ⟨xu',tx'⟩ := tower'.inside i X' edge
  obtain ⟨fn',ot',row⟩ := gh_norm_copied_row Z m.fragment m.transitive m.collapse
    (fun _ h=>List.mem_append_left _ h) ss rs tx tx' lt fn sel.genuine.tagOrdinal m.micro_image ll tt'
  have lx' := (m.collapse.copy.member L X L' X' ll m.micro_image).mp lt
  have tx'₁ := (m.collapse.copy.member t X t' X' tt' m.micro_image).mp tt
  have readOld := gh_norm_stage_same_tag Z tr rud bs.reals.1 wu hit fn
  have allread s u (sr : M.mem s R) (ur : M.mem u R) := (readOld s u (tr R ru s sr) (tr R ru u ur)).trans (row s u sr ur)
  have eread u (ur : M.mem u R) := (read u ur).trans (allread r u rr ur)
  obtain ⟨δ,next⟩ := KP.exists_successor K γ
  have od := KP.successor_isOrdinal K m.stage.1 next
  obtain ⟨N,nN⟩ := ja_value_exists_l S K₁ δ
  have eq := jh_step_unique_l K₁ (ja_successor_l S K₁ m.stage.1 next m.stage.2 nN) m.successor
  have earlier : Ja_d S δ U' := ⟨od,eq ▸ nN⟩
  have δβ : M.mem δ β := by
    rcases KP.ordinal_trichotomy_l K od stage.1 with eq'|before|after
    · exact eq'.symm ▸ succ.predecessor_mem
    · exact (succ δ).mpr (.inl before)
    · rcases (next α).mp after with less|same
      · exact False.elim (KP.mem_irrefl_d K α (stage.1.transitive γ m.strictly_earlier α less))
      · exact False.elim (KP.mem_irrefl_d K γ ((Z.1.eq_of_same_members _ _ same) ▸ m.strictly_earlier))
  refine ⟨α,V,i,X,W,L,r,E,A,K₀,G,C,F,γ,V',U',X',L',t',δ,stage,succ,m,wx,power,hit,fn,tape,ll,tt',
    lx',tx'₁,ot',fn',next,δβ,earlier,rr,er,yes,least,allread,eread,?_⟩
  intro q oq decoded
  have tu' := ja_transitive_l S K₁ ss earlier.2
  have rrU := ja_seed_l S K₁ earlier.2 R rs
  have rud' := (jh_step_spec_l K₁ m.successor).1
  obtain ⟨_,_,wu'',_⟩ := gh_rud_closed_real_core Z bs.reals rud' rrU
  have test := gh_norm_stage_same_tag Z tu' rud' bs.reals.1 wu'' decoded fn'
  exact gh_norm_selected_no_earlier_changed_tag Z bs dc idx xr sel δβ earlier oq rr er yes least
    (fun u ur=>(eread u ur).trans (test r u (tu' R rrU r rr) (tu' R rrU u ur)).symm)

#print axioms gh_norm_earlier_function
end UltimateL.Intro.RankMarker
