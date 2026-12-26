import UltimateL_WoodinGHLocalReplayGraph

/-! Build the ambient iteration and recover that same graph in the high
Jensen carrier. There is no assumption of replacement in that carrier. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
set_option maxHeartbeats 1500000 in
private theorem local_hull_run_inside {d : Nat} (op : Delta0BinarySchema d) (v : Fin d → M.Domain)
    {w z Y R C a : M.Domain} (hw : M.IsOmega w) (hz : ∀ x, ¬ M.mem x z)
    (aY : M.mem a Y) (af : M.IsSetFunctionFromTo J a R C)
    (total : ∀ F, M.IsSetFunctionFromTo J F R C →
      ∃ G, M.IsSetFunctionFromTo J G R C ∧ op.toBinarySchema.denote ⟨v,fun _ => a⟩ F G ∧
        (∀ G', op.toBinarySchema.denote ⟨v,fun _ => a⟩ F G' → G = G') ∧
        (M.mem F Y → M.mem G Y)) :
    ∃ Q V, (∀ F, M.mem F V ↔ M.IsSetFunctionFromTo J F R C) ∧
      M.IsSetFunctionFromTo J Q w V ∧ Rd_entry_d z a Q ∧
      (∀ i j F G, M.SuccessorOf j i → Rd_entry_d i F Q → Rd_entry_d j G Q →
        op.toBinarySchema.denote ⟨v,fun _ => a⟩ F G) ∧
      ∀ i F, Rd_entry_d i F Q → M.mem F Y := by
  obtain ⟨V,space⟩ := ZF.exists_functionSpace Z J R C
  let ρ : Env M d := ⟨v,fun _ => a⟩
  have all F (fV : M.mem F V) : ∃ G, op.toBinarySchema.denote ρ F G := by
    obtain ⟨G,_,yes,_⟩ := total F ((space F).mp fV)
    exact ⟨G,yes⟩
  have unique F (fV : M.mem F V) G G' (g : op.toBinarySchema.denote ρ F G)
      (g' : op.toBinarySchema.denote ρ F G') : G = G' := by
    obtain ⟨H,_,_,u,_⟩ := total F ((space F).mp fV)
    exact (u G g).symm.trans (u G' g')
  have dst F G (fV : M.mem F V) (good : op.toBinarySchema.denote ρ F G) : M.mem G V := by
    obtain ⟨H,hf,_,uniq,_⟩ := total F ((space F).mp fV)
    exact uniq G good ▸ (space H).mpr hf
  obtain ⟨D,df,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z J op.toBinarySchema ρ all unique
    (target := V) dst
  obtain ⟨Q,qf,qz,run⟩ := ZFC.iterate_l J Z hw df ((space a).mpr af)
  have step i j F G (s : M.SuccessorOf j i) (f : Rd_entry_d i F Q) (g : Rd_entry_d j G Q) :
      op.toBinarySchema.denote ρ F G := ((read F G).mp (run i j F G s f g)).2
  have localRun : ∀ i, M.mem i w → ∀ F, Rd_entry_d i F Q → M.mem F Y := by
    apply hw.induction (fun i => ∀ F, Rd_entry_d i F Q → M.mem F Y)
    · obtainₛ T,rows := ⟪i ∈ w | ∀ F, rd_entry0_sat_l(i,F,Q) → F ∈ Y⟫
      exact ⟨T,rows⟩
    · intro e he F ef
      have eZ : e = z := Z.1.eq_of_same_members e z (fun t => iff_of_false (he t) (hz t))
      subst e
      have eq := qf.1.2 z F a ef (qz z hz)
      exact eq.symm ▸ aY
    · intro i iw ih j js G jg
      obtain ⟨F,fV,if'⟩ := qf.2.2 i iw
      obtain ⟨H,_,_,u,inX⟩ := total F ((space F).mp fV)
      exact u G (step i j F G js if' jg) ▸ inX (ih F if')
  exact ⟨Q,V,space,qf,qz z hz,step,fun i F e => localRun i (qf.input_mem_of_pairMember e) F e⟩

include Z in
set_option maxHeartbeats 1500000 in
theorem gh_local_hull_run {d : Nat} (op : Delta0BinarySchema d) (v : Fin d → M.Domain)
    {w z S X β R C a : M.Domain}
    (hw : M.IsOmega w) (hz : ∀ x, ¬ M.mem x z) (zw : M.mem z w)
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β X)
    (wX : M.mem w X) (vX : ∀ i, M.mem (v i) X) (aX : M.mem a X)
    (af : M.IsSetFunctionFromTo J a R C) (cf : ¬ M.IsCofinality J w β)
    (total : ∀ F, M.IsSetFunctionFromTo J F R C →
      ∃ G, M.IsSetFunctionFromTo J G R C ∧ op.toBinarySchema.denote ⟨v,fun _ => a⟩ F G ∧
        (∀ G', op.toBinarySchema.denote ⟨v,fun _ => a⟩ F G' → G = G') ∧
        (M.mem F X → M.mem G X)) :
    ∃ Q V, M.mem Q X ∧ (∀ F, M.mem F V ↔ M.IsSetFunctionFromTo J F R C) ∧
      M.IsSetFunctionFromTo J Q w V ∧ Rd_entry_d z a Q ∧
      ∀ i j F G, M.SuccessorOf j i → Rd_entry_d i F Q → Rd_entry_d j G Q →
        op.toBinarySchema.denote ⟨v,fun _ => a⟩ F G := by
  obtain ⟨Q,V,space,qf,zero,step,all⟩ := local_hull_run_inside Z op v hw hz aX af total
  have unique F (fV : M.mem F V) G G' (g : op.toBinarySchema.denote ⟨v,fun _ => a⟩ F G)
      (g' : op.toBinarySchema.denote ⟨v,fun _ => a⟩ F G') : G = G' := by
    obtain ⟨J',_,_,u,_⟩ := total F ((space F).mp fV)
    exact (u G g).symm.trans (u G' g')
  have qX := gh_local_omega_replay_of_no_cofinal Z op v hw hz zw lim trS up wX aX vX cf all qf zero step unique
  exact ⟨Q,V,qX,space,qf,zero,step⟩

include Z in
/-- A single genuine transitive enclosure is enough for the entire
run; no assumption on the cofinality of the original layer occurs. -/
theorem gh_local_hull_run_on_support {d : Nat} (op : Delta0BinarySchema d) (v : Fin d → M.Domain)
    {w z S X β R C a Y : M.Domain}
    (hw : M.IsOmega w) (hz : ∀ x, ¬ M.mem x z) (zw : M.mem z w)
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β X)
    (wX : M.mem w X) (vX : ∀ i, M.mem (v i) X) (aX : M.mem a X)
    (yX : M.mem Y X) (aY : M.mem a Y) (af : M.IsSetFunctionFromTo J a R C)
    (total : ∀ F, M.IsSetFunctionFromTo J F R C →
      ∃ G, M.IsSetFunctionFromTo J G R C ∧ op.toBinarySchema.denote ⟨v,fun _ => a⟩ F G ∧
        (∀ G', op.toBinarySchema.denote ⟨v,fun _ => a⟩ F G' → G = G') ∧
        (M.mem F Y → M.mem G Y)) :
    ∃ Q V, M.mem Q X ∧ (∀ F, M.mem F V ↔ M.IsSetFunctionFromTo J F R C) ∧
      M.IsSetFunctionFromTo J Q w V ∧ Rd_entry_d z a Q ∧
      ∀ i j F G, M.SuccessorOf j i → Rd_entry_d i F Q → Rd_entry_d j G Q →
        op.toBinarySchema.denote ⟨v,fun _ => a⟩ F G := by
  obtain ⟨Q,V,space,qf,zero,step,all⟩ := local_hull_run_inside Z op v hw hz aY af total
  have unique F (fV : M.mem F V) G G' (g : op.toBinarySchema.denote ⟨v,fun _ => a⟩ F G)
      (g' : op.toBinarySchema.denote ⟨v,fun _ => a⟩ F G') : G = G' := by
    obtain ⟨J',_,_,u,_⟩ := total F ((space F).mp fV)
    exact (u G g).symm.trans (u G' g')
  have qX := gh_local_omega_replay Z op v hw hz zw lim trS up wX aX vX yX all qf zero step unique
  exact ⟨Q,V,qX,space,qf,zero,step⟩

include Z in
/-- Ready's legitimate native cross-value clause yields an internal
uniformly Rud-closed enclosure for any finite list of parameters.
It is the omega level above a transitive enclosure, not an assumed
height bound or an external Replacement in X. -/
theorem gh_local_hull_ready_support {d : Nat} (v : Fin d → M.Domain)
    {w S X β a : M.Domain} (hw : M.IsOmega w) (wb : M.mem w β)
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β X)
    (cross : LimitCrossValues_d (M := M) β X)
    (aX : M.mem a X) (vX : ∀ i, M.mem (v i) X) :
    ∃ W Y, M.TransitiveSet W ∧ M.mem Y X ∧ Ja_d W w Y ∧ M.mem a Y ∧ ∀ i, M.mem (v i) Y := by
  let K₁ := ZF.models_kpi_l Z
  have rud := plain_jensen_limit_rud Z lim up
  have enc b (bX : M.mem b X) : ∃ U, M.mem U X ∧ M.TransitiveSet U ∧ M.mem b U := by
    obtain ⟨i,ib,U,ju,bu⟩ := (ja_limit_l S K₁ lim up.2 b).mp bX
    exact ⟨U,ja_mem_l S K₁ ib ju up.2,ja_transitive_l S K₁ trS ju,bu⟩
  obtain ⟨U,uX,trU,aU⟩ := enc a aX
  obtain ⟨W,wX,trW,ua,all⟩ := rd_finite_enclosed_l K rud uX trU (List.ofFn v) (by
    intro A h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact enc (v i) (vX i))
  obtain ⟨Y,yX,jY⟩ := cross W wX w wb
  obtain ⟨z,hz,zw⟩ := hw.1.1
  obtain ⟨W₀,lev₀⟩ := ja_value_exists_l W K₁ z
  have eq := ja_zero_l W K₁ hz lev₀
  have sub := ja_mono_l W K₁ ((hw.isOrdinal K).transitive z zw) (eq ▸ lev₀) jY
  exact ⟨W,Y,trW,yX,⟨hw.isOrdinal K,jY⟩,sub a (ua a aU),
    fun i => sub (v i) (all (v i) (List.mem_ofFn.mpr ⟨i,rfl⟩))⟩

#print axioms gh_local_hull_run
#print axioms gh_local_hull_run_on_support
#print axioms gh_local_hull_ready_support
end UltimateL.Intro.RankMarker
