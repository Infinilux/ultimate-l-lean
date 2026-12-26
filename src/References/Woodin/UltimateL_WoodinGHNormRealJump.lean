import UltimateL_WoodinGHNormProperMicroDescent
import UltimateL_WoodinGHNormMicroPairSupport

/-! A new real set at a genuine Jensen successor forces its ordinary
finite-fragment hull, containing that set, to copy the *same* Jensen
index. Every family of subsets of the reals already present as an
object of that successor is real-nameable there. In particular this
constructs both the actual old real powerset and its surjection in
the successor. No powerset of all the successor's real sets is assumed,
and the external Mostowski map is never placed in the successor. -/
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

include Z in
theorem gh_norm_new_real_names_family {w R f g S α V U FS D P : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (ss : M.TransitiveSet S)
    (stage : Ja_d S α V) (step : Jh_step_d V U) (nz : ∃ j,M.mem j α) (rs : M.mem R S)
    (su : M.mem S U) (αu : M.mem α U) (fsu : M.mem FS U) (fs : GhNormPartialNames (M:=M) R S FS)
    (du : M.mem D U) (dr : M.MemberSubset D R) (fresh : ¬M.mem D V)
    (pu : M.mem P U) (members : ∀ Y,M.mem Y P → M.MemberSubset Y R) :
    ∃ G,M.mem G U ∧ GhNormPartialNames (M:=M) R P G := by
  have tv := ja_transitive_l S K₁ ss stage.2
  have rudV := gh_flat_closed_stage Z stage nz
  have rv := ja_seed_l S K₁ stage.2 R rs
  obtain ⟨rud,sub,vu⟩ := jh_step_spec_l K₁ step
  have ru := sub R rv
  obtain ⟨_,_,wv,_⟩ := gh_rud_closed_real_core Z real rudV rv
  have wu := sub w wv
  have ws : M.MemberSubset w S := by
    obtain ⟨r,rr⟩ := baire_nonempty_l J Z real
    intro k kw
    obtain ⟨a,_,p,kp,pr⟩ := ((real.2 r).mp rr).2.2 k kw
    exact (kp.mem_l M ss (ss r (ss R rs r rr) p pr)).1
  obtain ⟨e,ee,ew⟩ := real.1.1.1
  obtain ⟨B,W,Q,tower⟩ := gh_norm_jensen_micro_tower Z real.1 tv step
  obtain ⟨i,X,ix,insideX⟩ := gh_norm_micro_at_finite Z real.1 tower [P,D] (by simp [pu,du])
  have px := insideX P (by simp)
  have dx := insideX D (by simp)
  have iw := tower.function.input_mem_of_pairMember ix
  obtain ⟨n,si,nw⟩ := real.1.1.2 i iw
  obtain ⟨L,lu,lev⟩ := gh_norm_jensen_condensation_tape Z real.1 ss stage step rudV (tv w wv)
  obtain ⟨D₀,Q₀,d₀u,qu,mic,restrict⟩ := gh_norm_jensen_micro_tape Z real.1 ee nw step tower
  have row := (restrict.2 i X).mpr ⟨si.predecessor_mem,ix⟩
  obtain ⟨xu,xt⟩ := tower.inside i X ix
  let par := [w,S,α,V,L,D₀,Q₀,X,D]
  have objects : ∀z∈par,M.mem z U := by
    intro z h
    simp only [par,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> assumption
  obtain ⟨A,au,ta,_,inA⟩ := rd_finite_enclosed_l K rud vu tv par (fun z h=>
    gh_norm_successor_enclosure Z tv step z (objects z h))
  obtain ⟨H,G,fr⟩ := gh_norm_native_fragment_hull Z real idx ss stage step nz rs su αu fsu fs
    au ta (inA S (by simp [par])) par inA ghNormTapeQueries
  obtain ⟨C,F,co⟩ := fr.collapse Z ss
  have image z (h : z∈par) := co.copy.function.2.1 z (fr.keep z h)
  obtain ⟨γ,_,aγ⟩ := image α (by simp [par])
  obtain ⟨V',_,vv⟩ := image V (by simp [par])
  obtain ⟨L',_,ll⟩ := image L (by simp [par])
  obtain ⟨D',_,dd⟩ := image D₀ (by simp [par])
  obtain ⟨Q',_,qq⟩ := image Q₀ (by simp [par])
  obtain ⟨X',_,xx⟩ := image X (by simp [par])
  have inc (q) (h : q∈ghNormTapeQueries) := h
  have fw := co.subsets w (fr.keep w (by simp [par])) ws
  have new := GhNormFragmentCopy.level Z fr ta co inc real.1 fw aγ vv ll lev
  obtain ⟨newm,newrow⟩ := GhNormFragmentCopy.micro Z fr ta co inc (co.fixes e (ws e ew))
    (co.fixes n (ws n nw)) (co.fixes i (ws i iw)) vv dd qq xx mic row
  have dD := co.subsets D (fr.keep D (by simp [par])) (fun y yd=>ss R rs y (dr y yd))
  have dX' := (co.copy.member D X D X' dD xx).mp dx
  have bd := (mc_value_ordinal_bound_l K₁ stage.1 (co.copy.toMc_map_d.canonical_l K₁ co.transit aγ)).2
  have eq : γ=α := by
    rcases KP.ordinal_trichotomy_l K new.1 stage.1 with eq|lt|gt
    · exact eq
    · obtain ⟨U',nxt⟩ := jh_step_exists_l K₁ V'
      have tv' := ja_transitive_l S K₁ ss new.2
      obtain ⟨_,_,_,tower'⟩ := gh_norm_jensen_micro_tower Z real.1 tv' nxt
      have xrow := gh_norm_micro_tape_match Z real.1 ee nw tower' newm newrow
      have du' := jh_step_transitive_l K₁ tv' nxt X' (tower'.inside i X' xrow).1 D dX'
      exact False.elim (fresh ((ja_equation_l S K₁ stage.2 D).mpr (.inr ⟨γ,lt,V',new.2,U',nxt,du'⟩)))
    · exact False.elim (KP.mem_irrefl_d K α (bd α gt))
  subst γ
  obtain rfl := ja_value_unique_l S K₁ new.2 stage.2
  have xrow := gh_norm_micro_tape_match Z real.1 ee nw tower newm newrow
  have xe : X'=X := tower.function.1.2 i X' X xrow ix
  have xC := xe ▸ (co.copy.function.bound_l xx).2
  have ph : M.MemberSubset P H := by
    intro Y yp
    obtain ⟨a,ay⟩ := co.copy.onto Y (co.transit X xC Y (xt P px Y yp))
    have aR := GhNormFragmentCopy.subset_up Z fr ta co inc rs ay (members Y yp)
    have aS : M.MemberSubset a S := fun z az=>ss R rs z (aR z az)
    have ya := mc_fixed_subset_l K₁ ss fr.seed aS (co.copy.toMc_map_d.canonical_l K₁ co.transit ay)
    exact ya ▸ (co.copy.function.bound_l ay).1
  have names := gh_norm_partial_names_of_surjection Z fr.surjection.1 fr.surjection.2
  exact ⟨G,fr.graph,fun y yp=>names.1 y (ph y yp),fun r rr a ap b bp=>names.2 r rr a (ph a ap) b (ph b bp)⟩

private set_predicate RealPart / realPart_m (R Y) in M := ⟪Y ⊆ R⟫

include Z in
theorem gh_norm_native_real_jump {w R f g S α V U FS D : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (ss : M.TransitiveSet S)
    (stage : Ja_d S α V) (step : Jh_step_d V U) (nz : ∃ j,M.mem j α) (rs : M.mem R S)
    (su : M.mem S U) (αu : M.mem α U) (fsu : M.mem FS U) (fs : GhNormPartialNames (M:=M) R S FS)
    (du : M.mem D U) (dr : M.MemberSubset D R) (fresh : ¬M.mem D V) :
    ∃ P G, M.mem P U ∧ (∀Y,M.mem Y P ↔ M.mem Y V ∧ M.MemberSubset Y R) ∧ M.mem G U ∧
      M.IsSetFunctionFromTo J G R P ∧ M.IsSetSurjectiveOnto J G R P := by
  have tv := ja_transitive_l S K₁ ss stage.2
  have rv := ja_seed_l S K₁ stage.2 R rs
  have ru := (jh_step_spec_l K₁ step).2.1 R rv
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ realPart_m (.bound 1) .newest
    delta0 := deltaₛ .atom .. }
  let ρ : Env M 1 := ⟨fun _=>R,fun _=>R⟩
  obtain ⟨P,pu,law⟩ := gh_norm_successor_separation Z tv step (jh_step_spec_l K₁ step).2.2 φ ρ (fun _=>ru)
  have cut Y : M.mem Y P ↔ M.mem Y V ∧ M.MemberSubset Y R := by
    rw [law];simp only [φ,schema_eval,realPart_sat_l];rfl
  obtain ⟨G₀,g₀u,names⟩ := gh_norm_new_real_names_family Z real idx ss stage step nz rs su αu fsu fs
    du dr fresh pu (fun y yp=>((cut y).mp yp).2)
  obtain ⟨_,_,wv,_⟩ := gh_rud_closed_real_core Z real (gh_flat_closed_stage Z stage nz) rv
  obtain ⟨e,empty,ew⟩ := real.1.1.1
  obtain ⟨G,gu,fn,onto⟩ := gh_norm_surjection_from_partial_names Z tv step ru pu g₀u names
    ((cut e).mpr ⟨tv w wv e ew,fun x xe=>(empty x xe).elim⟩)
  exact ⟨P,G,pu,cut,gu,fn,onto⟩

#print axioms gh_norm_new_real_names_family
#print axioms gh_norm_native_real_jump
end UltimateL.Intro.RankMarker
